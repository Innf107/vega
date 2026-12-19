module Vega.Compilation.MIR.Verify (verify) where

import Effectful
import Relude hiding (Reader, State, ask, evalState, get, modify, put, runReader, runState)

import Data.HashMap.Strict qualified as HashMap
import Data.HashSet qualified as HashSet
import Data.Sequence (Seq (..))
import Data.Sequence qualified as Seq
import Data.Traversable (for)
import Effectful.Reader.Static (Reader, ask, runReader)
import Effectful.State.Static.Local (State, evalState, get, put, runState)
import Vega.Builtins qualified as Builtins
import Vega.Compilation.Core.Syntax (CoreName, Representation (..))
import Vega.Compilation.Core.Syntax qualified as Core
import Vega.Compilation.MIR.Syntax qualified as MIR
import Vega.DFS (dfs)
import Vega.Effect.Output.Static.Local (Output, output, runOutputSeq)
import Vega.Panic (panic)
import Vega.Pretty (Ann, Doc, keyword, number, pretty, (<+>))
import Vega.Syntax (PrimitiveRep (..))
import Vega.Syntax qualified as Vega
import Vega.Util (smallestPowerOfTwoFitting, viaList)
import qualified Data.Vector.Strict as Vector
import Data.Vector.Strict (Vector)

type FunctionSignatures = HashMap Vega.GlobalName (Vector Representation, Representation)

data VerifyState = MkVerifyState
    { representations :: HashMap MIR.Variable Representation
    , returnRepresentation :: Representation
    }

type Verify es =
    ( IOE :> es
    , Output (Doc Ann) :> es
    , Reader FunctionSignatures :> es
    , State VerifyState :> es
    , Reader MIR.BlockDescriptor :> es
    , ?blocks :: HashMap MIR.BlockDescriptor MIR.Block
    )

{-# SCC verify #-}
verify :: (IOE :> es) => MIR.Program -> Eff es (Seq (Doc Ann))
verify program = do
    let functionSignatures = computeFunctionSignatures program
    errorMessages <-
        for program.declarations verifyDeclaration
            & runReader functionSignatures
            & runOutputSeq
            & fmap snd
    pure errorMessages

verifyDeclaration :: (Reader FunctionSignatures :> es, Output (Doc Ann) :> es, IOE :> es) => MIR.Declaration -> Eff es ()
verifyDeclaration = \case
    MIR.DefineFunction{parameters, returnRepresentation, init, blocks} -> do
        let ?blocks = blocks
        let state =
                MkVerifyState
                    { representations = HashMap.fromList (toList parameters)
                    , returnRepresentation
                    }

        (_visited, _finalState) <- runState state do
            -- We need to traverse the blocks in topologically sorted order so we know all information about all
            -- variables defined earlier.
            -- Really we *should* also check that every variable dominates every use (i.e. is defined on every path to its use)
            dfs [init] \descriptor -> case HashMap.lookup descriptor blocks of
                Nothing -> do
                    verificationError $ "Invalid block descriptor: " <> pretty descriptor
                    pure []
                Just block -> do
                    runReader descriptor (verifyBlock block)
                    pure (MIR.successors block.terminator)
        pure ()
    -- We can't actually verify anything about external functions here
    MIR.DefineExternalFunction{} -> pure ()

repOf :: (Verify es) => MIR.Variable -> Eff es (Maybe Representation)
repOf var = do
    MkVerifyState{representations} <- get
    case HashMap.lookup var representations of
        Just rep -> pure (Just rep)
        Nothing -> do
            verificationError $ "No recorded representation for variable " <> pretty var
            pure Nothing

assertSameRep :: (Verify es) => MIR.Variable -> MIR.Variable -> Eff es ()
assertSameRep var1 var2 = do
    rep1 <- repOf var1
    rep2 <- repOf var2
    case (rep1, rep2) of
        (Just rep1, Just rep2)
            | rep1 == rep2 -> pure ()
            | otherwise ->
                verificationError $
                    "Representation mismatch between"
                        <+> pretty var1
                        <+> keyword ":"
                        <+> pretty rep1
                        <+> "and"
                        <+> pretty var2
                        <+> keyword ":"
                        <+> pretty rep2
        -- We already emitted an error message in this case
        _ -> pure ()

verifyBlock :: (Verify es) => MIR.Block -> Eff es ()
verifyBlock block = do
    for_ block.parameters \(var, representation) ->
        insertVarRepresentation var representation

    for_ block.instructions verifyInstruction
    verifyTerminator block.terminator

verifyInstruction :: (Verify es) => MIR.Instruction -> Eff es ()
verifyInstruction = \case
    MIR.Identity var target -> do
        representation <- varRepresentation target
        insertVarRepresentation var representation
    MIR.ArithmeticOperator var operator -> verifyArithmeticOperator var operator
    MIR.AccessField{var, path, target, fieldRepresentation} -> do
        targetRepresentation <- varRepresentation target
        verifyValidPath var targetRepresentation path fieldRepresentation
        insertVarRepresentation var fieldRepresentation
    MIR.Box{var, target = _} -> do
        insertVarRepresentation var (PrimitiveRep BoxedRep)
    MIR.Unbox{var, boxedTarget, representation} -> do
        checkVarRepresentation boxedTarget (PrimitiveRep BoxedRep) var
        insertVarRepresentation var representation
    MIR.ProductConstructor{var, values, representation} -> do
        insertVarRepresentation var representation
        case representation of
            ProductRep fields
                | length fields /= length values ->
                    verificationError $
                        "Invalid number of arguments to ProductConstructor\n  Expected: "
                            <> pretty (length fields)
                            <> "\n    Actual: "
                            <> pretty (length values)
                | otherwise -> do
                    for_ (zip (toList values) (toList fields)) \(value, expectedRepresentation) -> do
                        checkVarRepresentation value expectedRepresentation var
            _ -> verificationError $ "Invalid non-product representation for ProductConstructor: " <> pretty representation
    MIR.SumConstructor{var, tag, payload, representation} -> do
        insertVarRepresentation var representation
        case representation of
            SumRep constructors -> case Seq.lookup tag constructors of
                Nothing -> verificationError $ "SumConstructor tag" <+> pretty tag <+> "is out of bounds for representation" <+> pretty representation
                Just expectedRepresentation -> checkVarRepresentation payload expectedRepresentation var
            _ -> verificationError $ "Invalid non-sum representation for SumConstructor: " <> pretty representation
    MIR.LoadFunctionPointer{var, functionName = _, asGlobalClosure=_, representationArguments=_} -> do
        -- TODO: check that functionName exists
        insertVarRepresentation var (Core.PrimitiveRep (Vega.PointerRep))
    MIR.LoadGlobal{var, globalName, representation} -> do
        -- TODO: check that the global has the correct representation
        insertVarRepresentation var representation
    MIR.LoadIntLiteral{var, literal = _, sizeInBits} -> do
        insertVarRepresentation var (PrimitiveRep (IntRep sizeInBits))
    MIR.LoadByteArrayLiteral{var, bytes = _} -> do
        insertVarRepresentation var (ArrayRep (PrimitiveRep (IntRep 8)))
    MIR.LoadSumTag{var, sum} -> do
        repOf sum >>= \case
            Nothing -> pure ()
            Just (SumRep constructors) -> do
                let sumTagSizeInBytes = smallestPowerOfTwoFitting (length constructors)
                insertVarRepresentation var (PrimitiveRep (IntRep sumTagSizeInBytes))
            Just rep -> verificationError $ "LoadSumTag on variable " <> pretty var <> " of non-sum representation " <> pretty rep
    MIR.LoadBoxedNull{var} -> do
        insertVarRepresentation var (PrimitiveRep BoxedRep)
    MIR.CallDirect{var, functionName, arguments, representationArguments, returnRepresentation} -> do
        (expectedArgumentRepresentations, expectedReturnRepresentation) <- case Builtins.asPrimop functionName of
            Just primop -> pure (Builtins.primopRepresentation primop representationArguments)
            Nothing -> do
                functionSignatures <- ask @FunctionSignatures
                case HashMap.lookup functionName functionSignatures of
                    Nothing -> panic $ "Missing signature for function" <+> pretty (Core.Global functionName)
                    Just (parameters, result) -> pure (viaList parameters, result)

        when (length arguments /= length expectedArgumentRepresentations) do
            verificationError $
                "Invalid number of arguments in call to "
                    <> pretty (Core.Global functionName)
                    <> "\n  Expected: "
                    <> number (length expectedArgumentRepresentations)
                    <> "\n    Actual: "
                    <> number (length arguments)
        for_ (Seq.zip arguments expectedArgumentRepresentations) \(argument, representation) -> do
            checkVarRepresentation argument representation var

        when (returnRepresentation /= expectedReturnRepresentation) do
            verificationError $
                "Invalid return representation expected from call to "
                    <> pretty (Core.Global functionName)
                    <> "  Called as: "
                    <> pretty returnRepresentation
                    <> "  Function defined as returning "
                    <> pretty expectedReturnRepresentation
        insertVarRepresentation var returnRepresentation
    MIR.CallClosure{var, closure, arguments = _, returnRepresentation} -> do
        -- We can't actually verify that the arguments are correct here
        checkVarRepresentation closure Core.functionRepresentation var
        insertVarRepresentation var returnRepresentation

verifyArithmeticOperator :: (Verify es) => MIR.Variable -> MIR.ArithmeticExpr -> Eff es ()
verifyArithmeticOperator var = \case
    MIR.Add arg1 arg2 -> allSameInt arg1 arg2
    MIR.Subtract arg1 arg2 -> allSameInt arg1 arg2
    MIR.Multiply arg1 arg2 -> allSameInt arg1 arg2
    MIR.Divide arg1 arg2 -> allSameInt arg1 arg2
    MIR.Less arg1 arg2 -> comparison arg1 arg2
    MIR.LessEqual arg1 arg2 -> comparison arg1 arg2
    MIR.Equal arg1 arg2 -> comparison arg1 arg2
    MIR.NotEqual arg1 arg2 -> comparison arg1 arg2
  where
    allSameInt arg1 arg2 = do
        repOf arg1 >>= \case
            Nothing -> pure ()
            Just rep@(PrimitiveRep (IntRep _)) -> do
                checkVarRepresentation arg2 rep var
                insertVarRepresentation var rep
            Just otherRep -> verificationError $ pretty var <> ": Non-integer representation in arithmetic expression: " <> pretty otherRep
    comparison arg1 arg2 = do
        repOf arg1 >>= \case
            Nothing -> pure ()
            Just rep@(PrimitiveRep (IntRep _)) -> do
                checkVarRepresentation arg2 rep var
                insertVarRepresentation var Core.boolRepresentation
            Just otherRep -> verificationError $ pretty var <> ": Non-integer representation in arithmetic comparison: " <> pretty otherRep

verifyValidPath :: (Verify es) => MIR.Variable -> Representation -> MIR.Path -> Representation -> Eff es ()
verifyValidPath var fullInputRep path expectedRep = go fullInputRep path
  where
    go representation = \case
        Empty
            | representation /= expectedRep -> do
                verificationError $ "Mismatched representation in path access for " <> pretty var <> ".\n  Expected:" <+> pretty expectedRep <> "\n    Actual:" <+> pretty representation <> "\n  In path access " <> MIR.prettyPath path <> " on " <> pretty fullInputRep
            | otherwise -> pure ()
        (MIR.ProductFieldPath index :<| rest) -> case representation of
            ProductRep fields -> case Seq.lookup index fields of
                Just innerRep -> go innerRep rest
                Nothing -> verificationError $ "Out-of-bounds product field access" <+> number index <+> "for representation" <+> pretty representation <> "\n  In path access for " <> pretty var <> " accessing " <> MIR.prettyPath path <> " on " <> pretty fullInputRep
            _ -> verificationError $ "Trying to access non-product representation " <> pretty representation <> " with a ProductConstructorPath.\n  In path access for " <> pretty var <> " accessing " <> MIR.prettyPath path <> " on " <> pretty fullInputRep
        (MIR.SumConstructorPath index :<| rest) -> case representation of
            SumRep constructors -> case Seq.lookup index constructors of
                Just innerRep -> go innerRep rest
                Nothing -> verificationError $ "Out-of-bounds sum constructor access" <+> number index <+> "for representation" <+> pretty representation <> "\n  In path access for " <> pretty var <> " accessing " <> MIR.prettyPath path <> " on " <> pretty fullInputRep
            _ -> verificationError $ "Trying to access non-sum representation " <> pretty representation <> " with a SumConstructorPath.\n  In path access for " <> pretty var <> " accessing " <> MIR.prettyPath path <> " on " <> pretty fullInputRep

checkBlockArguments :: (Verify es) => MIR.BlockDescriptor -> Seq MIR.Variable -> Eff es ()
checkBlockArguments blockDescriptor arguments = case HashMap.lookup blockDescriptor ?blocks of
    Nothing -> 
        verificationError $ "Jump to non-existent block" <+> pretty blockDescriptor
    Just block -> do
        let representations = fmap snd block.parameters
        when (length representations /= length arguments) do
            verificationError $ "Wrong number of arguments in jump to block" <+> pretty blockDescriptor <> ".\n  Expected: " <> number (length representations) <> "\n    Actual: " <> number (length arguments)            
        for_ (Vector.zip representations (viaList arguments)) \(representation, argument) -> do
            checkVarRepresentationWithContext argument representation ("jump to " <> pretty blockDescriptor)

checkVarRepresentationWithContext :: (Verify es) => MIR.Variable -> Representation -> Doc Ann -> Eff es ()
checkVarRepresentationWithContext variable expectedRepresentation context = do
    actualRepresentation <- varRepresentation variable
    when (actualRepresentation /= expectedRepresentation) do
        verificationError
            ( context
                <> ": Mismatched representation for "
                <> pretty variable
                <> ".\n    Expected: "
                <> pretty expectedRepresentation
                <> "\n      Actual: "
                <> pretty actualRepresentation
            )

checkVarRepresentation :: (Verify es) => MIR.Variable -> Representation -> MIR.Variable -> Eff es ()
checkVarRepresentation variable expectedRepresentation definitionVariable = do
    checkVarRepresentationWithContext variable expectedRepresentation (pretty definitionVariable)


insertVarRepresentation :: (Verify es) => MIR.Variable -> Representation -> Eff es ()
insertVarRepresentation variable representation = do
    state@MkVerifyState{representations} <- get
    case HashMap.lookup variable representations of
        Just previous -> verificationError ("Duplicate representations recorded for " <> pretty variable <> ": " <> pretty previous <+> "and" <+> pretty representation)
        Nothing -> pure ()
    put state{representations = HashMap.insert variable representation representations}

varRepresentation :: (Verify es) => MIR.Variable -> Eff es Representation
varRepresentation variable = do
    MkVerifyState{representations} <- get
    case HashMap.lookup variable representations of
        Just representation -> pure representation
        Nothing -> panic $ "No recorded representation for variable" <+> pretty variable

verifyTerminator :: (Verify es) => MIR.Terminator -> Eff es ()
verifyTerminator = \case
    MIR.Return var -> do
        MkVerifyState{returnRepresentation} <- get
        checkVarRepresentation var returnRepresentation var
    MIR.Unreachable -> pure ()
    MIR.Jump block arguments -> do
        checkBlockArguments block arguments
    MIR.SwitchInt{var, cases, default_} -> do
        repOf var >>= \case
            Nothing -> pure ()
            Just (PrimitiveRep (IntRep _)) -> pure ()
            Just otherRep -> verificationError $ pretty var <> ": Non-integer representation in SwitchInt: " <> pretty otherRep
        for_ cases \(_, block, arguments) -> do
            checkBlockArguments block (viaList arguments)
        for_ @Maybe default_ \(block, arguments) -> checkBlockArguments block (viaList arguments)
    MIR.TailCallDirect{functionName, arguments = _, returnRepresentation} -> do
        -- TODO: verify that the function exists and the arguments are correct
        MkVerifyState{returnRepresentation = ownReturnRepresentation} <- get
        when (ownReturnRepresentation /= returnRepresentation) do
            verificationError $ "Tail call into" <+> Vega.prettyGlobal Vega.VarKind functionName <+> "returns different representation.\n  Expected:" <+> pretty ownReturnRepresentation <+> "\n    Actual:" <+> pretty returnRepresentation
    MIR.TailCallClosure{closure, arguments = _, returnRepresentation} -> do
        MkVerifyState{returnRepresentation = ownReturnRepresentation} <- get
        when (ownReturnRepresentation /= returnRepresentation) do
            verificationError $ "Tail call into closure" <+> pretty closure <+> "returns different representation.\n  Expected:" <+> pretty ownReturnRepresentation <+> "\n    Actual:" <+> pretty returnRepresentation

verificationError :: (Output (Doc Ann) :> es) => Doc Ann -> Eff es ()
verificationError message = output message

computeFunctionSignatures :: MIR.Program -> HashMap Vega.GlobalName (Vector Representation, Representation)
computeFunctionSignatures program = do
    let toSignature = \case
            MIR.DefineFunction{name, parameters, returnRepresentation} -> Just (name, (fmap snd parameters, returnRepresentation))
            MIR.DefineExternalFunction{name, parameterRepresentations, returnRepresentation} -> Just (name, (parameterRepresentations, returnRepresentation))
    HashMap.fromList (mapMaybe toSignature (toList program.declarations))
