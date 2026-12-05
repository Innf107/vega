{-# LANGUAGE QuasiQuotes #-}
{-# LANGUAGE UndecidableInstances #-}
{-# LANGUAGE NoOverloadedLists #-}

module Vega.Parser (Parser, AdditionalParseError (..), parse) where

import Relude hiding (NonEmpty, many)

import Vega.Syntax hiding (forall_)

import Data.Sequence (Seq (..))
import GHC.IsList (Item)
import System.OsPath (OsPath, osp)
import Text.Megaparsec hiding (Token, many, parse, sepBy, sepBy1, sepEndBy, single)
import Text.Megaparsec qualified as MegaParsec
import Vega.Lexer.Token as Lexer (Token (..))
import Vega.Loc (HasLoc, Loc (MkLoc, endColumn, endLine, file, startColumn, startLine), getLoc)
import Vega.Seq.NonEmpty (NonEmpty (..), pattern NonEmpty)
import Vega.Seq.NonEmpty qualified as NonEmpty
import Vega.Syntax qualified as Syntax
import Vega.Util (Sign, partitionWithSeq)
import Vega.Util qualified as Util

data AdditionalParseError
    = MismatchedFunctionName
        { loc :: Loc
        , typeSignature :: Text
        , definition :: Text
        }
    | NonVarInFunctionDefinition Loc
    | InvalidExistentialBinder (ForallBinderS Parsed)
    | NonLiteralMultiplication {loc :: Loc}
    | SizeInTypeLevelInt {loc :: Loc}
    deriving stock (Eq, Ord, Generic)
    deriving anyclass (HasLoc)

additionalParseError :: AdditionalParseError -> Parser ()
additionalParseError error = registerFancyFailure (fromList [ErrorCustom error])

newtype ParserEnv = MkParserEnv
    { moduleName :: ModuleName
    }

type Parser = ReaderT ParserEnv (Parsec AdditionalParseError [(Token, Loc)])

globalNamesForCurrentModule :: Text -> Parser (DeclarationName, GlobalName)
globalNamesForCurrentModule name = do
    MkParserEnv{moduleName} <- ask
    pure (MkDeclarationName{moduleName, name}, MkGlobalName{moduleName, name})

single :: Token -> Parser Loc
single target = MegaParsec.token match (fromList [Tokens (fromList [(target, dummyLoc)])])
  where
    match = \case
        (token, loc) | token == target -> Just loc
        _ -> Nothing
    dummyLoc = MkLoc{startLine = 0, startColumn = 0, endLine = 0, endColumn = 0, file = [osp|<<dummy>>|]}

{- | In order to allow optional semicolons, everything that should expect a semicolon actually accepts
an arbitrary number of semicolons
-}
semicolon :: Parser Loc
semicolon =
    many1Seq (single Semicolon) >>= \case
        only :<|| Empty -> pure only
        first :<|| (_ :|> last) -> pure (first <> last)

{- | Parse a single comma, optionally preceeded or followed by one or more semicolons.

This is useful to allow arbitrary line breaks between comma-separated entries. Layout might
insert a semicolon before or after a comma, but no part of the grammar ever expects a `,;` or `;,` anyway.

@comma@ should be used over direct @single Lexer.Comma@ wherever possible.
-}
comma :: Parser Loc
comma = try (MegaParsec.many (single Lexer.Semicolon) *> single Lexer.Comma) <* MegaParsec.many (single Lexer.Semicolon)

stringLit :: Parser (Text, Loc)
stringLit = MegaParsec.token match (fromList [Label (fromList "string literal")])
  where
    match = \case
        (Lexer.StringLiteral text, loc) -> Just (text, loc)
        _ -> Nothing

intLit :: Parser (Integer, Maybe (Sign, Int), Loc)
intLit = MegaParsec.token match (fromList [Label (fromList "integer literal")])
  where
    match = \case
        (Lexer.IntLiteral int literalTypeInBits, loc) -> Just (int, literalTypeInBits, loc)
        _ -> Nothing

doubleLit :: Parser (Rational, Loc)
doubleLit = MegaParsec.token match (fromList [Label (fromList "float literal")])
  where
    match = \case
        (Lexer.FloatLiteral float, loc) -> Just (float, loc)
        _ -> Nothing

unqualifiedIdentifierWithLoc :: Parser (Text, Loc)
unqualifiedIdentifierWithLoc = token matchIdentifier (fromList [Label (fromList "identifier")])
  where
    matchIdentifier = \case
        (Ident ident, loc) -> Just (ident, loc)
        _ -> Nothing

unqualifiedIdentifier :: Parser Text
unqualifiedIdentifier = fmap fst unqualifiedIdentifierWithLoc

identifierWithLoc :: Parser (ParsedName, Loc)
identifierWithLoc = try do
    maybeModuleName <- optional $ try do
        (moduleName, startLoc) <- unqualifiedConstructorWithLoc
        _ <- single Lexer.Period
        pure (moduleName, startLoc)
    (name, endLoc) <- unqualifiedIdentifierWithLoc
    case maybeModuleName of
        Nothing -> pure (MkParsedName{moduleName = Nothing, name}, endLoc)
        Just (moduleName, startLoc) -> pure (MkParsedName{moduleName = Just moduleName, name}, startLoc <> endLoc)

identifier :: Parser ParsedName
identifier = fmap fst identifierWithLoc

unqualifiedConstructorWithLoc :: Parser (Text, Loc)
unqualifiedConstructorWithLoc = token matchConstructor (fromList [Label (fromList "constructor")])
  where
    matchConstructor = \case
        (Constructor ident, loc) -> Just (ident, loc)
        _ -> Nothing

unqualifiedConstructor :: Parser Text
unqualifiedConstructor = fmap fst unqualifiedConstructorWithLoc

constructorWithLoc :: Parser (ParsedName, Loc)
constructorWithLoc = do
    (moduleNameOrConstructor, startLoc) <- unqualifiedConstructorWithLoc
    choice
        [ do
            _ <- single Period
            (constructor, endLoc) <- unqualifiedConstructorWithLoc
            pure (MkParsedName{moduleName = Just moduleNameOrConstructor, name = constructor}, startLoc <> endLoc)
        , pure (MkParsedName{moduleName = Nothing, name = moduleNameOrConstructor}, startLoc)
        ]

constructor :: Parser ParsedName
constructor = fmap fst constructorWithLoc

many :: (IsList l, Item l ~ a, MonadPlus m) => m a -> m l
many parser = fromList <$> MegaParsec.many parser

many1Seq :: (MonadPlus m) => m a -> m (NonEmpty a)
many1Seq parser = do
    first <- parser
    rest <- many parser
    pure $ (first :<|| rest)

sepBy :: (MonadPlus m, IsList l, Item l ~ a) => m a -> m sep -> m l
sepBy item separator = fromList <$> MegaParsec.sepBy item separator

sepBy1 :: (MonadPlus m) => m a -> m sep -> m (NonEmpty a)
sepBy1 item separator =
    MegaParsec.sepBy1 item separator >>= \case
        [] -> error "sepBy1 returned empty list"
        (x : xs) -> pure (x :<|| fromList xs)

sepEndBy :: (MonadPlus m, IsList l, Item l ~ a) => m a -> m sep -> m l
sepEndBy item separator = fromList <$> MegaParsec.sepEndBy item separator

-- Why is this not in megaparsec?
chainl1 :: (MonadPlus m) => m a -> m (a -> a -> a) -> m a
chainl1 parser between = do
    first <- parser
    rest <- many @[_] (liftA2 (,) between parser)
    pure $ foldl' (\left (operator, right) -> left `operator` right) first rest

chainr1 :: (MonadPlus m) => m a -> m (a -> a -> a) -> m a
chainr1 parser between = do
    first <- parser
    go first
  where
    go acc =
        choice
            [ do
                operator <- between
                next <- parser
                pure (acc `operator` next)
            , pure acc
            ]

{-# SCC parse #-}
parse :: ModuleName -> OsPath -> [(Token, Loc)] -> Either (ParseErrorBundle [(Token, Loc)] AdditionalParseError) ParsedModule
parse moduleName filePath tokens = do
    let parserEnv = MkParserEnv{moduleName}

    let filePathString = Util.decodeOsPathUnchecked filePath

    MegaParsec.parse (runReaderT (module_ <* single EOF) parserEnv) filePathString tokens

module_ :: Parser ParsedModule
module_ = do
    -- We need to accept semicolons here to make layout work correctly
    _ <- optional semicolon
    imports <- import_ `sepEndBy` semicolon
    declarations <- declaration `sepEndBy` semicolon
    pure (MkParsedModule{imports, declarations})

declaration :: Parser (Declaration Parsed)
declaration = do
    choice
        [ defineFunction
        , defineVariantType
        , defineExternalFunction
        ]

defineFunction :: Parser (Declaration Parsed)
defineFunction = do
    (name, startLoc) <- unqualifiedIdentifierWithLoc
    _ <- single Colon
    typeSignature <- type_
    _ <- semicolon
    definitionName <- unqualifiedIdentifier

    when (name /= definitionName) do
        additionalParseError $
            MismatchedFunctionName
                { loc = startLoc
                , typeSignature = name
                , definition = definitionName
                }

    declaredTypeParameters <- option Empty do
        _ <- single LBracket
        parameters <- (swap <$> unqualifiedIdentifierWithLoc) `sepBy` comma
        _ <- single RBracket
        pure parameters

    _ <- single LParen
    parameters <- pattern_ `sepBy` comma
    _ <- single RParen
    _ <- single Equals
    body <- expr
    (declarationName, name) <- globalNamesForCurrentModule name

    pure
        ( MkDeclaration
            { name = declarationName
            , syntax =
                DefineFunction
                    { ext = ()
                    , name
                    , typeSignature
                    , declaredTypeParameters
                    , parameters = fmap (,()) parameters
                    , body
                    }
            , loc = startLoc <> getLoc body
            }
        )

defineVariantType :: Parser (Declaration Parsed)
defineVariantType = do
    startLoc <- single Data
    (name, nameLoc) <- unqualifiedConstructorWithLoc
    (typeParameters, typeVarBinderLoc) <-
        choice
            [ do
                (arguments, loc) <- argumentsWithLoc typeVarBinder
                pure (arguments, Just loc)
            , pure (fromList [], Nothing)
            ]

    (constructors, endLoc) <-
        choice
            [ do
                _ <- single Equals
                _ <- optional (single Pipe)
                constructors <- constructorDefinition `sepBy1` (single Pipe)
                let (_ :||> (_, _, loc)) = constructors
                pure (NonEmpty.toSeq constructors, Just loc)
            , pure (fromList [], Nothing)
            ]

    let loc = startLoc <> (fromMaybe nameLoc (typeVarBinderLoc <|> endLoc))
    (declarationName, name) <- globalNamesForCurrentModule name
    pure
        ( MkDeclaration
            { name = declarationName
            , syntax =
                DefineVariantType
                    { name
                    , typeParameters
                    , constructors = fmap (\(name, arguments, loc) -> (loc, name, arguments)) constructors
                    }
            , loc
            }
        )
  where
    constructorDefinition = do
        (name, startLoc) <- unqualifiedConstructorWithLoc
        (_, globalName) <- globalNamesForCurrentModule name

        (dataArguments, endLoc) <- option (fromList [], startLoc) (argumentsWithLoc type_)
        pure (globalName, dataArguments, startLoc <> endLoc)

defineExternalFunction :: Parser (Declaration Parsed)
defineExternalFunction = do
    startLoc <- single External
    literalName <- unqualifiedIdentifier
    _ <- single Colon
    type_ <- type_
    externalNameWithLoc <- optional do
        _ <- single Equals
        stringLit

    (declarationName, name) <- globalNamesForCurrentModule literalName

    let (loc, externalName) = case externalNameWithLoc of
            Just (externalName, endLoc) -> (startLoc <> endLoc, externalName)
            Nothing -> (startLoc <> getLoc type_, literalName)

    pure (MkDeclaration{name = declarationName, loc, syntax = DefineExternalFunction{name, type_, externalName, representations = ()}})

-- TODO: (k1 + ... + kn), (k1 * .. * kn)
type_ :: Parser (TypeSyntax Parsed)
type_ =
    chainr1
        typeWithExistential
        ( choice
            [ single TypeArrow *> pure (\type1 type2 -> TypeFunctionS (getLoc type1 <> getLoc type2) (fromList [type1]) type2)
            , single Arrow *> pure (\type1 type2 -> PureFunctionS (getLoc type1 <> getLoc type2) (fromList [type1]) type2)
            , effectArrow >>= \effect -> pure (\type1 type2 -> FunctionS (getLoc type1 <> getLoc type2) (fromList [type1]) effect type2)
            ]
        )
  where
    typeWithExistential =
        choice
            [ exists
            , typeWithOperator
            ]

    typeWithOperator =
        chainl1
            typeWithApplication
            ( choice
                [ single Plus *> pure (\type1 type2 -> TypeOperator (getLoc type1 <> getLoc type2) type1 TypeAdd type2)
                , single Minus *> pure (\type1 type2 -> TypeOperator (getLoc type1 <> getLoc type2) type1 TypeSubtract type2)
                , typeLiteralMultiply
                ]
            )
    typeLiteralMultiply =
        single Asterisk
            *> pure
                ( \type1 type2 -> case (type1, type2) of
                    (TypeIntLiteral _ n, other) -> TypeLiteralMultiply (getLoc type1 <> getLoc type2) n other
                    (other, TypeIntLiteral _ n) -> TypeLiteralMultiply (getLoc type1 <> getLoc type2) n other
                    _ -> undefined -- TODO: this should use NonLiteralMultiplication but we can't actually do that here
                    -- because chainl1 needs to return a pure function
                )

    typeWithApplication = do
        typeConstructor <- typeLeaf
        applications <- many @[_] $ argumentsWithLoc type_
        pure $
            foldl'
                (\constr (arguments, endLoc) -> TypeApplicationS (getLoc typeConstructor <> endLoc) constr arguments)
                typeConstructor
                applications
    typeLeaf =
        choice
            [ forall_
            , do
                (name, loc) <- constructorWithLoc
                applications <- many @[_] (argumentsWithLoc type_)
                case name of
                    MkParsedName{moduleName = Nothing, name = unqualifiedName} -> case unqualifiedName of
                        -- TODO: this doesn't allow using `Type` as a bare type constructor
                        "Type" -> case applications of
                            [(rep :<| Empty, appLoc)] -> pure (TypeS (loc <> appLoc) rep)
                            _ -> undefined
                        "ArrayRep" -> case applications of
                            [(rep :<| Empty, appLoc)] -> pure (ArrayRepS (loc <> appLoc) rep)
                            _ -> undefined
                        "Closure" -> case applications of
                            [(rep :<| Empty, appLoc)] -> pure (ClosureRepS (loc <> appLoc) rep)
                            _ -> undefined
                        _ -> do
                            let constructor = case unqualifiedName of
                                    "Effect" -> EffectS loc
                                    "Rep" -> RepS loc
                                    "Unit" -> ProductRepS loc mempty
                                    "Empty" -> SumRepS loc mempty
                                    "Boxed" -> PrimitiveRepS loc BoxedRep
                                    "PointerRep" -> PrimitiveRepS loc PointerRep
                                    "IntRep" -> PrimitiveRepS loc (IntRep 64)
                                    "Int32Rep" -> PrimitiveRepS loc (IntRep 32)
                                    "Int16Rep" -> PrimitiveRepS loc (IntRep 16)
                                    "Int8Rep" -> PrimitiveRepS loc (IntRep 8)
                                    "Kind" -> KindS loc
                                    "Integer" -> IntegerS loc
                                    _ -> TypeConstructorS loc name
                            pure $
                                foldl'
                                    (\constr (args, loc) -> TypeApplicationS (getLoc constr <> loc) constr args)
                                    constructor
                                    applications
                    _ ->
                        pure $
                            foldl'
                                (\constr (args, loc) -> TypeApplicationS (getLoc constr <> loc) constr args)
                                (TypeConstructorS loc name)
                                applications
            , do
                (name, loc) <- unqualifiedIdentifierWithLoc
                pure $ TypeVarS loc name
            , do
                (literal, literalTypeInBits, loc) <- intLit
                case literalTypeInBits of
                    Nothing -> pure ()
                    Just _ -> additionalParseError (SizeInTypeLevelInt loc)
                pure $ TypeIntLiteral loc literal
            , do
                (parameters, loc) <- argumentsWithLoc type_
                choice
                    [ do
                        _ <- single TypeArrow
                        result <- type_
                        pure (TypeFunctionS (loc <> getLoc result) parameters result)
                    , do
                        _ <- single Arrow
                        result <- type_
                        pure (PureFunctionS (loc <> getLoc result) parameters result)
                    , do
                        effect <- effectArrow
                        result <- type_
                        pure (FunctionS (loc <> getLoc result) parameters effect result)
                    , do
                        case parameters of
                            (type_ :<| Empty) -> pure type_
                            parameters -> pure (TupleS loc parameters)
                    ]
            , do
                startLoc <- single LBrace
                let recordField = do
                        key <- unqualifiedIdentifier
                        _ <- single Lexer.Colon
                        value <- type_
                        pure (key, value)

                fields <- recordField `sepBy1` comma
                -- We allow layout to insert a semicolon here
                _ <- optional semicolon
                endLoc <- single RBrace
                pure (RecordS (startLoc <> endLoc) fields)
            ]

effectArrow :: Parser (EffectSyntax Parsed)
effectArrow = do
    _ <- single EffArrowStart
    effect <- type_
    _ <- single EffArrowEnd
    pure effect

forall_ :: Parser (TypeSyntax Parsed)
forall_ = do
    startLoc <- single Lexer.Forall
    vars <- many1Seq typeVarBinder
    _ <- single Lexer.Period
    remainingType <- type_
    pure (ForallS (startLoc <> getLoc remainingType) vars remainingType)

exists :: Parser (TypeSyntax Parsed)
exists = do
    startLoc <- single Lexer.Exists
    binders <- many1Seq typeVarBinder
    _ <- single Lexer.Period
    remainingType <- type_

    let (invalidBinders, existentials) = partitionWithSeq (NonEmpty.toSeq binders) \case
            TypeVarBinderS{varName, kind, monomorphization = Parametric, visibility = Visible} -> Right (varName, kind)
            binder -> Left binder

    case invalidBinders of
        Empty -> pure ()
        _ ->
            registerFancyFailure
                (fromList (fmap (\binder -> ErrorCustom (InvalidExistentialBinder binder)) (toList invalidBinders)))

    case existentials of
        Empty ->
            {- this is only possible if all binders were invalid -}
            pure remainingType
        NonEmpty existentials -> pure (ExistsS (startLoc <> getLoc remainingType) existentials remainingType)

typeVarBinder :: Parser (ForallBinderS Parsed)
typeVarBinder =
    do
        monomorphization <- monomorphization
        choice
            [ do
                (varName, loc) <- unqualifiedIdentifierWithLoc
                pure (UnspecifiedBinderS{loc, varName, monomorphization})
            , do
                startLoc <- single LParen
                varName <- unqualifiedIdentifier
                _ <- single Colon
                varKind <- kind
                endLoc <- single RParen
                pure (TypeVarBinderS{loc = startLoc <> endLoc, monomorphization, varName, kind = varKind, visibility = Visible})
            , do
                startLoc <- single LBrace
                varName <- unqualifiedIdentifier
                _ <- single Colon
                varKind <- kind
                endLoc <- single RBrace
                pure (TypeVarBinderS{loc = startLoc <> endLoc, monomorphization, varName, kind = varKind, visibility = Inferred})
            ]

kind :: Parser (KindSyntax Parsed)
kind = type_

monomorphization :: Parser Monomorphization
monomorphization =
    choice
        [ single Asterisk *> pure Monomorphized
        , pure Parametric
        ]

pattern_ :: Parser (Pattern Parsed)
pattern_ = do
    firstPattern <- patternWithOperator
    rest <- many (single Pipe *> patternWithOperator)
    case rest of
        Empty -> pure firstPattern
        (_ :|> lastPattern) -> pure (OrPattern (getLoc firstPattern <> getLoc lastPattern) (firstPattern :<|| rest))

patternWithOperator :: Parser (Pattern Parsed)
patternWithOperator = do
    inner <- patternLeaf
    choice
        [ do
            _ <- single As
            (name, endLoc) <- unqualifiedIdentifierWithLoc
            pure (AsPattern (getLoc inner <> endLoc) () inner name)
        , do
            _ <- single Colon
            typeSignature <- type_
            pure (TypePattern (getLoc inner <> getLoc typeSignature) inner typeSignature)
        , pure inner
        ]
patternLeaf :: Parser (Pattern Parsed)
patternLeaf =
    choice
        [ do
            (name, loc) <- unqualifiedIdentifierWithLoc
            pure (VarPattern{loc = loc, ext = (), name = name, isShadowed = False})
        , do
            startLoc <- single Lexer.Shadow
            (name, endLoc) <- unqualifiedIdentifierWithLoc
            pure (VarPattern{loc = startLoc <> endLoc, ext = (), name = name, isShadowed = True})
        , do
            (name, startLoc) <- constructorWithLoc
            subPatterns <- optional (argumentsWithLoc pattern_)
            case subPatterns of
                Nothing ->
                    pure $
                        ConstructorPattern
                            { loc = startLoc
                            , constructorExt = ()
                            , constructor = name
                            , subPatterns = fromList []
                            }
                Just (subPatterns, endLoc) ->
                    pure $
                        ConstructorPattern
                            { loc = (startLoc <> endLoc)
                            , constructorExt = ()
                            , constructor = name
                            , subPatterns = subPatterns
                            }
        , do
            (patterns, loc) <- argumentsWithLoc pattern_
            case patterns of
                (pattern_ :<| Empty) -> pure pattern_
                _ -> pure $ TuplePattern loc patterns
        , do
            startLoc <- single LBrace
            fields <- recordField `sepBy1` comma
            _ <- optional semicolon
            endLoc <- single RBrace
            pure (RecordPattern (startLoc <> endLoc) fields)
        , do
            loc <- single Underscore
            pure (WildcardPattern loc)
        , do
            (int, literalTypeInBits, loc) <- intLit
            pure (IntLiteralPattern loc int literalTypeInBits)
        , do
            (string, loc) <- stringLit
            pure (StringLiteralPattern loc string)
        , do
            (double, loc) <- doubleLit
            pure (DoubleLiteralPattern loc double)
        ]
  where
    recordField = do
        (fieldName, loc) <- unqualifiedIdentifierWithLoc
        choice
            [ do
                _ <- single Equals
                fieldPattern <- pattern_
                pure (fieldName, fieldPattern)
            , pure (fieldName, VarPattern{loc, ext = (), name = fieldName, isShadowed = False})
            ]

expr :: Parser (Expr Parsed)
expr = label "expression" exprLoop
  where
    makeBinOp operator = \expr1 expr2 -> BinaryOperator (getLoc expr1 <> getLoc expr2) expr1 operator expr2

    exprLoop =
        choice
            [ loop
            , exprLogical
            ]

    exprLogical =
        exprCompare
            `chainl1` choice
                [ single DoubleAmpersand *> pure (makeBinOp And)
                , single DoublePipe *> pure (makeBinOp Or)
                ]

    exprCompare =
        exprAdd
            `chainl1` choice
                [ single Lexer.Less *> pure (makeBinOp Syntax.Less)
                , single Lexer.LessEqual *> pure (makeBinOp Syntax.LessEqual)
                , single Lexer.DoubleEqual *> pure (makeBinOp Syntax.Equal)
                , single Lexer.NotEqual *> pure (makeBinOp Syntax.NotEqual)
                , single Lexer.GreaterEqual *> pure (makeBinOp Syntax.GreaterEqual)
                , single Lexer.Greater *> pure (makeBinOp Syntax.Greater)
                ]

    exprAdd =
        exprMultiply
            `chainl1` choice
                [ single Lexer.Plus *> pure (makeBinOp Syntax.Add)
                , single Lexer.Minus *> pure (makeBinOp Syntax.Subtract)
                ]

    exprMultiply =
        exprFun
            `chainl1` choice
                [ single Lexer.Asterisk *> pure (makeBinOp Syntax.Multiply)
                , single Lexer.Slash *> pure (makeBinOp Syntax.Divide)
                ]
    exprFun = do
        funExpr <- exprRecordAccess
        applications <- many @[_] functionApplication
        pure $ foldl' (\expr application -> application expr) funExpr applications
    exprRecordAccess = do
        recordExpr <- exprLeaf
        fieldAccesses <- many @[_] do
            _ <- single Lexer.Period
            unqualifiedIdentifierWithLoc
        pure $
            foldl'
                ( \expr (field, endLoc) ->
                    RecordFieldAccess
                        { loc = getLoc expr <> endLoc
                        , record = expr
                        , field
                        , ext = ()
                        }
                )
                recordExpr
                fieldAccesses
    exprLeaf =
        choice
            [ do
                (name, loc) <- identifierWithLoc
                choice
                    [ do
                        _ <- single LBracket
                        typeArguments <- type_ `sepBy` comma
                        endLoc <- single RBracket
                        pure (VisibleTypeApplication (loc <> endLoc) name typeArguments () ())
                    , pure (Var{loc, instantiatedTypeArguments = (), name, representation = ()})
                    ]
            , do
                (name, loc) <- constructorWithLoc
                pure (DataConstructor{loc, name, valueRepresentation = (), instantiatedTypeArguments = ()})
            , do
                startLoc <- single Lexer.Lambda
                typeParameters <- option Empty do
                    _ <- single LBracket
                    parameters <- (swap <$> unqualifiedIdentifierWithLoc) `sepBy` comma
                    _ <- single RBracket
                    pure parameters
                parameters <- many pattern_
                _ <- single Arrow
                body <- expr
                pure (Syntax.Lambda (startLoc <> getLoc body) typeParameters parameters body)
            , do
                (literal, loc) <- stringLit
                pure (Syntax.StringLiteral loc literal)
            , do
                (integer, literalTypeInBits, loc) <- intLit
                pure (Syntax.IntLiteral loc integer literalTypeInBits)
            , do
                (float, loc) <- doubleLit
                pure (Syntax.DoubleLiteral loc float)
            , do
                startLoc <- single LBracket
                elements <- expr `sepEndBy` comma
                _ <- MegaParsec.many (single Lexer.Semicolon)
                endLoc <- single RBracket
                pure (Syntax.ArrayLiteral {loc = startLoc <> endLoc, elements, elementRepresentation = ()})
            , do
                (elements, loc) <- argumentsWithLoc expr
                case elements of
                    (expr :<| Empty) -> pure expr
                    _ -> pure (TupleLiteral loc elements)
            , do
                startLoc <- single Lexer.If
                condition <- expr
                _ <- optional semicolon
                _ <- single Lexer.Then
                thenBranch <- expr
                _ <- optional semicolon
                _ <- single Lexer.Else
                elseBranch <- expr
                pure (Syntax.If{loc = startLoc <> getLoc elseBranch, condition, thenBranch, elseBranch})
            , blockOrRecord
            , do
                startLoc <- single Lexer.Match
                scrutinee <- expr
                _ <- single LBrace
                cases <- fromList <$> matchCase `sepEndBy` semicolon
                endLoc <- single RBrace
                pure (Syntax.Match{loc = startLoc <> endLoc, scrutinee, cases, returnRepresentation = ()})
            ]

loop :: Parser (Expr Parsed)
loop = do
    startLoc <- single Lexer.Loop
    functionName <- unqualifiedIdentifier
    loopParameters <- arguments do
        parameterPattern <- pattern_
        _ <- single Lexer.Equals
        initialExpr <- expr
        pure (parameterPattern, initialExpr)
    _ <- single Lexer.Arrow
    loopBody <- expr
    pure (Syntax.Loop { loc = startLoc <> getLoc loopBody, functionName, loopParameters, loopBody })

blockOrRecord :: Parser (Expr Parsed)
blockOrRecord = do
    startLoc <- single Lexer.LBrace
    choice
        [ do
            endLoc <- single Lexer.RBrace
            pure (SequenceBlock (startLoc <> endLoc) mempty)
        , do
            firstRecordField <- try recordField
            rest <- option [] do
                _ <- comma
                recordField `sepEndBy1` comma
            _ <- optional semicolon
            -- TODO: error on duplicate keys (here and for record types)
            endLoc <- single Lexer.RBrace
            pure (RecordLiteral (startLoc <> endLoc) (NonEmpty.fromNonEmptyList (firstRecordField :| rest)))
        , do
            body <- statement `sepEndBy` semicolon
            endLoc <- single Lexer.RBrace
            pure (SequenceBlock (startLoc <> endLoc) body)
        ]
  where
    recordField :: Parser (Text, Expr Parsed)
    recordField = do
        key <- unqualifiedIdentifier
        _ <- single Lexer.Equals
        value <- expr
        pure (key, value)

matchCase :: Parser (MatchCase Parsed)
matchCase = do
    pattern_ <- pattern_
    _ <- single Arrow
    body <- expr
    pure (MkMatchCase{loc = getLoc pattern_ <> getLoc body, pattern_, body})

statement :: Parser (Statement Parsed)
statement =
    choice
        [ let_
        , do
            startLoc <- single Lexer.Use
            pattern_ <- pattern_
            rhs <- expr
            pure (Syntax.Use (startLoc <> getLoc rhs) pattern_ rhs)
        , do
            exprToRun <- expr
            pure (Run (getLoc exprToRun) exprToRun)
        ]

let_ :: Parser (Statement Parsed)
let_ = do
    startLoc <- single Lexer.Let
    boundPattern <- patternLeaf
    choice
        [ -- let x = e
          do
            _ <- single Lexer.Equals
            rhs <- expr
            pure (Syntax.Let (startLoc <> getLoc rhs) boundPattern rhs)
        , -- let f(x, y) = e
          do
            parameters <- arguments pattern_
            _ <- single Lexer.Equals
            body <- expr
            case boundPattern of
                VarPattern{name, isShadowed = False} ->
                    pure $
                        Syntax.LetFunction
                            { ext = ()
                            , loc = (startLoc <> getLoc body)
                            , name
                            , typeSignature = Nothing
                            , parameters = fmap (,()) parameters
                            , body
                            }
                _ -> customFailure (NonVarInFunctionDefinition (getLoc boundPattern))
        , do
            -- let f : Int -> Int ???
            _ <- single Lexer.Colon
            typeSig <- type_
            choice
                [ do
                    -- let f : Int -> Int = g
                    _ <- single Lexer.Equals
                    rhs <- expr
                    pure (Syntax.Let (startLoc <> getLoc rhs) (TypePattern (startLoc <> getLoc typeSig) boundPattern typeSig) rhs)
                , do
                    -- let f : Int -> Int; let f(x) = x
                    _ <- semicolon
                    _ <- single Lexer.Let
                    name <- unqualifiedIdentifier
                    parameters <- arguments pattern_
                    _ <- single Lexer.Equals
                    body <- expr
                    pure
                        ( Syntax.LetFunction
                            { ext = ()
                            , loc = (startLoc <> getLoc body)
                            , name
                            , typeSignature = (Just typeSig)
                            , parameters = fmap (,()) parameters
                            , body
                            }
                        )
                ]
        ]

functionApplication :: Parser (Expr Parsed -> Expr Parsed)
functionApplication = do
    (partialArgs, endLoc) <-
        argumentsWithLoc $
            choice
                [ Just <$> expr
                , single Underscore *> pure Nothing
                ]
    case sequence partialArgs of
        Nothing ->
            pure
                ( \inner ->
                    PartialApplication
                        { loc = (getLoc inner <> endLoc)
                        , functionExpr = inner
                        , partialArguments = partialArgs
                        }
                )
        Just arguments ->
            pure
                ( \inner ->
                    Application
                        { loc = getLoc inner <> endLoc
                        , representation = ()
                        , functionExpr = inner
                        , arguments
                        }
                )

import_ :: Parser Import
import_ = do
    startLoc <- single Lexer.Import
    (module_, moduleNameLoc) <- moduleName
    choice
        [ do
            _ <- single As
            (importedAs, endLoc) <- unqualifiedConstructorWithLoc
            pure
                ( ImportQualified
                    { loc = startLoc <> endLoc
                    , moduleName = module_
                    , importedAs
                    }
                )
        , do
            (identifiers, endLoc) <- argumentsWithLoc (unqualifiedIdentifier <|> unqualifiedConstructor)
            pure (ImportUnqualified (startLoc <> endLoc) module_ identifiers)
        , do
            -- `import std:Whatever/String` is equivalent to `import std:Whatever/String as String`
            let importedAs = NonEmpty.last module_.subModules
            pure (ImportQualified{loc = startLoc <> moduleNameLoc, moduleName = module_, importedAs})
        ]

moduleName :: Parser (ParsedModuleName, Loc)
moduleName = do
    packageName <- optional $ try $ unqualifiedIdentifierWithLoc <* single Colon

    subModules <- unqualifiedConstructorWithLoc `sepBy1` (single Slash)

    case packageName of
        Nothing ->
            pure
                ( MkParsedModuleName{package = Nothing, subModules = fmap fst subModules}
                , snd (NonEmpty.first subModules) <> snd (NonEmpty.last subModules)
                )
        Just (package, startLoc) ->
            pure
                ( MkParsedModuleName
                    { package = Just (MkPackageName package)
                    , subModules = fmap fst subModules
                    }
                , startLoc <> snd (NonEmpty.last subModules)
                )

argumentsWithLoc :: Parser a -> Parser (Seq a, Loc)
argumentsWithLoc parser = do
    startLoc <- single LParen
    args <- parser `sepBy` comma
    endLoc <- single RParen
    pure (args, startLoc <> endLoc)

arguments :: Parser a -> Parser (Seq a)
arguments parser = fmap fst $ argumentsWithLoc parser
