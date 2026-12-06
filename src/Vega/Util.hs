{-# LANGUAGE AllowAmbiguousTypes #-}
{-# LANGUAGE ApplicativeDo #-}

module Vega.Util (
    seqAny2,
    zipWithSeqM,
    compose,
    unzip3Seq,
    findSeq,
    mapAccumLM,
    forAccumLM,
    viaList,
    constructorNames,
    Untagged (..),
    for2,
    partitionWithSeq,
    frequencies,
    forIndexed,
    forIndexed_,
    indexed,
    forFoldLM,
    These (..),
    zipWithLongest,
    spanMaybe,
    takeWithPadding,
    partitionMapM,
    type (?),
    decodeOsPathUnchecked,
    smallestPowerOfTwoFitting,
    Sign (..),
    allEqual,
) where

import Control.Exception (throw)
import Data.Bits qualified as Bits
import Data.Foldable qualified as Foldable
import Data.HashMap.Strict qualified as HashMap
import Data.Sequence (Seq (..))
import Data.Traversable (for)
import GHC.Exts (IsList (..), Symbol)
import GHC.Generics (C1, Generic (Rep), M1, Meta (..), (:+:))
import GHC.TypeLits (KnownSymbol, symbolVal)
import Relude hiding (toList)
import System.OsPath (OsPath)
import System.OsPath qualified as OsPath
import qualified Data.Vector.Strict as Strict
import qualified Data.Vector.Unboxed as Unboxed

{- | Check if any two elements in two @Seq@s zipped together pairwise satisfy some predicate.

    If one of the Seqs is longer than the other, the remaining elements of that Seq are discarded.

    O(min(n,m)) if none of the elements satisfy the predicate or O(i) if the predicate first becomes true at index i
-}
seqAny2 :: (a -> b -> Bool) -> Seq a -> Seq b -> Bool
seqAny2 _predicate Empty _ = False
seqAny2 _predicate _ Empty = False
seqAny2 predicate (x :<| xs) (y :<| ys) = predicate x y || seqAny2 predicate xs ys

zipWithSeqM :: (Applicative f) => (a -> b -> f c) -> Seq a -> Seq b -> f (Seq c)
zipWithSeqM _ Empty _ = pure Empty
zipWithSeqM _ _ Empty = pure Empty
zipWithSeqM f (x :<| xs) (y :<| ys) = do
    z <- f x y
    rest <- zipWithSeqM f xs ys
    pure (z :<| rest)

compose :: (Foldable f) => f (a -> a) -> a -> a
compose functions = coerce $ foldMap Endo functions

unzip3Seq :: Seq (a, b, c) -> (Seq a, Seq b, Seq c)
unzip3Seq Empty = (Empty, Empty, Empty)
unzip3Seq ((a, b, c) :<| rest) = do
    let (as, bs, cs) = unzip3Seq rest
    (a :<| as, b :<| bs, c :<| cs)

findSeq :: (a -> Bool) -> Seq a -> Maybe a
findSeq _predicate Empty = Nothing
findSeq predicate (x :<| rest)
    | predicate x = Just x
    | otherwise = findSeq predicate rest

mapAccumLM :: (Monad m, Traversable t) => (s -> a -> m (s, b)) -> s -> t a -> m (s, t b)
mapAccumLM f initial traversable =
    swap <$> flip runStateT initial do
        traverse
            ( \a -> do
                current <- get
                (next, b) <- lift $ f current a
                put next
                pure b
            )
            traversable

forAccumLM :: (Monad m, Traversable t) => s -> t a -> (s -> a -> m (s, b)) -> m (s, t b)
forAccumLM initial traversable f = mapAccumLM f initial traversable

constructorNames :: forall a. (ConstructorNamesG (Rep a)) => Seq Text
constructorNames = constructorNamesG @(Rep a)

{-# SPECIALIZE viaList :: Seq a -> Strict.Vector a #-}
{-# SPECIALIZE viaList :: Strict.Vector a -> Seq a #-}
{-# SPECIALIZE viaList :: Unboxed.Unbox a => Unboxed.Vector a -> Seq a #-}
{-# SPECIALIZE viaList :: Unboxed.Unbox a => Seq a -> Unboxed.Vector a  #-}
viaList :: forall list1 list2. (IsList list1, IsList list2, Item list1 ~ Item list2) => list1 -> list2
viaList = fromList . toList

class ConstructorNamesG f where
    constructorNamesG :: Seq Text

instance {-# OVERLAPPING #-} (KnownSymbol name) => ConstructorNamesG (C1 (MetaCons name _fixity _strictness) _f) where
    constructorNamesG = [fromString (symbolVal (Proxy :: Proxy name))]

instance (ConstructorNamesG f, ConstructorNamesG g) => ConstructorNamesG (f :+: g) where
    constructorNamesG = constructorNamesG @f <> constructorNamesG @g

instance {-# OVERLAPPABLE #-} (ConstructorNamesG f) => ConstructorNamesG (M1 _i _c f) where
    constructorNamesG = constructorNamesG @f

newtype Untagged a = MkUntagged a

for2 :: forall f a b c d. (Monad f) => Seq a -> Seq b -> (a -> b -> f (c, d)) -> f (Seq c, Seq d)
for2 xs ys f = go [] [] xs ys
  where
    go leftAcc rightAcc Empty _ = pure (leftAcc, rightAcc)
    go leftAcc rightAcc _ Empty = pure (leftAcc, rightAcc)
    go leftAcc rightAcc (x :<| xs) (y :<| ys) = do
        (x', y') <- f x y
        go (leftAcc :|> x') (rightAcc :|> y') xs ys

partitionWithSeq :: forall a b c. Seq a -> (a -> Either b c) -> (Seq b, Seq c)
partitionWithSeq seq f = do
    let (list1, list2) = partitionWith f (toList seq)
    (viaList list1, viaList list2)

frequencies :: (Foldable f, Hashable a) => f a -> HashMap a Int
frequencies foldable = flip execState mempty do
    for_ foldable \x -> do
        let update = \case
                Nothing -> Just 1
                Just n -> Just (n + 1)
        modify' (HashMap.alter update x)

forIndexed :: forall t f a b. (Traversable t, Applicative f) => t a -> (a -> Int -> f b) -> f (t b)
forIndexed traversable f =
    flip evalState 0 $
        getCompose $
            for @t @(Compose (State Int) f) traversable \x -> Compose $ do
                i <- state (\i -> (i, i + 1))
                pure (f x i)

forIndexed_ :: forall t f a. (Traversable t, Applicative f) => t a -> (a -> Int -> f ()) -> f ()
forIndexed_ traversable f =
    flip evalState 0 $
        getCompose $
            for_ @t @(Compose (State Int) f) traversable \x -> Compose $ do
                i <- state (\i -> (i, i + 1))
                pure (f x i)

indexed :: (Traversable t) => t a -> t (Int, a)
indexed traversable = runIdentity $ forIndexed traversable \x i -> pure (i, x)

forFoldLM :: forall s m f a. (Foldable f, Monad m) => f a -> s -> (s -> a -> m s) -> m s
forFoldLM foldable initial f = foldlM f initial foldable

data These a b = This a | That b | Both a b

zipWithLongest :: (These a b -> c) -> Seq a -> Seq b -> Seq c
zipWithLongest f seq1 seq2 = case (seq1, seq2) of
    (Empty, Empty) -> Empty
    (x :<| xs, y :<| ys) -> f (Both x y) :<| zipWithLongest f xs ys
    (x :<| xs, Empty) -> f (This x) :<| zipWithLongest f xs Empty
    (Empty, y :<| ys) -> f (That y) :<| zipWithLongest f Empty ys

spanMaybe :: (a -> Maybe b) -> Seq a -> (Seq b, Seq a)
spanMaybe f seq = go [] seq
  where
    go passed = \case
        Empty -> (passed, Empty)
        (x :<| xs)
            | Just y <- f x -> go (passed :|> y) xs
            | otherwise -> (passed, x :<| xs)

takeWithPadding :: Int -> a -> [a] -> [a]
takeWithPadding 0 _padding _list = []
takeWithPadding n padding [] = replicate n padding
takeWithPadding n padding (x : xs) = x : takeWithPadding (n - 1) padding xs

partitionMapM :: (Monad m) => (a -> m (Maybe b)) -> [a] -> m ([b], [a])
partitionMapM f list = go [] [] list
  where
    go passed failed [] = pure (passed, failed)
    go passed failed (x : xs) =
        f x >>= \case
            Nothing -> go passed (x : failed) xs
            Just y -> go (y : passed) failed xs

type (?) :: Symbol -> a -> a
type (?) _label x = x

decodeOsPathUnchecked :: OsPath -> FilePath
decodeOsPathUnchecked osPath = case OsPath.decodeUtf osPath of
    Left exception -> throw exception
    Right filePath -> filePath

smallestPowerOfTwoFitting :: Int -> Int
smallestPowerOfTwoFitting n = Bits.finiteBitSize n - Bits.countLeadingZeros (n - 1)

data Sign = Signed | Unsigned
    deriving (Show, Eq, Ord, Generic)

allEqual :: (Foldable f, Eq a) => f a -> Bool
allEqual f = case Foldable.toList f of
    [] -> True
    (x : rest) -> all (== x) rest
