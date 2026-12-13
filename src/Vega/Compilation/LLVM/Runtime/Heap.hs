{-# OPTIONS_GHC -Wno-missing-export-lists #-}

{- | These definitions follow runtime/src/heap.rs and are mostly necessary since we need to
generate some runtime objects (in particular info tables) at compile time
-}
module Vega.Compilation.LLVM.Runtime.Heap where

import Data.Word (Word64)
import GHC.Generics (Generic)
import Relude (Int)
import Vega.Compilation.LLVM.Runtime.ToLLVMConstant (CEnum (..), CStruct (..), CUnion (..), ToLLVMConstant)
import Vega.Alignment (Alignment)
import qualified Vega.Alignment as Alignment

data InfoTable = MkInfoTable
    { objectType :: ObjectType
    , layout :: Layout
    }
    deriving stock (Generic)
    deriving (ToLLVMConstant) via CStruct InfoTable

data ObjectType
    = Boxed
    | Array
    | StaticArray
    | LargeBoxed
    | LargeArray
    | Null
    deriving stock (Generic)
    deriving (ToLLVMConstant) via CEnum ObjectType

data Layout
    = BoxedLayout BoxedLayout
    | ArrayLayout ArrayLayout
    deriving stock (Generic)
    deriving (ToLLVMConstant) via CUnion Layout

data BoxedLayout = MkBoxedLayout
    { -- This is technically a CSize in the runtime but that's a CSize in the *target*, not in
      -- the compiler. So to do this properly, we would need to thread the information about
      -- the target through serialization.
      -- For now, we just assume that all ints are 64 bit on the target platform.
      sizeInBytes :: Word64
    , boxedCount :: Word64
    }
    deriving stock (Generic)
    deriving (ToLLVMConstant) via CStruct BoxedLayout

data ArrayLayout = MkArrayLayout
    { elementStrideInBytes :: Word64
    , elementBoxedCount :: Word64
    }
    deriving stock (Generic)
    deriving (ToLLVMConstant) via CStruct ArrayLayout

heapAlignment :: Alignment
heapAlignment = Alignment.fromValue 8

{- | The size of the object header in bytes.
The actual object data starts just after this.
-}
headerSize :: Int
headerSize = 8

-- | The offset of the (64 bit) length field from the start of the object data (just *after* the header)
-- This includes the size of the header
arrayLengthOffset :: Int
arrayLengthOffset = 8

-- | The offset of the actual array contents from the start of the object data (just *after* the header)
-- This includes the size of the header
arrayContentOffset :: Int
arrayContentOffset = 16

majorRememberedBitMask :: Word64
majorRememberedBitMask = 0b110

isMajorButNotRemembered :: Word64
isMajorButNotRemembered = 0b010

