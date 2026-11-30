module
public import Init.Data.Vector.Basic
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.DecidableEq

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector Vector.cast.congr_simp Vector.mapFinIdxM.map Vector.mapFinIdxM.map.match_1 Vector.mk.congr_simp Vector.mk.inj Vector.mk.noConfusion)
end Omega
namespace Omega.Array
export _root_.Array (toVector)
end Omega.Array
namespace Omega.Vector
export _root_.Vector (Mem all any append back back? casesOn cast count countP drop drop_eq_cast_extract eraseIdx extract find? findSome? flatMap flatten foldl foldlM foldr get insertIdx instBEq instGetElemNatLt instHAppendHAddNat instLE instLT instMembership isEqv lex map mapFinIdx mapFinIdxM mapIdx mapIdxM mem_toArray_iff mk noConfusion noConfusionType ofFn pop prod push range range' rec recOn replicate reverse set setIfInBounds size size_toArray sum swap take toArray toList unzip zip zipIdx zipWith)
end Omega.Vector
namespace Omega.Vector.Mem
export _root_.Vector.Mem (casesOn mk rec recOn val)
end Omega.Vector.Mem
