module
public import Init.Data.Vector.Basic
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.Array.DecidableEq

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector Vector.cast.congr_simp Vector.cast.eq_1 Vector.drop.eq_1 Vector.extract.eq_1 Vector.mapFinIdxM.map Vector.mapFinIdxM.map.match_1 Vector.mk.congr_simp Vector.mk.inj Vector.mk.noConfusion Vector.mk.sizeOf_spec Vector.shrink.eq_1 Vector.take.eq_1 instDecidableEqVector instDecidableEqVector.decEq instDecidableEqVector.decEq.match_1)
end Omega
namespace Omega.Array
export _root_.Array (toVector)
end Omega.Array
namespace Omega.Vector
export _root_.Vector (Mem all allM any anyM append back back! back? casesOn cast contains count countP ctorIdx drop drop_eq_cast_extract elimAsArray elimAsList emptyWithCapacity eraseIdx eraseIdx! extract finIdxOf? find? findFinIdx? findM? findRev? findRevM? findSome? findSomeM? findSomeRev? findSomeRevM? firstM flatMap flatMapM flatten foldl foldlM foldr foldrM forM forM_eq_forM get getD head insertIdx insertIdx! instBEq instForIn'InferInstanceMembershipOfMonad instForMOfMonad instGetElemNatLt instHAppendHAddNat instInhabited instLE instLT instMembership instNonempty instNonemptyOfNatNat isEqv isPrefixOf leftpad lex map mapFinIdx mapFinIdxM mapIdx mapIdxM mapM markLinear markLinear_eq mem_toArray_iff mk noConfusion noConfusionType ofFn pop prod propagateMark propagateMark_eq push range range' rec recOn replace replicate reverse rightpad set set! setIfInBounds shrink shrink_eq_take singleton size size_toArray sum swap swapAt swapAt! swapIfInBounds tail tail_eq_cast_extract take take_eq_extract toArray toList uget unexpandMk unzip zip zipIdx zipWith «term#v[_,]»)
end Omega.Vector
namespace Omega.Vector.Mem
export _root_.Vector.Mem (casesOn mk rec recOn val)
end Omega.Vector.Mem
namespace Omega.Vector.Vector
export _root_.Vector.Vector (instRepr repr)
end Omega.Vector.Vector
