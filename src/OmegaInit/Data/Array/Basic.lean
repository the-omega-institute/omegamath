module
public import Init.Data.Array.Basic
public import OmegaInit.Control.Do
public import OmegaInit.Control.Id
public import OmegaInit.Data.Array.Set
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.GetElem
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.anyM.loop Array.filterMapM.match_1 Array.findSomeM?.match_1 Array.foldlM.loop Array.foldlM.loop.match_1 Array.foldrM.fold Array.forIn'.loop Array.forIn'.loop.match_1 Array.isEqvAux.match_1 Array.mapM.map Array.ofFn.go Array.ofFn.go.match_1 Array.reverse.loop Array.reverse.loop.eq_def Array.reverse.termination Array.set.congr_simp Array.size.eq_1 Array.uget.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (Mem all allM any anyM append emptyWithCapacity_eq eraseIdxIfInBounds ext ext' filter filterM filterMap filterMapM filterRevM find? findM? findSome? findSomeM? flatMap flatMapM flatten foldl foldlM foldr foldrM forIn' forM forRevM getElem?_toList getElem_mem getElem_toList instAppend instBEq instForIn'InferInstanceMembershipOfMonad instForMOfMonad instGetElemUSizeLtNatToNatSize instLE instLT instMembership isEmpty isEqv isEqvAux map mapM markLinear markLinear_eq mem_def mkEmpty_eq ofFn propagateMark propagateMark_eq replicate reverse size_eq_length_toList size_push size_set size_swap swap take toArray_toList uget uset zipWith zipWithM zipWithMAux)
end Omega.Array
namespace Omega.Array.Mem
export _root_.Array.Mem (casesOn mk rec recOn val)
end Omega.Array.Mem
namespace Omega.List
export _root_.List (getElem_toArray mem_toArray size_toArray toList_toArray)
end Omega.List
