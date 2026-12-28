module
public import Init.Data.Array.Basic
public import OmegaInit.Control.Do
public import OmegaInit.Control.Id
public import OmegaInit.Data.Array.Set
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.ToArrayImpl
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Repr
public import OmegaInit.Data.UInt.BasicAux
public import OmegaInit.GetElem
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.anyM.loop Array.anyM.loop.eq_def Array.eraseIdx.congr_simp Array.filterMapM.match_1 Array.findIdx?.eq_1 Array.findIdx?.loop Array.findIdx?.loop.eq_def Array.findSomeM?.match_1 Array.foldlM.loop Array.foldlM.loop.match_1 Array.foldrM.fold Array.forIn'.loop Array.forIn'.loop.match_1 Array.isEqvAux.match_1 Array.mapFinIdxM.map Array.mapFinIdxM.map.match_1 Array.mapM.map Array.mapM.map.eq_def Array.ofFn.go Array.ofFn.go.match_1 Array.pop.eq_1 Array.reverse.loop Array.reverse.loop.eq_def Array.reverse.termination Array.set.congr_simp Array.size.eq_1 Array.swap.congr_simp Array.uget.eq_1 Array.usize.eq_1 Array.zipWithMAux.eq_def PSigma.mk.congr_simp «term#[_,]»)
end Omega
namespace Omega.Array
export _root_.Array (Mem all allDiff allM any anyM anyMUnsafe append appendList back back! back? contains count countP drop drop_eq_extract elem emptyWithCapacity_eq erase eraseIdx eraseIdx! eraseIdxIfInBounds eraseP eraseReps ext ext' filter filterM filterMap filterMapM filterRevM finIdxOf? find? findFinIdx? findIdx findIdx? findIdx?_eq_map_findFinIdx?_val findIdxM? findM? findRev? findRevM? findSome! findSome? findSomeM? findSomeRev? findSomeRevM? firstM flatMap flatMapM flatten foldl foldlM foldlMUnsafe foldr foldrM foldrMUnsafe forIn' forIn'Unsafe forIn'_eq_forIn' forM forM_eq_forM forRevM getElem!_toList getElem?_toList getElem_mem getElem_toList getEvenElems getMax? idxOf idxOf? idxOfAux insertIdx insertIdx! insertIdxIfInBounds instAppend instBEq instEmptyCollection instForIn'InferInstanceMembershipOfMonad instForMOfMonad instFunctor instGetElemUSizeLtNatToNatSize instHAppendList instInhabited instLE instLT instMembership instRepr isEmpty isEqv isEqvAux isPrefixOf isPrefixOfAux leftpad map mapFinIdx mapFinIdxM mapIdx mapIdxM mapM markLinear markLinear_eq mem_def mem_toArray mkEmpty_eq modify modifyM modifyMUnsafe modifyOp ofFn partition pop popWhile popWhile_empty prod propagateMark propagateMark_eq range range' reduceOption replace replicate repr reverse rightpad shrink singleton size_eq_length_toList size_eraseIdx size_pop size_push size_set size_swap sum swap swapAt swapAt! swapIfInBounds take takeWhile take_eq_extract toArrayAux_eq toArray_toList toListAppend toListImpl uget ugetBorrowed unzip uset usize zip zipIdx zipWith zipWithAll zipWithM zipWithMAux)
end Omega.Array
namespace Omega.Array.Mem
export _root_.Array.Mem (casesOn mk rec recOn val)
end Omega.Array.Mem
namespace Omega.List
export _root_.List (getElem!_toArray getElem?_toArray getElem_toArray mem_toArray size_toArray toList_toArray)
end Omega.List
