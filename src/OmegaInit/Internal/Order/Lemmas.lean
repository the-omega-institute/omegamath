module
public import Init.Internal.Order.Lemmas
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Data.Array.Basic
public import OmegaInit.Data.List.Monadic
public import OmegaInit.Internal.Order.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.anyM.loop.congr_simp Array.anyM.loop.induct Array.foldlM.loop.eq_1 Array.foldlM.loop.induct Array.foldrM.fold.induct Array.forIn'.loop.induct Array.mapFinIdxM.map.induct Array.mapM.map.induct)
end Omega
namespace Omega.Lean.Order.Array
export _root_.Lean.Order.Array (monotone_allM monotone_anyM monotone_anyM_loop monotone_array_filterMapM monotone_array_forM monotone_array_forRevM monotone_findIdxM? monotone_findM? monotone_findRevM? monotone_findSomeM? monotone_findSomeRevM? monotone_flatMapM monotone_foldlM monotone_foldlM_loop monotone_foldrM monotone_foldrM_fold monotone_forIn monotone_forIn' monotone_forIn'_loop monotone_mapFinIdxM monotone_mapM monotone_modifyM)
end Omega.Lean.Order.Array
namespace Omega.Lean.Order.Functor
export _root_.Lean.Order.Functor (monotone_map)
end Omega.Lean.Order.Functor
namespace Omega.Lean.Order.List
export _root_.Lean.Order.List (monotone_allM monotone_anyM monotone_filterAuxM monotone_filterM monotone_filterRevM monotone_findM? monotone_findSomeM? monotone_foldlM monotone_foldrM monotone_forIn monotone_forIn' monotone_forIn'_loop monotone_forM monotone_mapM)
end Omega.Lean.Order.List
namespace Omega.Lean.Order.Option
export _root_.Lean.Order.Option (monotone_bindM monotone_elimM monotone_getDM monotone_mapM)
end Omega.Lean.Order.Option
namespace Omega.Lean.Order.Seq
export _root_.Lean.Order.Seq (monotone_seq)
end Omega.Lean.Order.Seq
namespace Omega.Lean.Order.SeqLeft
export _root_.Lean.Order.SeqLeft (monotone_seqLeft)
end Omega.Lean.Order.SeqLeft
namespace Omega.Lean.Order.SeqRight
export _root_.Lean.Order.SeqRight (monotone_seqRight)
end Omega.Lean.Order.SeqRight
