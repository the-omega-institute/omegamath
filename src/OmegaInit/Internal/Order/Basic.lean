module
public import Init.Internal.Order.Basic
public import OmegaInit.Control.State
public import OmegaInit.Control.StateRef
public import OmegaInit.Core
public import OmegaInit.Data.Option.Basic
public import OmegaInit.System.IO

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Lean.Order.CCPO.mk.noConfusion Lean.Order.CompleteLattice.mk.noConfusion Lean.Order.FlatOrder.inner Lean.Order.FlatOrder.inner_mk Lean.Order.FlatOrder.instOrder Lean.Order.FlatOrder.mk Lean.Order.FlatOrder.mk_inj Lean.Order.FlatOrder.mk_inner Lean.Order.FlatOrder.rel Lean.Order.PartialOrder.mk.noConfusion)
end Omega
namespace Omega.Lean.Order
export _root_.Lean.Order (CCPO CompleteLattice FlatOrder ImplicationOrder MonoBind PartialOrder ReverseImplicationOrder admissible admissible_and admissible_const_true admissible_pi admissible_pprod_fst admissible_pprod_snd chain chain_apply chain_conj chain_empty empty_chain instCCPOExceptT instCCPOPProd instCCPOProd instCCPOUnit instCompleteLatticePProd instCompleteLatticeProd instCompleteLatticeUnit instMonoBindExceptT instMonoBindOption instPartialOrderExceptT instPartialOrderOption instPartialOrderPProd instPartialOrderProd instPartialOrderUnit is_meet is_meet_pi is_meet_pprod is_sup is_sup_unique monotone monotone_apply monotone_bind monotone_compose monotone_const monotone_dite monotone_exceptTRun monotone_id monotone_ite monotone_of_monotone_apply monotone_readerTRun monotone_stateRefT'Run monotone_stateTRun «term_⊑_» «term⊥»)
end Omega.Lean.Order
namespace Omega.Lean.Order.CCPO
export _root_.Lean.Order.CCPO (casesOn ctorIdx has_csup mk noConfusion noConfusionType rec recOn toPartialOrder)
end Omega.Lean.Order.CCPO
namespace Omega.Lean.Order.CompleteLattice
export _root_.Lean.Order.CompleteLattice (casesOn ctorIdx has_sup mk noConfusion noConfusionType rec recOn toPartialOrder)
end Omega.Lean.Order.CompleteLattice
namespace Omega.Lean.Order.Example
export _root_.Lean.Order.Example (findF)
end Omega.Lean.Order.Example
namespace Omega.Lean.Order.FlatOrder.rel
export _root_.Lean.Order.FlatOrder.rel (bot casesOn rec recOn refl)
end Omega.Lean.Order.FlatOrder.rel
namespace Omega.Lean.Order.MonoBind
export _root_.Lean.Order.MonoBind (bind_mono_left bind_mono_right casesOn mk rec recOn)
end Omega.Lean.Order.MonoBind
namespace Omega.Lean.Order.PProd
export _root_.Lean.Order.PProd (fst monotone_fst monotone_mk monotone_snd snd)
end Omega.Lean.Order.PProd
namespace Omega.Lean.Order.PProd.chain
export _root_.Lean.Order.PProd.chain (chain_fst chain_snd fst snd)
end Omega.Lean.Order.PProd.chain
namespace Omega.Lean.Order.PartialOrder
export _root_.Lean.Order.PartialOrder (casesOn ctorIdx mk noConfusion noConfusionType rec recOn rel rel_antisymm rel_of_eq rel_refl rel_trans)
end Omega.Lean.Order.PartialOrder
namespace Omega.Lean.Order.Prod
export _root_.Lean.Order.Prod (is_sup_of_pprod mk_le mk_le_snd)
end Omega.Lean.Order.Prod
namespace Omega.Lean.Order.Unit
export _root_.Lean.Order.Unit (unit_le)
end Omega.Lean.Order.Unit
