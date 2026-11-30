module
public import Init.WFTactics
public import OmegaInit.Data.Nat.Basic
public meta import OmegaInit.Prelude
public import OmegaInit.WF

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (tacticClean_wf tacticDecreasing_tactic tacticDecreasing_trivial tacticDecreasing_trivial_pre_omega tacticDecreasing_with_ tacticSimp_wf)
end Omega
