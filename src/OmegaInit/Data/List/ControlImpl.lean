module
public import Init.Data.List.ControlImpl
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.List.Impl

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.flatMapM.eq_1 List.flatMapM.loop.eq_def List.flatMapM.loop.induct_unfolding List.flatMapM.match_1.congr_eq_1 List.flatMapM.match_1.congr_eq_2 List.flatMapMTR.eq_1 List.flatMapMTR.loop List.flatMapMTR.loop.eq_1 List.flatMapMTR.loop.eq_2 List.flatMapMTR.loop.eq_def List.flatMapMTR.match_1)
end Omega
namespace Omega.List
export _root_.List (flatMapMTR flatMapM_eq_flatMapMTR)
end Omega.List
