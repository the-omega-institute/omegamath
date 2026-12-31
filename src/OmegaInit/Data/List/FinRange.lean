module
public import Init.Data.List.FinRange
public import OmegaInit.Data.List.OfFn

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.List
export _root_.List (finRange finRange_reverse finRange_succ finRange_succ_last finRange_zero getElem_finRange length_finRange mem_finRange)
end Omega.List
