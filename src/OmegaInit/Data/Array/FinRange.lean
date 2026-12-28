module
public import Init.Data.Array.FinRange
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.finRange.eq_1)
end Omega
namespace Omega.Array
export _root_.Array (finRange finRange_reverse finRange_succ finRange_succ_last finRange_zero getElem_finRange size_finRange)
end Omega.Array
