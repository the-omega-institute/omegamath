module
public import Init.Data.List.SplitOn.Basic
public import OmegaInit.Data.List.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (List.splitOnP.go)
end Omega
namespace Omega.List
export _root_.List (splitOn splitOnP splitOnPPrepend splitOnPTR splitOnP_eq_splitOnPTR)
end Omega.List
