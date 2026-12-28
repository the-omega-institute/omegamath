module
public import Init.Data.Array.QSort.Basic
public import OmegaInit.Data.Ord.Basic
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.qpartition.congr_simp Vector.swap.congr_simp)
end Omega
namespace Omega.Array
export _root_.Array (qpartition qsort qsortOrd)
end Omega.Array
