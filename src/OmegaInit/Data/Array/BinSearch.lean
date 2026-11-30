module
public import Init.Data.Array.BinSearch
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Array.insertIdx.congr_simp)
end Omega
namespace Omega.Array
export _root_.Array (binInsert binInsertM binSearch binSearchAux binSearchContains)
end Omega.Array
