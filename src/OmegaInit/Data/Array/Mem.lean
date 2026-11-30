module
public import Init.Data.Array.Mem
public import OmegaInit.Data.Array.Basic
public meta import OmegaInit.Prelude
public import OmegaInit.WFTactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Array
export _root_.Array (sizeOf_get sizeOf_getElem sizeOf_lt_of_mem tacticArray_get_dec tacticArray_mem_dec)
end Omega.Array
