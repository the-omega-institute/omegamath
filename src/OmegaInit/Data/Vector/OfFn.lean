module
public import Init.Data.Vector.OfFn
public import OmegaInit.Data.Array.OfFn
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Vector.ofFn.eq_1)
end Omega
namespace Omega.Vector
export _root_.Vector (back_ofFn getElem?_ofFn getElem_ofFn idRun_ofFnM map_ofFn mem_ofFn ofFnM ofFnM_pure ofFnM_pure_comp ofFnM_zero ofFn_add ofFn_getElem ofFn_succ ofFn_succ')
end Omega.Vector
