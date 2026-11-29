module
public import Init.Data.Vector.Lemmas
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (eq_mk ext flatMap_replicate flatten_replicate_replicate flatten_replicate_singleton getElem?_flatMap getElem?_flatten getElem?_mk getElem_flatMap getElem_flatten mem_mk mk_isEqv_mk toArray_beq_toArray toArray_inj)
end Omega.Vector
