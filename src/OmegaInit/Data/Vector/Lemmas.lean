module
public import Init.Data.Vector.Lemmas
public import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Vector.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Vector
export _root_.Vector (eq_mk ext flatMap_replicate flatten_replicate_replicate flatten_replicate_singleton getElem?_extract getElem?_flatMap getElem?_flatten getElem?_mk getElem_cast getElem_extract getElem_flatMap getElem_flatten getElem_mk getElem_replicate getElem_reverse mem_mk mk_eq mk_isEqv_mk replicate_eq_mk_replicate toArray_beq_toArray toArray_inj)
end Omega.Vector
