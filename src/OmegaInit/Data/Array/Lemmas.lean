module
public import Init.Data.Array.Lemmas
public import OmegaInit.Core
public import OmegaInit.Data.Array.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Option.getD.eq_1 Option.getD.eq_2)
end Omega
namespace Omega.Array
export _root_.Array (size_replicate append_eq_empty_iff append_eq_toArray_iff array₂_induction array₃_induction empty_eq_append_iff eq_empty_iff_size_eq_zero eq_empty_of_map_eq_empty eq_empty_of_size_eq_zero length_toList map_append map_empty map_eq_empty_iff map_id map_id' map_id'' map_map map_push map_singleton singleton_eq_toArray_singleton size_append size_eq_zero_iff size_map toArray_eq_append_iff toList_eq_nil_iff toList_eraseIdxIfInBounds toList_inj toList_map)
end Omega.Array
namespace Omega.List
export _root_.List (map_toArray)
end Omega.List

namespace Omega.Array
export _root_.Array (beq_empty_eq empty_beq_eq size_eq_of_beq push_beq_push replicate_beq_replicate)
end Omega.Array

namespace Omega.Array
export _root_.Array (
  size_empty size_singleton size_pos_iff push_empty
  isEmpty_empty push_eq_append append_singleton push_eq_append_singleton
  append_singleton_assoc eq_empty_of_append_eq_empty size_replicate toList_replicate
  replicate_zero replicate_one replicate_succ replicate_succ'
  replicate_append_replicate map_replicate getElem_singleton lt_of_getElem)
end Omega.Array
