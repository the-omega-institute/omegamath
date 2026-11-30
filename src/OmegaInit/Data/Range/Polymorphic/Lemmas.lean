module
public import Init.Data.Range.Polymorphic.Lemmas
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.Order.Lemmas
public import OmegaInit.Data.Range.Polymorphic.Iterators

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.least.congr_simp Std.Rcc.forIn'_eq_ite.match_1 Std.Rcc.size.eq_1 Std.Rcc.toArray.congr_simp Std.Rcc.toList.congr_simp Std.Rci.size.eq_1 Std.Rci.toArray.congr_simp Std.Rci.toList.congr_simp Std.Rco.size.eq_1 Std.Rco.toArray.congr_simp Std.Rco.toList.congr_simp Std.Ric.size.eq_1 Std.Ric.toArray.congr_simp Std.Ric.toList.congr_simp Std.Rii.size.eq_1 Std.Rii.toArray.congr_simp Std.Rii.toList.congr_simp Std.Rio.size.eq_1 Std.Rio.toArray.congr_simp Std.Rio.toList.congr_simp Std.Roc.forIn'_eq_match.match_1 Std.Roc.size.eq_1 Std.Roc.toArray.congr_simp Std.Roc.toList.congr_simp Std.Roi.size.eq_1 Std.Roi.toArray.congr_simp Std.Roi.toList.congr_simp Std.Roo.size.eq_1 Std.Roo.toArray.congr_simp Std.Roo.toList.congr_simp Std.Rxc.Iterator.toList_eq_match.match_1)
end Omega
namespace Omega.Std
export _root_.Std (toList_roc_eq_toList_rcc_of_isSome_succ? toList_roi_eq_toList_rci_of_isSome_succ? toList_roo_eq_toList_rco_of_isSome_succ?)
end Omega.Std
namespace Omega.Std.PRange.UpwardEnumerable
export _root_.Std.PRange.UpwardEnumerable (exists_of_succ_le exists_of_succ_lt)
end Omega.Std.PRange.UpwardEnumerable
namespace Omega.Std.Rcc
export _root_.Std.Rcc (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_roc mem_succ_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_if_rcc size_eq_if_roc size_eq_ite_rcc size_eq_ite_roc succ_mem_succ_succ_iff toArray_eq_if_roc toArray_eq_ite_roc toList_eq_if_roc toList_eq_ite_roc toList_eq_nil_iff toList_eq_toList_rco toList_toArray)
end Omega.Std.Rcc
namespace Omega.Std.Rci
export _root_.Std.Rci (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_roi mem_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rci size_eq_size_roi succ_mem_succ_succ_iff toList_eq_toList_roi toList_ne_nil toList_toArray)
end Omega.Std.Rci
namespace Omega.Std.Rco
export _root_.Std.Rco (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_roo mem_succ_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_if_rcc size_eq_if_roo size_eq_ite_rcc size_eq_ite_roo succ_mem_succ_succ_iff toArray_eq_if_roo toArray_eq_ite_roo toList_eq_if_rco toList_eq_if_roo toList_eq_ite_rco toList_eq_ite_roo toList_eq_nil_iff toList_toArray)
end Omega.Std.Rco
namespace Omega.Std.Ric
export _root_.Std.Ric (eq_succMany?_of_toList_eq_append_cons forIn'_eq_forIn'_rcc getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_iff_mem_rcc mem_of_mem_rcc mem_of_mem_roc mem_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rcc size_eq_match_roc succ_mem_succ_iff toArray_ne_empty toList_eq_if_roc toList_eq_ite_roc toList_eq_match_rcc toList_eq_toList_rcc toList_ne_nil toList_toArray)
end Omega.Std.Ric
namespace Omega.Std.Rii
export _root_.Std.Rii (eq_succMany?_of_toList_eq_append_cons forIn'_eq_match_rci getElem?_toList_eq getElem_toList_eq isEmpty_iff isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_iff_mem_rci mem_toArray mem_toList size_eq_match_rci size_eq_match_roi toList_eq_match_rci toList_eq_match_roi toList_eq_nil_iff toList_toArray)
end Omega.Std.Rii
namespace Omega.Std.Rio
export _root_.Std.Rio (eq_succMany?_of_toList_eq_append_cons forIn'_eq_forIn'_rco getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_iff_mem_rco mem_of_mem_rco mem_of_mem_roo mem_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rcc size_eq_match_roc succ_mem_succ_iff toArray_eq_match_rco toList_eq_if_roo toList_eq_ite_roo toList_eq_match_rco toList_eq_nil_iff toList_eq_toList_rco toList_toArray)
end Omega.Std.Rio
namespace Omega.Std.Roc
export _root_.Std.Roc (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_of_le mem_succ_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rcc size_eq_match_roc succ_mem_succ_succ_iff toArray_eq_match toArray_eq_match_rcc toList_eq_match toList_eq_match_rcc toList_eq_nil_iff toList_eq_toList_roo toList_toArray)
end Omega.Std.Roc
namespace Omega.Std.Roi
export _root_.Std.Roi (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_of_le mem_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rci size_eq_match_roi succ_mem_succ_succ_iff toList_eq_match toList_eq_match_rci toList_eq_nil_iff toList_toArray)
end Omega.Std.Roi
namespace Omega.Std.Roo
export _root_.Std.Roo (eq_succMany?_of_toList_eq_append_cons getElem?_toList_eq getElem_toList_eq isEmpty_iff_forall_not_mem isSome_succMany?_of_lt_length_toList length_toList mem_of_mem_of_le mem_succ_succ_iff mem_toArray_iff_mem mem_toList_iff_mem size_eq_match_rcc size_eq_match_roc succ_mem_succ_succ_iff toArray_eq_match_rco toList_eq_match toList_eq_match_rco toList_eq_nil_iff toList_toArray)
end Omega.Std.Roo
namespace Omega.Std.Rxi.Iterator
export _root_.Std.Rxi.Iterator (toList_eq_match)
end Omega.Std.Rxi.Iterator
