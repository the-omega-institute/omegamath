module
public import Init.Data.Range.Polymorphic.Lemmas
public import OmegaInit.Data.Range.Polymorphic.Iterators

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.least.congr_simp Std.Rcc.forIn'_eq_ite.match_1 Std.Rcc.size.eq_1 Std.Rci.size.eq_1 Std.Rco.size.eq_1 Std.Ric.size.eq_1 Std.Rii.size.eq_1 Std.Rio.size.eq_1 Std.Roc.forIn'_eq_match.match_1 Std.Roc.size.eq_1 Std.Roi.size.eq_1 Std.Roo.size.eq_1 Std.Rxc.Iterator.toList_eq_match.match_1)
end Omega
namespace Omega.Std.PRange.UpwardEnumerable
export _root_.Std.PRange.UpwardEnumerable (exists_of_succ_le exists_of_succ_lt)
end Omega.Std.PRange.UpwardEnumerable
namespace Omega.Std.Rcc
export _root_.Std.Rcc (mem_succ_succ_iff succ_mem_succ_succ_iff)
end Omega.Std.Rcc
namespace Omega.Std.Rci
export _root_.Std.Rci (mem_succ_iff size_eq_match_rci succ_mem_succ_succ_iff)
end Omega.Std.Rci
namespace Omega.Std.Rco
export _root_.Std.Rco (mem_succ_succ_iff succ_mem_succ_succ_iff)
end Omega.Std.Rco
namespace Omega.Std.Ric
export _root_.Std.Ric (mem_iff_mem_rcc mem_of_mem_rcc mem_of_mem_roc succ_mem_succ_iff)
end Omega.Std.Ric
namespace Omega.Std.Rii
export _root_.Std.Rii (mem_iff_mem_rci)
end Omega.Std.Rii
namespace Omega.Std.Rio
export _root_.Std.Rio (mem_iff_mem_rco mem_of_mem_rco mem_of_mem_roo mem_succ_iff succ_mem_succ_iff)
end Omega.Std.Rio
namespace Omega.Std.Roc
export _root_.Std.Roc (mem_of_mem_of_le mem_succ_succ_iff succ_mem_succ_succ_iff)
end Omega.Std.Roc
namespace Omega.Std.Roi
export _root_.Std.Roi (mem_of_mem_of_le mem_succ_iff succ_mem_succ_succ_iff)
end Omega.Std.Roi
namespace Omega.Std.Roo
export _root_.Std.Roo (mem_of_mem_of_le mem_succ_succ_iff succ_mem_succ_succ_iff)
end Omega.Std.Roo
