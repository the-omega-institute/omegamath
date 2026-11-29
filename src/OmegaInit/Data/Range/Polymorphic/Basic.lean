module
public import Init.Data.Range.Polymorphic.Basic
public import OmegaInit.Data.Range.Polymorphic.PRange

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Rcc
export _root_.Std.Rcc (mem_iff)
end Omega.Std.Rcc
namespace Omega.Std.Rci
export _root_.Std.Rci (mem_iff)
end Omega.Std.Rci
namespace Omega.Std.Rco
export _root_.Std.Rco (mem_iff)
end Omega.Std.Rco
namespace Omega.Std.Ric
export _root_.Std.Ric (mem_iff)
end Omega.Std.Ric
namespace Omega.Std.Rio
export _root_.Std.Rio (mem_iff)
end Omega.Std.Rio
namespace Omega.Std.Roc
export _root_.Std.Roc (mem_iff)
end Omega.Std.Roc
namespace Omega.Std.Roi
export _root_.Std.Roi (mem_iff)
end Omega.Std.Roi
namespace Omega.Std.Roo
export _root_.Std.Roo (mem_iff)
end Omega.Std.Roo
namespace Omega.Std.Rxc
export _root_.Std.Rxc (HasSize LawfulHasSize size_eq_zero_iff_not_le)
end Omega.Std.Rxc
namespace Omega.Std.Rxc.HasSize
export _root_.Std.Rxc.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxc.HasSize
namespace Omega.Std.Rxc.LawfulHasSize
export _root_.Std.Rxc.LawfulHasSize (casesOn mk rec recOn size_eq_one_of_succ?_eq_none size_eq_succ_of_succ?_eq_some size_eq_zero_of_not_le)
end Omega.Std.Rxc.LawfulHasSize
namespace Omega.Std.Rxi
export _root_.Std.Rxi (HasSize LawfulHasSize)
end Omega.Std.Rxi
namespace Omega.Std.Rxi.HasSize
export _root_.Std.Rxi.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxi.HasSize
namespace Omega.Std.Rxi.LawfulHasSize
export _root_.Std.Rxi.LawfulHasSize (casesOn mk rec recOn size_eq_one_of_succ?_eq_none size_eq_succ_of_succ?_eq_some)
end Omega.Std.Rxi.LawfulHasSize
namespace Omega.Std.Rxo
export _root_.Std.Rxo (HasSize LawfulHasSize size_eq_zero_iff_not_le)
end Omega.Std.Rxo
namespace Omega.Std.Rxo.HasSize
export _root_.Std.Rxo.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxo.HasSize
namespace Omega.Std.Rxo.LawfulHasSize
export _root_.Std.Rxo.LawfulHasSize (casesOn mk rec recOn size_eq_one_of_succ?_eq_none size_eq_succ_of_succ?_eq_some size_eq_zero_of_not_le)
end Omega.Std.Rxo.LawfulHasSize
