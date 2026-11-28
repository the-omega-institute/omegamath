module
public import Init.Data.Range.Polymorphic.Basic
public import OmegaInit.Data.Range.Polymorphic.PRange

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Rxc
export _root_.Std.Rxc (HasSize)
end Omega.Std.Rxc
namespace Omega.Std.Rxc.HasSize
export _root_.Std.Rxc.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxc.HasSize
namespace Omega.Std.Rxi
export _root_.Std.Rxi (HasSize)
end Omega.Std.Rxi
namespace Omega.Std.Rxi.HasSize
export _root_.Std.Rxi.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxi.HasSize
namespace Omega.Std.Rxo
export _root_.Std.Rxo (HasSize)
end Omega.Std.Rxo
namespace Omega.Std.Rxo.HasSize
export _root_.Std.Rxo.HasSize (casesOn mk rec recOn size)
end Omega.Std.Rxo.HasSize
