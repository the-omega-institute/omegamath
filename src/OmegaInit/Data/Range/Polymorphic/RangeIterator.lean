module
public import Init.Data.Range.Polymorphic.RangeIterator
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Monadic.Loop
public import OmegaInit.Data.Range.Polymorphic.PRange

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.Rxc
export _root_.Std.Rxc (Iterator)
end Omega.Std.Rxc
namespace Omega.Std.Rxc.Iterator
export _root_.Std.Rxc.Iterator (casesOn mk next rec recOn upperBound)
end Omega.Std.Rxc.Iterator
namespace Omega.Std.Rxi
export _root_.Std.Rxi (Iterator)
end Omega.Std.Rxi
namespace Omega.Std.Rxi.Iterator
export _root_.Std.Rxi.Iterator (casesOn mk next rec recOn)
end Omega.Std.Rxi.Iterator
namespace Omega.Std.Rxo
export _root_.Std.Rxo (Iterator)
end Omega.Std.Rxo
namespace Omega.Std.Rxo.Iterator
export _root_.Std.Rxo.Iterator (casesOn mk next rec recOn upperBound)
end Omega.Std.Rxo.Iterator
