module
public import Init.Data.Range.Polymorphic.UpwardEnumerable
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.PRange
export _root_.Std.PRange (InfinitelyUpwardEnumerable LawfulUpwardEnumerable LawfulUpwardEnumerableLE LawfulUpwardEnumerableLT LawfulUpwardEnumerableLeast? Least? UpwardEnumerable isSome_succ? isSome_succMany? least? succ succ? succMany succMany?)
end Omega.Std.PRange
namespace Omega.Std.PRange.InfinitelyUpwardEnumerable
export _root_.Std.PRange.InfinitelyUpwardEnumerable (casesOn isSome_succ? mk rec recOn)
end Omega.Std.PRange.InfinitelyUpwardEnumerable
namespace Omega.Std.PRange.LawfulUpwardEnumerable
export _root_.Std.PRange.LawfulUpwardEnumerable (casesOn mk ne_of_lt rec recOn succMany?_add_one succMany?_zero)
end Omega.Std.PRange.LawfulUpwardEnumerable
namespace Omega.Std.PRange.LawfulUpwardEnumerableLE
export _root_.Std.PRange.LawfulUpwardEnumerableLE (casesOn le_iff mk rec recOn)
end Omega.Std.PRange.LawfulUpwardEnumerableLE
namespace Omega.Std.PRange.LawfulUpwardEnumerableLT
export _root_.Std.PRange.LawfulUpwardEnumerableLT (casesOn lt_iff mk rec recOn)
end Omega.Std.PRange.LawfulUpwardEnumerableLT
namespace Omega.Std.PRange.LawfulUpwardEnumerableLeast?
export _root_.Std.PRange.LawfulUpwardEnumerableLeast? (casesOn least?_le mk rec recOn)
end Omega.Std.PRange.LawfulUpwardEnumerableLeast?
namespace Omega.Std.PRange.Least?
export _root_.Std.PRange.Least? (casesOn least? mk rec recOn)
end Omega.Std.PRange.Least?
namespace Omega.Std.PRange.UpwardEnumerable
export _root_.Std.PRange.UpwardEnumerable (LE LT casesOn isSome_succ? isSome_succMany? mk rec recOn succ succ? succMany succMany?)
end Omega.Std.PRange.UpwardEnumerable
