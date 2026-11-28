module
public import Init.Data.Range.Polymorphic.Int
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Range.Polymorphic.UpwardEnumerable

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.PRange
export _root_.Std.PRange (instInfinitelyUpwardEnumerableInt instLawfulUpwardEnumerableInt instUpwardEnumerableInt)
end Omega.Std.PRange
