module
public import Init.Data.Range.Polymorphic.Int
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Range.Polymorphic.Instances

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.LE.eq_1 Std.PRange.UpwardEnumerable.LT.eq_1)
end Omega
namespace Omega.Std.PRange
export _root_.Std.PRange (instHasSizeInt instHasSizeInt_1 instInfinitelyUpwardEnumerableInt instIsAlwaysFiniteInt instIsAlwaysFiniteInt_1 instLawfulHasSizeInt instLawfulHasSizeInt_1 instLawfulUpwardEnumerableInt instLawfulUpwardEnumerableLEInt instLawfulUpwardEnumerableLTInt instUpwardEnumerableInt)
end Omega.Std.PRange
