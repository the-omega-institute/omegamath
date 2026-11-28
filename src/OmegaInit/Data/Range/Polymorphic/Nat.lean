module
public import Init.Data.Range.Polymorphic.Nat
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Range.Polymorphic.UpwardEnumerable

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega.Std.PRange
export _root_.Std.PRange (instInfinitelyUpwardEnumerableNat instLawfulUpwardEnumerableNat instUpwardEnumerableNat)
end Omega.Std.PRange
