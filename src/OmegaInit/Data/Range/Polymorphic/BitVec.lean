module
public import Init.Data.Range.Polymorphic.BitVec
public import OmegaInit.Data.Range.Polymorphic.Instances

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.LE.eq_1 Std.PRange.UpwardEnumerable.LT.eq_1)
end Omega
namespace Omega.BitVec
export _root_.BitVec (instLawfulUpwardEnumerable instLawfulUpwardEnumerableLE instLawfulUpwardEnumerableLT instRxcHasSize instRxcIsAlwaysFinite instRxcLawfulHasSize instRxiHasSize instRxiIsAlwaysFinite instRxiLawfulHasSize instRxoHasSize instRxoIsAlwaysFinite instRxoLawfulHasSize instUpwardEnumerable succ?_eq_none succ?_eq_some)
end Omega.BitVec
