module
public import Init.Data.Range.Polymorphic.Fin
public import OmegaInit.Data.Fin.OverflowAware
public import OmegaInit.Data.Range.Polymorphic.Instances

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.LE.eq_1 Std.PRange.UpwardEnumerable.LT.eq_1)
end Omega
namespace Omega.Fin
export _root_.Fin (instHasSize instHasSize_1 instHasSize_2 instIsAlwaysFinite instIsAlwaysFinite_1 instIsAlwaysFinite_2 instLawfulHasSize instLawfulHasSize_1 instLawfulHasSize_2 instLawfulUpwardEnumerable instLawfulUpwardEnumerableLE instLawfulUpwardEnumerableLT instLawfulUpwardEnumerableLeast? instLawfulUpwardEnumerableLeast?OfNatNat instLeast?OfNatNat instLeast?OfNeZeroNat instUpwardEnumerable least?_eq least?_eq_of_zero pRangeSucc?_eq pRangeSuccMany?_eq rxcHasSize_eq rxiHasSize_eq)
end Omega.Fin
