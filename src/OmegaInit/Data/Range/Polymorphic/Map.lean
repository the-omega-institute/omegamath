module
public import Init.Data.Range.Polymorphic.Map
public import OmegaInit.Data.Function
public import OmegaInit.Data.Range.Polymorphic.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.UpwardEnumerable.LE.eq_1 Std.PRange.UpwardEnumerable.LT.eq_1 Std.PRange.UpwardEnumerable.Map.mk.inj Std.PRange.UpwardEnumerable.Map.mk.noConfusion Std.PRange.UpwardEnumerable.Map.mk.sizeOf_spec)
end Omega
namespace Omega.Std.PRange
export _root_.Std.PRange (instPreservesLTOfLawfulOrderLTOfPreservesLE)
end Omega.Std.PRange
namespace Omega.Std.PRange.LawfulUpwardEnumerable
export _root_.Std.PRange.LawfulUpwardEnumerable (ofMap)
end Omega.Std.PRange.LawfulUpwardEnumerable
namespace Omega.Std.PRange.LawfulUpwardEnumerableLE
export _root_.Std.PRange.LawfulUpwardEnumerableLE (ofMap)
end Omega.Std.PRange.LawfulUpwardEnumerableLE
namespace Omega.Std.PRange.LawfulUpwardEnumerableLT
export _root_.Std.PRange.LawfulUpwardEnumerableLT (ofMap)
end Omega.Std.PRange.LawfulUpwardEnumerableLT
namespace Omega.Std.PRange.LawfulUpwardEnumerableLeast?
export _root_.Std.PRange.LawfulUpwardEnumerableLeast? (ofMap)
end Omega.Std.PRange.LawfulUpwardEnumerableLeast?
namespace Omega.Std.PRange.UpwardEnumerable
export _root_.Std.PRange.UpwardEnumerable (Map)
end Omega.Std.PRange.UpwardEnumerable
namespace Omega.Std.PRange.UpwardEnumerable.Map
export _root_.Std.PRange.UpwardEnumerable.Map (PreservesLE PreservesLT PreservesLeast? PreservesRxcSize PreservesRxiSize PreservesRxoSize casesOn ctorIdx injective le_iff lt_iff mk noConfusion noConfusionType rec recOn succ?_eq_none_iff succ?_eq_some_iff succ?_toFun succMany?_toFun toFun)
end Omega.Std.PRange.UpwardEnumerable.Map
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesLE
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesLE (casesOn le_iff mk rec recOn)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesLE
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesLT
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesLT (casesOn lt_iff mk rec recOn)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesLT
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesLeast?
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesLeast? (casesOn map_least? mk rec recOn)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesLeast?
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxcSize
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesRxcSize (casesOn mk rec recOn size_eq)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxcSize
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxiSize
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesRxiSize (casesOn mk rec recOn size_eq)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxiSize
namespace Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxoSize
export _root_.Std.PRange.UpwardEnumerable.Map.PreservesRxoSize (casesOn mk rec recOn size_eq)
end Omega.Std.PRange.UpwardEnumerable.Map.PreservesRxoSize
namespace Omega.Std.Rxc.IsAlwaysFinite
export _root_.Std.Rxc.IsAlwaysFinite (ofMap)
end Omega.Std.Rxc.IsAlwaysFinite
namespace Omega.Std.Rxc.LawfulHasSize
export _root_.Std.Rxc.LawfulHasSize (ofMap)
end Omega.Std.Rxc.LawfulHasSize
namespace Omega.Std.Rxi.IsAlwaysFinite
export _root_.Std.Rxi.IsAlwaysFinite (ofMap)
end Omega.Std.Rxi.IsAlwaysFinite
namespace Omega.Std.Rxi.LawfulHasSize
export _root_.Std.Rxi.LawfulHasSize (ofMap)
end Omega.Std.Rxi.LawfulHasSize
namespace Omega.Std.Rxo.IsAlwaysFinite
export _root_.Std.Rxo.IsAlwaysFinite (ofMap)
end Omega.Std.Rxo.IsAlwaysFinite
namespace Omega.Std.Rxo.LawfulHasSize
export _root_.Std.Rxo.LawfulHasSize (ofMap)
end Omega.Std.Rxo.LawfulHasSize
