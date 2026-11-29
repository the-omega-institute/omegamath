module
public import Init.Data.Range.Polymorphic.UpwardEnumerable
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Option.Basic
public import OmegaInit.Data.Order.Classes

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.PRange.Least?.mk.noConfusion Std.PRange.UpwardEnumerable.mk.noConfusion Std.PRange.UpwardEnumerable.succ.congr_simp Std.PRange.UpwardEnumerable.succMany.congr_simp Std.PRange.UpwardEnumerable.succMany.eq_1)
end Omega
namespace Omega.Std.PRange
export _root_.Std.PRange (InfinitelyUpwardEnumerable LawfulUpwardEnumerable LawfulUpwardEnumerableLE LawfulUpwardEnumerableLT LawfulUpwardEnumerableLeast? Least? LinearlyUpwardEnumerable UpwardEnumerable instAsymmLTOfLawfulUpwardEnumerable isSome_succ? isSome_succMany? least? succ succ? succMany succMany?)
end Omega.Std.PRange
namespace Omega.Std.PRange.InfinitelyUpwardEnumerable
export _root_.Std.PRange.InfinitelyUpwardEnumerable (casesOn isSome_succ? mk rec recOn)
end Omega.Std.PRange.InfinitelyUpwardEnumerable
namespace Omega.Std.PRange.LawfulUpwardEnumerable
export _root_.Std.PRange.LawfulUpwardEnumerable (casesOn mk ne_of_lt rec recOn succMany?_add_one succMany?_succ_eq_succ?_bind_succMany? succMany?_zero)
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
export _root_.Std.PRange.Least? (casesOn ctorIdx least? mk noConfusion noConfusionType rec recOn)
end Omega.Std.PRange.Least?
namespace Omega.Std.PRange.LinearlyUpwardEnumerable
export _root_.Std.PRange.LinearlyUpwardEnumerable (casesOn eq_of_succ?_eq mk rec recOn)
end Omega.Std.PRange.LinearlyUpwardEnumerable
namespace Omega.Std.PRange.UpwardEnumerable
export _root_.Std.PRange.UpwardEnumerable (LE LT casesOn ctorIdx ext ext_iff instLETransOfLawfulUpwardEnumerableLE instLTTransOfLawfulUpwardEnumerableLT instLawfulOrderLTOfLawfulUpwardEnumerableLT isSome_least? isSome_least?_iff isSome_succ? isSome_succMany? le_iff le_iff_exists le_iff_lt_or_eq le_of_lt le_of_succ?_eq le_refl le_trans least least?_eq_none_iff least?_eq_some least?_le least_le lt_iff lt_iff_exists lt_irrefl lt_of_le_of_lt lt_of_le_of_ne lt_of_lt_of_le lt_succ lt_succ? lt_succ_iff lt_trans mk ne_of_lt noConfusion noConfusionType not_ge_of_lt not_gt_of_le not_gt_of_lt rec recOn succ succ? succ?_eq_some succ?_inj succMany succMany? succMany?_add succMany?_add_one succMany?_add_one_eq_succ?_bind_succMany? succMany?_eq_some succMany?_eq_some_iff_succMany succMany?_one succMany?_succ succMany?_succ? succMany?_succ?_eq_succ?_bind_succMany? succMany?_zero succMany_add succMany_add_one_eq_succMany_succ succMany_eq_get succMany_one succMany_succ succMany_succ_eq_succ_succMany succMany_zero succ_eq_get succ_eq_succ_iff succ_inj succ_le_iff succ_le_succ succ_le_succ_iff succ_lt_succ succ_lt_succ_iff)
end Omega.Std.PRange.UpwardEnumerable
