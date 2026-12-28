module
public import Init.Data.Iterators.Consumers.Access
public import OmegaInit.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Consumers.Partial
public import OmegaInit.Data.Iterators.Consumers.Total
public import OmegaInit.Ext
public import OmegaInit.WFExtrinsicFix

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (InvImage.eq_1 Nat.lt_wfRel.eq_1 Std.Iter.atIdx?.match_1 Std.Iter.atIdxSlow?.induct_unfolding Std.Iter.atIdxSlow?.match_1 Std.Iter.atIdxSlow?.match_3)
end Omega
namespace Omega.Std.Iter
export _root_.Std.Iter (atIdx?)
end Omega.Std.Iter
namespace Omega.Std.Iter.Total
export _root_.Std.Iter.Total (atIdxSlow?)
end Omega.Std.Iter.Total
