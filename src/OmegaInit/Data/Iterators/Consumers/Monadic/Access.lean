module
public import Init.Data.Iterators.Consumers.Monadic.Access
public import OmegaInit.Data.Iterators.Basic

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.IteratorAccess.mk.noConfusion)
end Omega
namespace Omega.Std
export _root_.Std (IteratorAccess)
end Omega.Std
namespace Omega.Std.IterM
export _root_.Std.IterM (IsPlausibleNthOutputStep atIdx? nextAtIdx? not_isPlausibleNthOutputStep_yield)
end Omega.Std.IterM
namespace Omega.Std.IterM.IsPlausibleNthOutputStep
export _root_.Std.IterM.IsPlausibleNthOutputStep (below brecOn casesOn done rec recOn skip yield zero_yield)
end Omega.Std.IterM.IsPlausibleNthOutputStep
namespace Omega.Std.IterM.IsPlausibleNthOutputStep.below
export _root_.Std.IterM.IsPlausibleNthOutputStep.below (casesOn done rec skip yield zero_yield)
end Omega.Std.IterM.IsPlausibleNthOutputStep.below
namespace Omega.Std.IteratorAccess
export _root_.Std.IteratorAccess (casesOn ctorIdx mk nextAtIdx? noConfusion noConfusionType rec recOn)
end Omega.Std.IteratorAccess
