module
public import Init.Data.Range.Basic
public import OmegaInit.Control.Basic
public import OmegaInit.SizeOf
public meta import OmegaInit.Tactics

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Membership.mem.lower Membership.mem.step Membership.mem.upper Std.Legacy.Range.mk.inj Std.Legacy.Range.mk.noConfusion Std.Legacy.Range.mk.sizeOf_spec Std.Legacy.Range.size.eq_1)
end Omega
namespace Omega.Membership
export _root_.Membership (get_elem_helper)
end Omega.Membership
namespace Omega.Std.Legacy
export _root_.Std.Legacy (Range instMembershipNatRange)
end Omega.Std.Legacy
namespace Omega.Std.Legacy.Range
export _root_.Std.Legacy.Range (casesOn ctorIdx forIn' forM instForIn'NatInferInstanceMembershipOfMonad instForMNatOfMonad mk noConfusion noConfusionType rec recOn size start step step_pos stop «term[:_:_]» «term[:_]» «term[_:_:_]» «term[_:_]»)
end Omega.Std.Legacy.Range
