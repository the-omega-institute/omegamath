module
public import Init.Data.Iterators.PostconditionMonad
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic
public import OmegaInit.Control.MonadAttach
public import OmegaInit.Ext
public import OmegaInit.SizeOf

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Std.Iterators.PostconditionT.attachLift.eq_1 Std.Iterators.PostconditionT.bind.eq_1 Std.Iterators.PostconditionT.map.eq_1 Std.Iterators.PostconditionT.mk.inj Std.Iterators.PostconditionT.mk.noConfusion Std.Iterators.PostconditionT.mk.sizeOf_spec Std.Iterators.PostconditionT.pure.eq_1)
end Omega
namespace Omega.Std.Iterators
export _root_.Std.Iterators (PostconditionT instFunctorPostconditionT instMonadLiftPostconditionT instMonadPostconditionT)
end Omega.Std.Iterators
namespace Omega.Std.Iterators.PostconditionT
export _root_.Std.Iterators.PostconditionT (Property attachLift bind casesOn ctorIdx ext ext_iff lift liftMap liftWithProperty map mk noConfusion noConfusionType operation operation_attachLift operation_bind operation_bind' operation_bind_eq_operation_bind_mk operation_eq_map_mk_operation operation_lift operation_map operation_pure pbind property_lift property_map property_pure pure pure_eq_pure rec recOn run run_attachLift run_eq_map run_pure)
end Omega.Std.Iterators.PostconditionT
