/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Reichert
-/
module
prelude
public import OmegaInit.Control.Lawful.Basic
public import OmegaInit.Control.Lawful.MonadLift.Basic
public import OmegaInit.Control.MonadAttach
public import OmegaInit.SizeOf
public import OmegaInit.Ext
import OmegaInit.Data.Subtype.Basic
import OmegaInit.PropLemmas

port_native_records Std.Iterators.PostconditionT
port_private_declaration Std.Iterators.PostconditionT.liftMap._proof_1
port_definition Std.Iterators.PostconditionT.attachLift with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.ctorIdx with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.liftWithProperty with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.pure with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.lift with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.liftMap with_native_code with_pinned_visibility
port_proof Std.Iterators.PostconditionT.attachLift.eq_1
port_proof Std.Iterators.PostconditionT.pure.eq_1
port_definition Std.Iterators.PostconditionT._sizeOf_1 with_pinned_visibility
port_structural_code Std.Iterators.PostconditionT._sizeOf_1 on_arg 4 using
  fun {_ _} [_] [_] x => Omega.Nat.add (Omega.Nat.succ Omega.Nat.zero) (Omega.sizeOf x.operation)
port_proof Std.Iterators.PostconditionT.bind._proof_1
port_proof Std.Iterators.PostconditionT.map._proof_1
port_private_declaration Std.Iterators.PostconditionT.pbind._proof_1
port_proof Std.Iterators.PostconditionT.property_lift
port_definition Std.Iterators.PostconditionT._sizeOf_inst with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.noConfusionType with_pinned_visibility
port_definition Std.Iterators.instMonadLiftPostconditionT with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.run with_native_code with_pinned_visibility
port_alternative_proof Std.Iterators.PostconditionT.operation_eq_map_mk_operation from OmegaChecks.InitPort.Alternatives.Postcondition
port_proof Std.Iterators.PostconditionT.operation_attachLift
port_proof Std.Iterators.PostconditionT.operation_bind_eq_operation_bind_mk
port_definition Std.Iterators.PostconditionT.bind with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.map with_native_code with_pinned_visibility
port_definition Std.Iterators.PostconditionT.pbind with_native_code with_pinned_visibility
port_proof Std.Iterators.PostconditionT.operation_lift
port_proof Std.Iterators.PostconditionT.mk.sizeOf_spec
port_definition Std.Iterators.PostconditionT.noConfusion with_pinned_visibility
port_proof Std.Iterators.PostconditionT.run_eq_map
port_proof Std.Iterators.PostconditionT.operation_bind._proof_1
port_proof Std.Iterators.PostconditionT.bind.eq_1
port_proof Std.Iterators.PostconditionT.property_map
port_definition Std.Iterators.instFunctorPostconditionT with_native_code with_pinned_visibility
port_proof Std.Iterators.PostconditionT.map.eq_1
port_definition Std.Iterators.PostconditionT.mk.noConfusion with_pinned_visibility
port_alternative_proof Std.Iterators.PostconditionT.run_attachLift from OmegaChecks.InitPort.Alternatives.Postcondition
port_proof Std.Iterators.PostconditionT.operation_bind
port_proof Std.Iterators.PostconditionT.operation_map
port_definition Std.Iterators.instMonadPostconditionT with_native_code with_pinned_visibility
port_proof Std.Iterators.PostconditionT.mk.inj
port_proof Std.Iterators.PostconditionT.pure_eq_pure
port_proof Std.Iterators.PostconditionT.property_pure
port_proof Std.Iterators.PostconditionT.operation_bind'._proof_1
port_proof Std.Iterators.PostconditionT.operation_pure
port_proof Std.Iterators.PostconditionT.operation_bind'
port_alternative_proof Std.Iterators.PostconditionT.ext from OmegaChecks.InitPort.Alternatives.Postcondition
port_alternative_proof Std.Iterators.PostconditionT.run_pure from OmegaChecks.InitPort.Alternatives.Postcondition
port_alternative_proof Std.Iterators.PostconditionT.ext_iff from OmegaChecks.InitPort.Alternatives.Postcondition

attribute [instance] Omega.Std.Iterators.instFunctorPostconditionT Omega.Std.Iterators.instMonadPostconditionT
attribute [instance] Omega.Std.Iterators.instMonadLiftPostconditionT
attribute [simp] Omega.Std.Iterators.PostconditionT.mk.sizeOf_spec
attribute [simp] Omega.Std.Iterators.PostconditionT.property_pure
attribute [simp] Omega.Std.Iterators.PostconditionT.operation_pure
attribute [simp] Omega.Std.Iterators.PostconditionT.operation_map
attribute [simp] Omega.Std.Iterators.PostconditionT.operation_bind
attribute [simp] Omega.Std.Iterators.PostconditionT.run_pure
attribute [simp] Omega.Std.Iterators.PostconditionT.property_lift
attribute [simp] Omega.Std.Iterators.PostconditionT.operation_lift
attribute [simp] Omega.Std.Iterators.PostconditionT.run_attachLift
attribute [simp] Omega.Std.Iterators.PostconditionT.operation_attachLift

/- The original run_bind and run_bind' push erasure of subtype proofs through
the outer monadic action. PostconditionIdentity.runBindOfCongruentOperation proves
the equation when this action respects pointwise equality, including for Option.
Their equations for arbitrary lawful monads remain open.
The predicate-valued equations in PostconditionT.bind_assoc, .pure_bind, .bind_pure,
.map_eq_pure_bind and .map_pure, and the records Std.Iterators.instLawfulMonadPostconditionT
and PostconditionT.instLawfulMonadLift, remain open at their original types.
PostconditionT.mk.injEq asks for equality of the constructor and field propositions.
Its forward implication is .mk.inj. -/

/- Open constructor proposition equalities at their pinned types.
Std.Iterators.PostconditionT.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
