/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ordered.Ring
public import OmegaInit.Core

port_proof Quot.lift.congr_simp
port_definition Lean.Grind.Ring.OfSemiring.r.match_1 with_native_code
port_definition Lean.Grind.Ring.OfSemiring.sub.match_1 with_native_code
port_definition Lean.Grind.Ring.OfSemiring.npow.match_1 with_native_code

/- The public semiring relation and carrier require Lean.Grind.Semiring.
Q.exact and toQ_inj have constructive proofs under the additional hypotheses
in OmegaChecks.InitBoundaries.RingEnvelopeExact. The exposed definitions of add, sub, mul and neg
reduce to Quot.lift on the unknown first quotient argument. Over Nat, coherence of
that primitive lift identifies the classes of (1,1) and (0,0). For add and sub the
second input is the class of (0,0), and for mul it is the class of (1,0).
At exponent one, Lean.Grind.Ring.OfSemiring.npow also exposes Quot.lift on its quotient input. At scalar one,
Lean.Grind.Ring.OfSemiring.nsmul and Lean.Grind.Ring.OfSemiring.zsmul expose the same lift and require the same identification.
RepresentativeQuotient.certifyPublicRingLift checks the exported reductions and
the counterexample in the representative model. The bare operation types have
constant implementations.
The public types of Lean.Grind.Ring.OfSemiring.instIsPreorderQ and Lean.Grind.Ring.OfSemiring.instOrderedAddQ fix the unrestricted quotient
comparison. Its representative coherence is equivalent to propext at universe zero
by propextFromRingLift and ringLiftFromPropext in OmegaChecks.InitBoundaries.EnvelopeOrder.
With propext, ringOrderFromPropext reconstructs the full pinned LE instance on the
quotient. The bare LE type also admits the constant-false comparison. -/
/- Lean.Grind.Ring.OfSemiring.instLTQOfOrderedAdd uses that same canonical comparison in both directions,
at the two arbitrary quotient inputs. With propext, ringStrictOrderFromPropext
reconstructs the pinned strict comparison and its public reduction. -/

/- The official types of Lean.Grind.Ring.OfSemiring.toQ_natCast, Lean.Grind.Ring.OfSemiring.toQ_pow, Lean.Grind.Ring.OfSemiring.instNoNatZeroDivisorsQOfAddRightCancel
and Lean.Grind.Ring.OfSemiring.instIsCharPQOfAddRightCancel use the semiring projection of ofSemiring. Its
specified arithmetic on Nat representatives forces the classes of (1, 1) and (0, 0)
to agree. Both class premises hold over the same Nat, with characteristic zero.
The natural-cast equality is in the second envelope. EnvelopeCancellation.nestedNatCast
constructs it for any semiring on the first envelope whose casts have the specified
values. RingInstanceFormation checks these occurrences of the pinned instance. -/

/- Lean.Grind.CommRing.OfCommSemiring.instNegQ and
Lean.Grind.CommRing.OfCommSemiring.instSubQ use the pinned quotient lifts on a variable
input even with a caller-supplied commutative ring. Over the two-element field, the
coordinatewise ring on Bool × Bool supplies that premise in the representative model.
Negation and subtraction from zero would identify (true, true) and (false, false).
OmegaChecks.InitBoundaries.EnvelopeProjection.certify checks both public reductions. -/

/- Lean.Grind.Ring.OfSemiring.instOrderedRingQOfLawfulOrderLTOfExistsAddOfLT selects ofSemiring in its semiring index.
Nat realizes the strict order, preorder, ordered ring and additive existence premises together.
The selected quotient ring requires the pinned cancellation law on the representative (1,0). -/

/- Each public theorem below specializes to an equality in Q Nat with an endpoint
that reduces to Quot.lift on an open input. Its primitive coherence identifies
the classes of (1,1) and (0,0). EnvelopeCancellation.equalityLiftClaim checks the
type of an application of the whole theorem and the representative counterexample.
The ring semiring specializations use its corresponding commutative instance for mul_comm.
Lean.Grind.Ring.OfSemiring.add_assoc
Lean.Grind.Ring.OfSemiring.add_comm
Lean.Grind.Ring.OfSemiring.add_zero
Lean.Grind.Ring.OfSemiring.intCast_neg
Lean.Grind.Ring.OfSemiring.left_distrib
Lean.Grind.Ring.OfSemiring.mul_assoc
Lean.Grind.Ring.OfSemiring.mul_one
Lean.Grind.Ring.OfSemiring.neg_zsmul
Lean.Grind.Ring.OfSemiring.one_mul
Lean.Grind.Ring.OfSemiring.pow_succ
Lean.Grind.Ring.OfSemiring.right_distrib
Lean.Grind.Ring.OfSemiring.sub_eq_add_neg
Lean.Grind.Ring.OfSemiring.zsmul.eq_1
Lean.Grind.CommRing.OfCommSemiring.mul_comm
-/

port_definition Lean.Grind.Ring.OfSemiring.r with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.Q with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.Q.mk with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.toQ with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.natCast with_pinned_visibility

/- Lean.Grind.CommRing.OfCommSemiring.ofCommSemiring
Lean.Grind.Ring.OfSemiring.neg_add_cancel
Lean.Grind.Ring.OfSemiring.ofSemiring
Lean.Grind.Ring.OfSemiring.add.eq_1
Lean.Grind.Ring.OfSemiring.mul.eq_1
Lean.Grind.Ring.OfSemiring.neg.eq_1
Lean.Grind.Ring.OfSemiring.sub.eq_1
The specified envelope arithmetic requires equality of the classes of (1,1) and (0,0). The
representative interpretation separates them by RepresentativeQuotient.refuteEnvelopeCancellation. -/

/- Lean.Grind.Ring.OfSemiring.add
Lean.Grind.Ring.OfSemiring.mul
Lean.Grind.Ring.OfSemiring.neg
Lean.Grind.Ring.OfSemiring.sub
The original computation uses Quot.lift on an open representative. Its coherence identifies the
classes of (1,1) and (0,0) in the natural-number envelope. See
RepresentativeQuotient.refuteEnvelopeCancellation. -/

/- Lean.Grind.Ring.OfSemiring.instLEQOfOrderedAdd
The pinned comparison uses Lean.Grind.Ring.OfSemiring.instLEQOfOrderedAdd. On the two-element
field the specified cancellation and order computations imply propext
(EnvelopeOrder.propextFromRingOrder). -/

port_definition Lean.Grind.CommRing.OfCommSemiring.instAddQ with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.OfCommSemiring.instAssociativeHAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.OfCommSemiring.instAssociativeHMul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.OfCommSemiring.instCommutativeHAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.CommRing.OfCommSemiring.instCommutativeHMul by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.OfCommSemiring.instHPowQNat with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.intCast with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition Lean.Grind.CommRing.OfCommSemiring.instIntCastQ from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter keeping_private_names
port_definition Lean.Grind.CommRing.OfCommSemiring.instMulQ with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.OfCommSemiring.instNatCastQ with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.OfCommSemiring.instOfNatQ with_native_code keeping_private_names with_pinned_visibility
port_definition Lean.Grind.CommRing.OfCommSemiring.toQUnexpander with_meta_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.Q.ind by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.r_rfl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.Q.liftOn₂._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.Q.liftOn₂._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Lean.Grind.Ring.OfSemiring.Q.liftOn₂ with_native_code keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.Q.liftOn₂.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.Q.mk.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.instAssociativeHAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.instAssociativeHMul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.instCommutativeHAdd by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.intCast.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.intCast_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.natCast.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Lean.Grind.Ring.OfSemiring.r.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Lean.Grind.Ring.OfSemiring.r_sym from OmegaChecks.InitPort.Alternatives.GrindSemiringAdapter by_constructive_rules keeping_private_names
namespace Omega.Lean.Grind.Ring.OfSemiring

variable {α : Type u} [Semiring α]

public theorem r_trans {a b c : Prod α α} : r α a b → r α b c → r α a c := fun hab hbc =>
  Exists.elim hab fun k h₁ => Exists.elim hbc fun l h₂ =>
    let exchange (x y z w : α) :
        Eq (Add.add (Add.add x y) (Add.add z w)) (Add.add (Add.add x z) (Add.add y w)) :=
      let swap := (Semiring.add_assoc y z w).symm.trans
        ((congrArg (fun s => Add.add s w) (Semiring.add_comm y z)).trans (Semiring.add_assoc z y w))
      (Semiring.add_assoc x y (Add.add z w)).trans
        ((congrArg (Add.add x) swap).trans (Semiring.add_assoc x z (Add.add y w)).symm)
    let regroup (x y z w : α) :
        Eq (Add.add (Add.add (Add.add x y) k) (Add.add (Add.add z w) l))
           (Add.add (Add.add x w) (Add.add (Add.add y z) (Add.add k l))) :=
      let middle := (congrArg (Add.add (Add.add x y)) (Semiring.add_comm z w)).trans (exchange x y w z)
      (exchange (Add.add x y) k (Add.add z w) l).trans
        ((congrArg (fun s => Add.add s (Add.add k l)) middle).trans
          (Semiring.add_assoc (Add.add x w) (Add.add y z) (Add.add k l)))
    let swap := congrArg (fun s => Add.add (Add.add a.fst c.snd) (Add.add s (Add.add k l)))
      (Semiring.add_comm b.fst b.snd)
    let left := regroup a.fst b.snd b.fst c.snd
    let right := regroup a.snd b.fst b.snd c.fst
    Exists.intro (Add.add (Add.add b.fst b.snd) (Add.add k l))
      (swap.trans (left.symm.trans ((congr (congrArg Add.add h₁) h₂).trans right)))

end Omega.Lean.Grind.Ring.OfSemiring
port_proof Lean.Grind.Ring.OfSemiring.toQ.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_defeq_tags

attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instAddQ
attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instMulQ
attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instOfNatQ
attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instNatCastQ
attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instIntCastQ
attribute [instance 10000] Omega.Lean.Grind.CommRing.OfCommSemiring.instHPowQNat

port_grind_unexpanders
