/-
Copyright (c) 2025 Amazon.com, Inc. or its affiliates. All Rights Reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Grind.Ordered.Module

port_proof Quot.lift.congr_simp
port_proof Lean.Grind.IntModule.OfNatModule.instAssociativeHAdd
port_proof Lean.Grind.IntModule.OfNatModule.instCommutativeHAdd
port_definition Lean.Grind.IntModule.OfNatModule.r
port_definition Lean.Grind.IntModule.OfNatModule.Q
namespace Omega.Lean.Grind.IntModule.OfNatModule
open AddCommMonoid
variable {α : Type u} [NatModule α]

public theorem r_rfl (a : Prod α α) : r α a a :=
  Exists.intro Zero.zero (congrArg (fun s => Add.add s Zero.zero) (add_comm a.fst a.snd))

public theorem r_sym {a b : Prod α α} : r α a b → r α b a := fun h =>
  Exists.elim h (fun k eq => Exists.intro k
    ((congrArg (fun s => Add.add s k) (add_comm b.fst a.snd)).trans
      (eq.symm.trans (congrArg (fun s => Add.add s k) (add_comm a.fst b.snd)))))

private theorem exchange (a b c d : α) :
    Eq (Add.add (Add.add a b) (Add.add c d)) (Add.add (Add.add a c) (Add.add b d)) :=
  (add_assoc a b (Add.add c d)).trans
    ((congrArg (Add.add a) (add_left_comm b c d)).trans (add_assoc a c (Add.add b d)).symm)

private theorem collectWitness (a b c d k l : α) :
    Eq (Add.add (Add.add (Add.add a b) k) (Add.add (Add.add c d) l))
       (Add.add (Add.add a d) (Add.add (Add.add b c) (Add.add k l))) :=
  let regroup := (congrArg (Add.add (Add.add a b)) (add_comm c d)).trans (exchange a b d c)
  (exchange (Add.add a b) k (Add.add c d) l).trans
    ((congrArg (fun s => Add.add s (Add.add k l)) regroup).trans
      (add_assoc (Add.add a d) (Add.add b c) (Add.add k l)))

public theorem r_trans {a b c : Prod α α} : r α a b → r α b c → r α a c := fun hab hbc =>
  Exists.elim hab (fun k h₁ => Exists.elim hbc (fun l h₂ =>
    let swap := congrArg (fun s => Add.add (Add.add a.fst c.snd) (Add.add s (Add.add k l))) (add_comm b.fst b.snd)
    let lhs := collectWitness a.fst b.snd b.fst c.snd k l
    let rhs := collectWitness a.snd b.fst b.snd c.fst k l
    Exists.intro (Add.add (Add.add b.fst b.snd) (Add.add k l))
      (swap.trans (lhs.symm.trans ((congr (congrArg Add.add h₁) h₂).trans rhs)))))
end Omega.Lean.Grind.IntModule.OfNatModule

port_definition Lean.Grind.IntModule.OfNatModule.Q.mk with_native_code
port_definition Lean.Grind.IntModule.OfNatModule.Q.liftOn₂ with_native_code
port_proof Lean.Grind.IntModule.OfNatModule.Q.ind
port_definition Lean.Grind.IntModule.OfNatModule.zero with_native_code
port_definition Lean.Grind.IntModule.OfNatModule.toQ with_native_code
port_definition Lean.Grind.IntModule.OfNatModule.instLEQOfOrderedAdd.match_1 with_native_code

namespace Omega.Lean.Grind.IntModule.OfNatModule
open _root_.Omega.Std AddCommMonoid
variable {α : Type u} [NatModule α]

/- These representative computations expose the operations on pairs.
The public quotient operations also require identifying related representatives. -/
public theorem toQ_zero : Eq (toQ (Zero.zero : α)) zero := Omega.rfl

public theorem toQ_add (a b : α) :
    Eq (toQ (Add.add a b)) (Q.mk (Prod.mk (Add.add a b) (Add.add (Zero.zero : α) Zero.zero))) :=
  congrArg (fun x => Q.mk (Prod.mk (Add.add a b) x)) (add_zero (Zero.zero : α)).symm

public theorem toQ_smul (n : Nat) (a : α) :
    Eq (toQ (SMul.smul n a)) (Q.mk (Prod.mk (SMul.smul n a) (SMul.smul n (Zero.zero : α)))) :=
  congrArg (fun x => Q.mk (Prod.mk (SMul.smul n a) x)) (NatModule.nsmul_zero n).symm

/- The public quotient comparisons retain the full representative coherence.
At universe zero it implies propositional extensionality by
OmegaChecks.InitBoundaries.EnvelopeOrder.propextFromModuleLift.
Conversely moduleLiftFromPropext derives that coherence at every universe, and
moduleOrderFromPropext reconstructs the entire pinned LE instance with its binary
quotient lift. The bare LE type also admits the constant-false comparison.
The public types of Lean.Grind.IntModule.OfNatModule.instIsPreorderQ and Lean.Grind.IntModule.OfNatModule.instOrderedAddQ also fix that comparison
at arbitrary quotient inputs. -/
/- Lean.Grind.IntModule.OfNatModule.instLTQOfOrderedAdd reduces on arbitrary x and y to x ≤ y ∧ ¬ y ≤ x.
Both operands retain the full canonical quotient lift. With propext,
moduleStrictOrderFromPropext reconstructs the pinned definition. -/
/- Lean.Grind.IntModule.OfNatModule.instIsLinearPreorderQ additionally assumes a linear preorder on the base.
LinearEnvelopeOrder.propextFromLinearLift uses a total relation on Nat whose
comparisons at (1,0) and (2,1) reduce to any two equivalent propositions.
Its converse linearLiftFromPropext constructs precisely the restricted coherence. -/
/- Lean.Grind.IntModule.OfNatModule.instNoNatZeroDivisorsQOfAddRightCancel fixes the whole Lean.Grind.IntModule.OfNatModule.ofNatModule instance in the quotient
class index. Nat realizes its additive cancellation and scalar hypotheses in the zero-axiom kernel.
The canonical module then requires cancellation at the representative (1,0). -/
/- Open declarations in Lean.Grind.IntModule.OfNatModule.

The pinned implementations of add, sub, neg, nsmul and zsmul use quotient
lifts. At the natural-number module, their coherence proofs identify the
classes of (1, 1) and (0, 0). The exported upstream environment hides all five
bodies and their unfolding equations. The representative-model refutation
therefore applies to that choice of lift. Realizing the original operations
with their specified computations remains open.
RefinedQuotient.Concrete normalizes (1,2) to (0,1). In this presentation
the two inputs coincide and the two prescribed outputs differ for each operation.
The lift computes propositionally on arbitrary representatives. The kernel's
judgmental lift computation is a separate requirement for a full countermodel.

ModuleEnvelopeExact constructs all five pinned operations if adding a common
summand to both coordinates preserves their quotient point. Addition and negation
with their representative computations and the public cancellation law imply
this same condition. The uniform diagonal equality remains open.

The public statements of add_assoc, add_comm, add_zero and sub_eq_add_neg
use these operations on arbitrary quotient elements. The statements of
one_zsmul, zero_zsmul and zsmul_natCast_eq_nsmul use the scalar actions on
arbitrary quotient elements. Each statement still needs its original operands.

Q.exact asks for a witness of the representative relation from equality of
quotient points. With additive right cancellation, toQ_inj asks for equality
of the original elements from equality of their images. A decision procedure
for the row of the relation at an embedded element suffices for that element
by OmegaChecks.InitBoundaries.ModuleEnvelopeExact.injectiveAt. The universal
statements have no such decision premise. -/
public theorem mk_le_mk [LE α] [IsPreorder α] [OrderedAdd α] {a₁ a₂ b₁ b₂ : α} :
    Iff (LE.le (Add.add a₁ b₂) (Add.add a₂ b₁)) (LE.le (Add.add a₁ b₂) (Add.add a₂ b₁)) :=
  Iff.refl _

public theorem toQ_le [LE α] [IsPreorder α] [OrderedAdd α] {a b : α} :
    Iff (LE.le (Add.add a Zero.zero) (Add.add Zero.zero b)) (LE.le a b) :=
  Iff.of_eq (congr (congrArg LE.le (add_zero a)) (zero_add b))

public theorem toQ_lt [LE α] [LT α] [LawfulOrderLT α] [IsPreorder α] [OrderedAdd α] {a b : α} :
    Iff (And (LE.le (Add.add a Zero.zero) (Add.add Zero.zero b))
      (Not (LE.le (Add.add b Zero.zero) (Add.add Zero.zero a)))) (LT.lt a b) :=
  (Iff.intro (fun h => And.intro (toQ_le.mp h.left) (fun rev => h.right (toQ_le.mpr rev)))
    (fun h => And.intro (toQ_le.mpr h.left) (fun rev => h.right (toQ_le.mp rev)))).trans
    (LawfulOrderLT.lt_iff a b).symm
end Omega.Lean.Grind.IntModule.OfNatModule

/- Lean.Grind.IntModule.OfNatModule.add_zsmul
Lean.Grind.IntModule.OfNatModule.instIsLinearOrderQ
Lean.Grind.IntModule.OfNatModule.instIsPartialOrderQ
Lean.Grind.IntModule.OfNatModule.neg_add_cancel
The specified envelope arithmetic requires equality of the classes of (1,1) and (0,0). The
representative interpretation separates them by RepresentativeQuotient.refuteEnvelopeCancellation. -/

/- Lean.Grind.IntModule.OfNatModule.instLEQOfOrderedAdd
The pinned comparison uses Lean.Grind.IntModule.OfNatModule.instLEQOfOrderedAdd. On the
two-element field the specified cancellation and order computations imply propext
(EnvelopeOrder.propextFromModuleOrder). -/

/- Lean.Grind.IntModule.OfNatModule.mk_le_mk
Lean.Grind.IntModule.OfNatModule.toQ_le
The comparison in the original type uses Lean.Grind.IntModule.OfNatModule.instLEQOfOrderedAdd.
Coherence for the representative lift yields propext by EnvelopeOrder.propextFromModuleLift. -/

/- Lean.Grind.IntModule.OfNatModule.toQ_add
Lean.Grind.IntModule.OfNatModule.toQ_smul
Lean.Grind.IntModule.OfNatModule.toQ_zero
The original type selects Lean.Grind.IntModule.OfNatModule.ofNatModule. Its pinned operations on
natural-number representatives require the classes of (1,1) and (0,0) to agree. -/

/- Lean.Grind.IntModule.OfNatModule.toQ_lt
The comparison in the original type uses Lean.Grind.IntModule.OfNatModule.instLTQOfOrderedAdd.
Coherence for the representative lift yields propext by EnvelopeOrder.propextFromModuleLift. -/
