/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Cast
public import OmegaInit.SizeOf

noncomputable section

@[expose] public section

namespace Omega

set_option genCtorIdx false in
/-- A nonnegative integer or the negative of a natural successor. -/
inductive Int where
  | ofNat : Nat → Int
  | negSucc : Nat → Int

namespace Int

/-- Negation of a natural number, retaining zero as a nonnegative integer. -/
def negOfNat : Nat → Int := fun n =>
  Nat.casesOn n (ofNat Nat.zero) negSucc

end Int
end Omega

port_definition Int._sizeOf_1 with_pinned_visibility
port_structural_code Int._sizeOf_1 on_arg 1 using
  fun a => Omega.Int.casesOn (motive := fun _ => Nat) a
    (fun n => Nat.add (Nat.succ Nat.zero) n)
    (fun n => Nat.add (Nat.succ Nat.zero) n)
port_definition Int._sizeOf_inst with_native_code with_pinned_visibility
attribute [instance] Omega.Int._sizeOf_inst

port_definition Int.negOfNat.match_1 with_native_code
port_definition Int.subNatNat with_native_code

namespace Omega.Int

protected def neg : Int → Int := fun a =>
  Int.casesOn a negOfNat (fun n => ofNat (Nat.succ n))

protected def add : Int → Int → Int := fun a b =>
  Int.casesOn a
    (fun m => Int.casesOn b (fun n => ofNat (Nat.add m n)) (fun n => subNatNat m (Nat.succ n)))
    (fun m => Int.casesOn b (fun n => subNatNat n (Nat.succ m)) (fun n => negSucc (Nat.succ (Nat.add m n))))

protected def sub : Int → Int → Int := fun a b => a.add b.neg

protected def mul : Int → Int → Int := fun a b =>
  Int.casesOn a
    (fun m => Int.casesOn b (fun n => ofNat (Nat.mul m n)) (fun n => negOfNat (Nat.mul m (Nat.succ n))))
    (fun m => Int.casesOn b (fun n => negOfNat (Nat.mul (Nat.succ m) n))
      (fun n => ofNat (Nat.mul (Nat.succ m) (Nat.succ n))))

def natAbs : Int → Nat := fun a => Int.casesOn a (fun n => n) Nat.succ

/-- The sign of an integer, with the zero case distinguished. -/
def sign : Int → Int := fun a =>
  Int.casesOn a (fun n => Nat.casesOn n (ofNat Nat.zero) (fun _ => ofNat Nat.zero.succ))
    (fun _ => negSucc Nat.zero)

/-- Discard a negative input and retain the magnitude of a nonnegative input. -/
def toNat : Int → Nat := fun a => Int.casesOn a (fun n => n) (fun _ => Nat.zero)

inductive NonNeg : Int → Prop where
  | mk (n : Nat) : NonNeg (ofNat n)

protected def le (a b : Int) : Prop := NonNeg (b.sub a)

protected def lt (a b : Int) : Prop := (a.add (ofNat (Nat.succ Nat.zero))).le b

end Omega.Int

port_definition instOfNat with_native_code
port_definition instNatCastInt with_native_code
port_definition Int.instNegInt
port_definition Int.instAdd
port_definition Int.instSub
port_definition Int.instMul
port_definition Int.instLEInt
port_definition Int.instLTInt
port_definition Int.instDvd
port_definition Int.neg.match_1 with_native_code
port_proof Int.decNonneg._proof_1
port_definition Int.decNonneg
port_definition Int.decLe
port_definition Int.decLt

attribute [instance] Omega.instNatCastInt Omega.instOfNat
port_definition Int.instInhabited with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Int.instInhabited
attribute [instance, default_instance 500] Omega.Int.instNegInt
attribute [instance] Omega.Int.instAdd Omega.Int.instMul Omega.Int.instSub

port_definition Int.decEq.match_1
port_proof Int.decEq._proof_5
port_definition Int.add.match_1
port_proof Int.decEq._proof_3
port_proof Int.decEq._proof_2
port_proof Int.decEq._proof_4
port_proof Int.decEq._proof_1
port_proof Int.decEq._proof_6
port_definition Int.decEq with_native_code
port_definition Int.instDecidableEq with_native_code
attribute [instance] Omega.Int.instLEInt Omega.Int.instLTInt Omega.Int.instDecidableEq Omega.Int.decLe Omega.Int.decLt Omega.Int.instDvd
port_proof Int.ofNat_eq_natCast by_reflexivity with_pinned_visibility
attribute [defeq, simp] Omega.Int.ofNat_eq_natCast
port_proof Int.ofNat_zero
port_constructor_eliminators Int
port_proof Int.ofNat.inj

port_definition Int.pow.match_1
port_definition Int.pow with_native_code
port_definition Int.instNatPow with_native_code
attribute [instance] Omega.Int.instNatPow

private theorem omegaIntLawfulBEq : Omega.LawfulBEq Omega.Int :=
  @Omega.LawfulBEq.mk Omega.Int _ (@Omega.ReflBEq.mk Omega.Int _
    (fun {a} => Omega.decide_eq_true (Omega.rfl : Eq a a))) (fun h => Omega.of_decide_eq_true h)

port_proof Int.instLawfulBEq using omegaIntLawfulBEq
attribute [instance] Omega.Int.instLawfulBEq

port_definition Int.beq'
port_structural_code Int.beq' on_arg 1 using
  fun a b => Omega.Int.casesOn (motive := fun _ => Bool) a
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun y => Nat.beq x y) (fun _ => Bool.false))
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun _ => Bool.false) (fun y => Nat.beq x y))
port_definition Int.ble'
port_definition Int.blt'
port_structural_code Int.blt' on_arg 1 using
  fun a b => Omega.Int.casesOn (motive := fun _ => Bool) a
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun y => Omega.Nat.blt x y) (fun _ => Bool.false))
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun _ => Bool.true) (fun y => Omega.Nat.blt y x))
port_structural_code Int.ble' on_arg 1 using
  fun a b => Omega.Int.casesOn (motive := fun _ => Bool) a
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun y => Nat.ble x y) (fun _ => Bool.false))
    (fun x => Omega.Int.casesOn (motive := fun _ => Bool) b (fun _ => Bool.true) (fun y => Nat.ble y x))

port_definition Int.instMin with_native_code
port_definition Int.instMax with_native_code
attribute [instance] Omega.Int.instMin Omega.Int.instMax

port_native_records IntCast
port_definition IntCast.noConfusionType
port_definition IntCast.noConfusion
port_definition IntCast.mk.noConfusion
port_definition IntCast.ctorIdx with_native_code
port_definition instIntCastInt with_native_code
port_definition Int.cast with_native_code
port_proof Int.cast_eq
port_definition instCoeTailIntOfIntCast with_native_code
port_definition instCoeHTCTIntOfIntCast with_native_code
attribute [instance] Omega.instIntCastInt Omega.instCoeTailIntOfIntCast Omega.instCoeHTCTIntOfIntCast
attribute [coe, match_pattern] Omega.Int.cast

port_definition Int.toNat.match_1 with_native_code with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
Int.negSucc.injEq, Int.ofNat.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition Int.toNat? with_native_code keeping_private_names with_pinned_visibility

port_proof Int.default_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.negSucc.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.negSucc.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_eq_coe by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_eq_natCast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_two by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Int.sign.match_1 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Int.zero_ne_one.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.zero_ne_one by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Int.«term-[_+1]» with_native_code keeping_private_names with_pinned_visibility

attribute [defeq] Omega.Int.ofNat_eq_coe
attribute [defeq] Omega.Int.ofNat_eq_natCast
attribute [defeq] Omega.Int.cast_eq
attribute [defeq] Omega.Int.ofNat_two
attribute [defeq] Omega.Int.ofNat_zero
attribute [defeq] Omega.Int.ofNat_one
attribute [defeq] Omega.Int.default_eq_zero
port_direct_simp_rules
port_grind_pattern Int.ofNat.sizeOf_spec
port_grind_pattern Int.negSucc.sizeOf_spec
