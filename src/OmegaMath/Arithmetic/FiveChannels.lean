/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.PowerCongruence
public import OmegaMath.Arithmetic.Euclidean.ResidueCode
public import OmegaMath.Arithmetic.Euclidean.ResidueRing

/-!
Omega original.

The five moduli 2, 3, 5, 7 and 13 with product 2730. The integers modulo 2730 are the product
of the five residue rings, and the numbers 1365, 910, 546, 1170 and 1470 switch the single
channels on. The five channels have no redundancy, and no smaller set of them shows whether a
sum reaches 2730.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

namespace FiveChannels

open PowerThirteen

/-- The five moduli 2, 3, 5, 7 and 13. -/
def moduli : NatList := .cons two (.cons three (.cons five (.cons seven (.cons thirteen .nil))))

/-- The product of the five moduli is 2730. -/
theorem prod_moduli : Eq moduli.prod modulus :=
  let a := two.mul three
  let b := a.mul five
  have last : Eq (seven.mul (thirteen.mul Nat.one)) (seven.mul thirteen) :=
    congrArg seven.mul (Nat.mul_one thirteen)
  (congrArg (fun t : Nat => two.mul (three.mul (five.mul t))) last).trans
    ((Nat.mul_assoc two three (five.mul (seven.mul thirteen))).symm.trans
      ((Nat.mul_assoc a five (seven.mul thirteen)).symm.trans
        (Nat.mul_assoc b seven thirteen).symm))

private theorem pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)

private theorem forall_mem {P : Nat → Prop} (h2 : P two) (h3 : P three) (h5 : P five)
    (h7 : P seven) (h13 : P thirteen) (m : Nat) (hm : NatList.Mem m moduli) : P m :=
  have at_ {k : Nat} (h : P k) (e : Eq m k) : P m := Eq.subst (motive := P) e.symm h
  hm.elim (at_ h2) (fun hm => hm.elim (at_ h3) (fun hm => hm.elim (at_ h5)
    (fun hm => hm.elim (at_ h7) (fun hm => hm.elim (at_ h13) (fun h => False.elim h)))))

/-- The five moduli are greater than one. -/
theorem moduli_large (m : Nat) (hm : NatList.Mem m moduli) : Nat.lt Nat.one m :=
  have big (n : Nat) : Nat.lt Nat.one n.succ.succ := Nat.succ_le_succ (pos n)
  forall_mem (big _) (big _) (big _) (big _) (big _) m hm

/-- The five moduli are pairwise coprime. -/
theorem pairwiseCoprime_moduli : NatList.PairwiseCoprime moduli :=
  have pick {P : Nat → Prop} {k m : Nat} (h : P k) (e : Eq m k) : P m :=
    Eq.subst (motive := P) e.symm h
  And.intro
    (fun _ hm => hm.elim (pick (P := fun m => Eq (gcd two m) Nat.one) rfl)
      (fun hm => hm.elim (pick (P := fun m => Eq (gcd two m) Nat.one) rfl)
        (fun hm => hm.elim (pick (P := fun m => Eq (gcd two m) Nat.one) rfl)
          (fun hm => hm.elim (pick (P := fun m => Eq (gcd two m) Nat.one) rfl)
            (fun h => False.elim h)))))
    (And.intro
      (fun _ hm => hm.elim (pick (P := fun m => Eq (gcd three m) Nat.one) rfl)
        (fun hm => hm.elim (pick (P := fun m => Eq (gcd three m) Nat.one) rfl)
          (fun hm => hm.elim (pick (P := fun m => Eq (gcd three m) Nat.one) rfl)
            (fun h => False.elim h))))
      (And.intro
        (fun _ hm => hm.elim (pick (P := fun m => Eq (gcd five m) Nat.one) rfl)
          (fun hm => hm.elim (pick (P := fun m => Eq (gcd five m) Nat.one) rfl)
            (fun h => False.elim h)))
        (And.intro
          (fun _ hm => hm.elim (pick (P := fun m => Eq (gcd seven m) Nat.one) rfl)
            (fun h => False.elim h))
          (And.intro (fun _ h => False.elim h) True.intro))))

/-- The number 1365 = 15 * 91, one modulo 2 and zero modulo 3, 5, 7 and 13. -/
def switch2 : Nat := (three.mul five).mul (seven.mul thirteen)

/-- The number 910 = 10 * 91, one modulo 3 and zero modulo 2, 5, 7 and 13. -/
def switch3 : Nat := (two.mul five).mul (seven.mul thirteen)

/-- The number 546 = 6 * 91, one modulo 5 and zero modulo 2, 3, 7 and 13. -/
def switch5 : Nat := (two.mul three).mul (seven.mul thirteen)

/-- The number 1170 = 90 * 13, one modulo 7 and zero modulo 2, 3, 5 and 13. -/
def switch7 : Nat := (((two.mul three).mul five).mul three).mul thirteen

/-- The number 1470 = 30 * 49, one modulo 13 and zero modulo 2, 3, 5 and 7. -/
def switch13 : Nat := ((two.mul three).mul five).mul (seven.mul seven)

/-- The five switches 1365, 910, 546, 1170 and 1470 by position. -/
def switches (i : Nat) : Int :=
  Nat.rec (Int.ofNat switch2) (fun i _ => Nat.rec (Int.ofNat switch3)
    (fun i _ => Nat.rec (Int.ofNat switch5) (fun i _ => Nat.rec (Int.ofNat switch7)
      (fun _ _ => Int.ofNat switch13) i) i) i) i

/-- The remainder of a product, computed from the remainders of the factors. -/
private def productRemainder (a b m : Nat) : Nat :=
  (divMod ((divMod a m).remainder.mul (divMod b m).remainder) m).remainder

private theorem product_cong (a b n : Nat) :
    IntCong (Int.ofNat n.succ) (Int.ofNat (a.mul b)) (Int.ofNat (productRemainder a b n.succ)) :=
  intCong_trans
    (intCong_mul (intCong_remainder a n.succ (pos n)) (intCong_remainder b n.succ (pos n)))
    (intCong_remainder _ n.succ (pos n))

private theorem row (a b : Nat) (r : Nat → Int)
    (h2 : Eq (Int.ofNat (productRemainder a b two)) (r Nat.zero))
    (h3 : Eq (Int.ofNat (productRemainder a b three)) (r Nat.one))
    (h5 : Eq (Int.ofNat (productRemainder a b five)) (r two))
    (h7 : Eq (Int.ofNat (productRemainder a b seven)) (r three))
    (h13 : Eq (Int.ofNat (productRemainder a b thirteen)) (r three.succ)) :
    NatList.Solves moduli r (Int.ofNat (a.mul b)) :=
  let x := Int.ofNat (a.mul b)
  have channel (n : Nat) (i : Nat) (h : Eq (Int.ofNat (productRemainder a b n.succ)) (r i)) :
      IntCong (Int.ofNat n.succ) x (r i) :=
    intCong_trans (product_cong a b n) (intCong_of_eq _ h)
  let P := fun i m : Nat => IntCong (Int.ofNat m) x (r i)
  (NatList.forall_at_cons two _ P).mpr (And.intro (channel _ _ h2)
    ((NatList.forall_at_cons three _ (fun i => P i.succ)).mpr (And.intro (channel _ _ h3)
      ((NatList.forall_at_cons five _ (fun i => P i.succ.succ)).mpr (And.intro (channel _ _ h5)
        ((NatList.forall_at_cons seven _ (fun i => P i.succ.succ.succ)).mpr
          (And.intro (channel _ _ h7)
            ((NatList.forall_at_cons thirteen _ (fun i => P i.succ.succ.succ.succ)).mpr
              (And.intro (channel _ _ h13) (fun _ _ h => False.elim h))))))))))

set_option maxRecDepth 4000 in
/-- Each of 1365, 910, 546, 1170 and 1470 is one modulo its own modulus among 2, 3, 5, 7 and 13
and zero modulo the other four. -/
theorem switches_spec : NatList.Switches moduli switches :=
  let P := fun i _ : Nat => NatList.Solves moduli (NatList.unitResidue i) (switches i)
  (NatList.forall_at_cons two _ P).mpr (And.intro
    (row (three.mul five) (seven.mul thirteen) _ rfl rfl rfl rfl rfl)
    ((NatList.forall_at_cons three _ (fun i => P i.succ)).mpr (And.intro
      (row (two.mul five) (seven.mul thirteen) _ rfl rfl rfl rfl rfl)
      ((NatList.forall_at_cons five _ (fun i => P i.succ.succ)).mpr (And.intro
        (row (two.mul three) (seven.mul thirteen) _ rfl rfl rfl rfl rfl)
        ((NatList.forall_at_cons seven _ (fun i => P i.succ.succ.succ)).mpr (And.intro
          (row (((two.mul three).mul five).mul three) thirteen _ rfl rfl rfl rfl rfl)
          ((NatList.forall_at_cons thirteen _ (fun i => P i.succ.succ.succ.succ)).mpr (And.intro
            (row ((two.mul three).mul five) (seven.mul seven) _ rfl rfl rfl rfl rfl)
            (fun _ _ h => False.elim h))))))))))

/-- The combination `1365 a + 910 b + 546 c + 1170 d + 1470 e`. -/
def combine (a b c d e : Int) : Int :=
  ((((a.mul (Int.ofNat switch2)).add (b.mul (Int.ofNat switch3))).add
    (c.mul (Int.ofNat switch5))).add (d.mul (Int.ofNat switch7))).add (e.mul (Int.ofNat switch13))

private theorem weightedSum_eq (a : Nat → Int) :
    Eq (NatList.weightedSum a switches five)
      (combine (a Nat.zero) (a Nat.one) (a two) (a three) (a three.succ)) :=
  congrArg (fun z : Int => (((z.add ((a Nat.one).mul (Int.ofNat switch3))).add
      ((a two).mul (Int.ofNat switch5))).add ((a three).mul (Int.ofNat switch7))).add
        ((a three.succ).mul (Int.ofNat switch13)))
    (Int.zero_add ((a Nat.zero).mul (Int.ofNat switch2)))

/-- An integer has the residues `a`, `b`, `c`, `d`, `e` modulo 2, 3, 5, 7 and 13 exactly when it
is congruent to `1365 a + 910 b + 546 c + 1170 d + 1470 e` modulo 2730. -/
theorem residues_iff_combine (a : Nat → Int) (x : Int) :
    Iff (NatList.Solves moduli a x) (IntCong (Int.ofNat modulus) x
      (combine (a Nat.zero) (a Nat.one) (a two) (a three) (a three.succ))) :=
  Eq.subst (motive := fun p => Iff (NatList.Solves moduli a x) (IntCong (Int.ofNat p) x
      (combine (a Nat.zero) (a Nat.one) (a two) (a three) (a three.succ)))) prod_moduli
    (Eq.subst (motive := fun z => Iff (NatList.Solves moduli a x)
        (IntCong (Int.ofNat moduli.prod) x z)) (weightedSum_eq a)
      (NatList.solves_iff_weightedSum pairwiseCoprime_moduli switches_spec a x))

/-- **The five-channel ring isomorphism.** Reduction modulo 2, 3, 5, 7 and 13 is a ring
isomorphism from the integers modulo 2730 to the product of the five residue rings. -/
theorem ring_isomorphism :
    let R := residueRing modulus
    let S := NatList.channelRing moduli
    let f := NatList.channels
    And (∀ x y : Int, Iff (R.eqv x y) (S.eqv (f x) (f y)))
      (And (∀ a, Exists (fun x : Int => S.eqv (f x) a))
        (And (∀ k, S.eqv (f (R.constant k)) (S.constant k))
          (And (∀ x y, S.eqv (f (R.add x y)) (S.add (f x) (f y)))
            (And (∀ x y, S.eqv (f (R.mul x y)) (S.mul (f x) (f y)))
              (∀ x, S.eqv (f (R.neg x)) (S.neg (f x))))))) :=
  let S := NatList.channelRing moduli
  let f := NatList.channels
  Eq.subst (motive := fun p => And (∀ x y : Int, Iff ((residueRing p).eqv x y) (S.eqv (f x) (f y)))
      (And (∀ a, Exists (fun x : Int => S.eqv (f x) a))
        (And (∀ k, S.eqv (f ((residueRing p).constant k)) (S.constant k))
          (And (∀ x y, S.eqv (f ((residueRing p).add x y)) (S.add (f x) (f y)))
            (And (∀ x y, S.eqv (f ((residueRing p).mul x y)) (S.mul (f x) (f y)))
              (∀ x, S.eqv (f ((residueRing p).neg x)) (S.neg (f x)))))))) prod_moduli
    (NatList.crt_ring_isomorphism pairwiseCoprime_moduli)

/-- Modulo 2730 each of 1365, 910, 546, 1170 and 1470 equals its square, the product of two
different ones is zero, and their sum is one. -/
theorem switches_idempotent :
    let M := Int.ofNat modulus
    And (∀ i, Nat.lt i five → IntCong M ((switches i).mul (switches i)) (switches i))
      (And (∀ i j, Nat.lt i five → Nat.lt j five → Not (Eq i j) →
          IntCong M ((switches i).mul (switches j)) Int.zero)
        (IntCong M (Int.ofNat ((((switch2.add switch3).add switch5).add switch7).add switch13))
          Int.one)) :=
  have general := NatList.switches_idempotent_orthogonal pairwiseCoprime_moduli switches_spec
  have one_ (n : Nat) : Eq (Int.one.mul (Int.ofNat n)) (Int.ofNat n) := Int.one_mul (Int.ofNat n)
  have total : Eq (combine Int.one Int.one Int.one Int.one Int.one)
      (Int.ofNat ((((switch2.add switch3).add switch5).add switch7).add switch13)) :=
    Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add (one_ _) (one_ _))
      (one_ _)) (one_ _)) (one_ _)
  Eq.subst (motive := fun p => And
      (∀ i, Nat.lt i five → IntCong (Int.ofNat p) ((switches i).mul (switches i)) (switches i))
      (And (∀ i j, Nat.lt i five → Nat.lt j five → Not (Eq i j) →
          IntCong (Int.ofNat p) ((switches i).mul (switches j)) Int.zero)
        (IntCong (Int.ofNat p)
          (Int.ofNat ((((switch2.add switch3).add switch5).add switch7).add switch13))
          Int.one))) prod_moduli
    (And.intro general.left (And.intro general.right.left
      (Eq.subst (motive := fun z => IntCong (Int.ofNat moduli.prod) z Int.one)
        ((weightedSum_eq (fun _ => Int.one)).trans total) general.right.right)))

/-- The numbers 0 and 1365 have different remainders in the channel 2 only. -/
theorem zero_and_switch2 : Eq (NatList.distance moduli Nat.zero switch2) Nat.one :=
  have solved : NatList.Solves moduli (NatList.unitResidue Nat.zero) (Int.ofNat switch2) :=
    switches_spec Nat.zero two rfl
  Nat.le_antisymm
    (NatList.distance_le_one_of_at (i := Nat.zero) (fun j m hm ne =>
      (intCong_ofNat_iff_remainder_eq Nat.zero switch2 m).mp (intCong_symm
        (intCong_trans (solved j m hm) (intCong_of_eq _ (NatList.unitResidue_ne ne))))))
    (pos_of_ne_zero (fun h =>
      have same := (NatList.distance_eq_zero_iff moduli Nat.zero switch2).mp h two (Or.inl rfl)
      have near : Eq (divMod switch2 two).remainder (divMod Nat.one two).remainder :=
        (intCong_ofNat_iff_remainder_eq switch2 Nat.one two).mp (solved Nat.zero two rfl)
      Nat.succ_ne_zero Nat.zero (same.trans near).symm))

/-- **No proper set of channels shows an overflow.** If fewer than five channels are selected,
with product `P`, then `P` is below 2730, the numbers `0` and `P` agree on the selected channels,
and adding `2730 - P` stays below 2730 for `0` but reaches 2730 for `P`. -/
theorem proper_channels_miss_overflow (A : Nat → Bool)
    (proper : Nat.lt (NatList.length (NatList.select A moduli)) five) :
    let P := (NatList.select A moduli).prod
    And (Nat.lt P modulus) (And (NatList.SameResidues (NatList.select A moduli) Nat.zero P)
      (And (Nat.lt (Nat.zero.add (Nat.sub modulus P)) modulus)
        (Eq (P.add (Nat.sub modulus P)) modulus))) :=
  let t := NatList.select A moduli
  have small : Nat.lt t.prod moduli.prod := (NatList.prod_select_lt_iff moduli_large A).mpr proper
  Eq.subst (motive := fun M => And (Nat.lt t.prod M) (And (NatList.SameResidues t Nat.zero t.prod)
      (And (Nat.lt (Nat.zero.add (Nat.sub M t.prod)) M) (Eq (t.prod.add (Nat.sub M t.prod)) M))))
    prod_moduli
    (And.intro small (NatList.partial_channels_miss_overflow moduli A small))

end FiveChannels

end Omega.Arithmetic
