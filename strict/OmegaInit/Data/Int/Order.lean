/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.Int.Basic
public import OmegaInit.Data.Order.Classes
import OmegaInit.Data.Order.Factories
import OmegaInit.Data.Order.Lemmas
import OmegaInit.PropLemmas
import OmegaInit.Data.Int.Lemmas
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude

@[expose] public section

namespace Omega.Int

theorem nonneg_def {a : Int} : Iff (NonNeg a) (Exists (fun n : Nat => Eq a (ofNat n))) :=
  Iff.intro (NonNeg.rec (motive := fun a _ => Exists (fun n : Nat => Eq a (ofNat n)))
    (fun n => Exists.intro n rfl))
    (fun h => h.elim fun n e => Eq.subst (motive := NonNeg) e.symm (NonNeg.mk n))

theorem nonneg_or_nonneg_neg (a : Int) : Or (NonNeg a) (NonNeg a.neg) :=
  Int.rec (motive := fun a => Or (NonNeg a) (NonNeg a.neg))
    (fun n => Or.inl (NonNeg.mk n)) (fun n => Or.inr (NonNeg.mk n.succ)) a

theorem le_def {a b : Int} : Iff (a.le b) (NonNeg (b.sub a)) := Iff.intro (fun h => h) (fun h => h)

theorem le.intro_sub {a b : Int} (n : Nat) (h : Eq (b.sub a) (ofNat n)) : a.le b :=
  Eq.subst (motive := NonNeg) h.symm (NonNeg.mk n)

theorem le.intro {a b : Int} (n : Nat) (h : Eq (a.add (ofNat n)) b) : a.le b :=
  le.intro_sub n ((congrArg (fun x : Int => x.sub a) (h.symm.trans (Int.add_comm a (ofNat n)))).trans
    (Int.add_sub_cancel (ofNat n) a))

theorem le.dest_sub {a b : Int} (h : a.le b) : Exists (fun n : Nat => Eq (b.sub a) (ofNat n)) :=
  nonneg_def.mp h

theorem le.dest {a b : Int} (h : a.le b) : Exists (fun n : Nat => Eq (a.add (ofNat n)) b) :=
  (le.dest_sub h).elim fun n e => Exists.intro n ((congrArg a.add e.symm).trans
    ((Int.add_comm a (b.sub a)).trans (Int.sub_add_cancel b a)))

protected theorem le_refl (a : Int) : a.le a := le.intro Nat.zero (Int.add_zero a)

protected theorem le_rfl {a : Int} : a.le a := Int.le_refl a

protected theorem le_of_eq {a b : Int} (hab : Eq a b) : a.le b :=
  Eq.subst (motive := a.le) hab (Int.le_refl a)

protected theorem ge_of_eq {a b : Int} (hab : Eq a b) : b.le a := Int.le_of_eq hab.symm

protected theorem le_trans {a b c : Int} (h₁ : a.le b) (h₂ : b.le c) : a.le c :=
  (le.dest h₁).elim fun n hn => (le.dest h₂).elim fun m hm =>
    le.intro (n.add m) ((Int.add_assoc a (ofNat n) (ofNat m)).symm.trans
      ((congrArg (fun x : Int => x.add (ofNat m)) hn).trans hm))

protected theorem le_total (a b : Int) : Or (a.le b) (b.le a) :=
  (nonneg_or_nonneg_neg (b.sub a)).elim Or.inl
    (fun h => Or.inr (Eq.subst (motive := NonNeg) (Int.neg_sub b a) h))

protected theorem le_antisymm {a b : Int} (h₁ : a.le b) (h₂ : b.le a) : Eq a b :=
  (le.dest h₁).elim fun n hn => (le.dest h₂).elim fun m hm =>
    have cycle : Eq (a.add (ofNat (n.add m))) (a.add (ofNat Nat.zero)) :=
      (Int.add_assoc a (ofNat n) (ofNat m)).symm.trans
        ((congrArg (fun x : Int => x.add (ofNat m)) hn).trans (hm.trans (Int.add_zero a).symm))
    have hn0 := (Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp (Int.add_left_cancel cycle))).left
    (Int.add_zero a).symm.trans ((congrArg (fun n => a.add (ofNat n)) hn0.symm).trans hn)

protected theorem le_antisymm_iff {a b : Int} : Iff (Eq a b) (And (a.le b) (b.le a)) :=
  Iff.intro (fun h => And.intro (Int.le_of_eq h) (Int.ge_of_eq h))
    (fun both => Int.le_antisymm both.left both.right)

protected theorem add_le_add_left {a b : Int} (h : a.le b) (c : Int) : (c.add a).le (c.add b) :=
  (le.dest h).elim fun n e => le.intro n ((Int.add_assoc c a (ofNat n)).trans (congrArg c.add e))

protected theorem add_le_add_right {a b : Int} (h : a.le b) (c : Int) : (a.add c).le (b.add c) :=
  (le.dest h).elim fun n e => le.intro n ((Int.add_right_comm a c (ofNat n)).trans
    (congrArg (fun x : Int => x.add c) e))

protected theorem le_of_add_le_add_left {a b c : Int} (h : (a.add b).le (a.add c)) : b.le c :=
  (le.dest h).elim fun n e => le.intro n
    (Int.add_left_cancel ((Int.add_assoc a b (ofNat n)).symm.trans e))

protected theorem add_le_add {a b c d : Int} (h₁ : a.le b) (h₂ : c.le d) :
    (a.add c).le (b.add d) := Int.le_trans (Int.add_le_add_right h₁ c) (Int.add_le_add_left h₂ b)

protected theorem le_of_lt {a b : Int} (h : a.lt b) : a.le b :=
  Int.le_trans (le.intro Nat.zero.succ rfl) h

protected theorem lt_of_le_of_lt {a b c : Int} (h₁ : a.le b) (h₂ : b.lt c) : a.lt c :=
  Int.le_trans (Int.add_le_add_right h₁ (ofNat Nat.zero.succ)) h₂

protected theorem lt_of_lt_of_le {a b c : Int} (h₁ : a.lt b) (h₂ : b.le c) : a.lt c :=
  Int.le_trans h₁ h₂

protected theorem lt_trans {a b c : Int} (h₁ : a.lt b) (h₂ : b.lt c) : a.lt c :=
  Int.lt_of_lt_of_le h₁ (Int.le_of_lt h₂)

protected theorem lt_irrefl (a : Int) : Not (a.lt a) := fun h =>
  (le.dest h).elim fun n e =>
    have cycle : Eq (a.add (ofNat (Nat.zero.succ.add n))) (a.add (ofNat Nat.zero)) :=
      (Int.add_assoc a (ofNat Nat.zero.succ) (ofNat n)).symm.trans (e.trans (Int.add_zero a).symm)
    Nat.succ_ne_zero Nat.zero
      (Nat.eq_zero_of_add_eq_zero (Int.ofNat_inj.mp (Int.add_left_cancel cycle))).left

protected theorem ne_of_lt {a b : Int} (h : a.lt b) : Not (Eq a b) := fun e =>
  Int.lt_irrefl a (Eq.subst (motive := a.lt) e.symm h)

protected theorem ne_of_gt {a b : Int} (h : b.lt a) : Not (Eq a b) := fun e =>
  Int.ne_of_lt h e.symm

theorem lt_iff_add_one_le {a b : Int} : Iff (a.lt b) ((a.add (ofNat Nat.zero.succ)).le b) :=
  Iff.intro (fun h => h) (fun h => h)

protected theorem lt_succ (a : Int) : a.lt (a.add (ofNat Nat.zero.succ)) := Int.le_refl _

theorem natCast_nonneg (n : Nat) : (ofNat Nat.zero).le (ofNat n) :=
  le.intro n (Int.zero_add (ofNat n))

theorem eq_ofNat_of_zero_le {a : Int} (h : (ofNat Nat.zero).le a) :
    Exists (fun n : Nat => Eq a (ofNat n)) :=
  (le.dest_sub h).elim fun n e => Exists.intro n ((Int.sub_zero a).symm.trans e)

theorem natAbs_negOfNat (n : Nat) : Eq (natAbs (negOfNat n)) n :=
  Nat.rec (motive := fun n => Eq (natAbs (negOfNat n)) n) rfl (fun _ _ => rfl) n

theorem natAbs_neg (a : Int) : Eq a.neg.natAbs a.natAbs :=
  Int.rec (motive := fun a => Eq a.neg.natAbs a.natAbs) natAbs_negOfNat (fun _ => rfl) a

theorem natAbs_eq_zero {a : Int} : Iff (Eq a.natAbs Nat.zero) (Eq a (ofNat Nat.zero)) :=
  Iff.intro
    (Int.rec (motive := fun a => Eq a.natAbs Nat.zero → Eq a (ofNat Nat.zero))
      (fun _ h => congrArg ofNat h)
      (fun n h => False.elim (Nat.succ_ne_zero n h)) a)
    (congrArg natAbs)

theorem natAbs_mul (a b : Int) : Eq (a.mul b).natAbs (a.natAbs.mul b.natAbs) :=
  Int.rec (motive := fun a => Eq (a.mul b).natAbs (a.natAbs.mul b.natAbs))
    (fun m => Int.rec (motive := fun b => Eq ((ofNat m).mul b).natAbs (m.mul b.natAbs))
      (fun _ => rfl) (fun n => natAbs_negOfNat (m.mul n.succ)) b)
    (fun m => Int.rec (motive := fun b => Eq ((negSucc m).mul b).natAbs (m.succ.mul b.natAbs))
      (fun n => natAbs_negOfNat (m.succ.mul n)) (fun _ => rfl) b) a

theorem natAbs_mul_self {a : Int} : Eq (ofNat (a.natAbs.mul a.natAbs)) (a.mul a) :=
  Int.rec (motive := fun a => Eq (ofNat (a.natAbs.mul a.natAbs)) (a.mul a))
    (fun _ => rfl) (fun _ => rfl) a

theorem ofNat_succ_pos (n : Nat) : (ofNat Nat.zero).lt (ofNat n.succ) :=
  le.intro n (congrArg ofNat (Nat.add_comm Nat.zero.succ n))

theorem natAbs_natCast (n : Nat) : Eq (ofNat n).natAbs n := Omega.rfl

theorem natAbs_negSucc (n : Nat) : Eq (negSucc n).natAbs n.succ := Omega.rfl

theorem natAbs_zero : Eq (ofNat Nat.zero).natAbs Nat.zero := Omega.rfl

theorem natAbs_one : Eq (ofNat Nat.zero.succ).natAbs Nat.zero.succ := Omega.rfl

theorem toNat_zero : Eq (ofNat Nat.zero).toNat Nat.zero := Omega.rfl

theorem toNat_one : Eq (ofNat Nat.zero.succ).toNat Nat.zero.succ := Omega.rfl

theorem toNat_natCast (n : Nat) : Eq (ofNat n).toNat n := Omega.rfl

theorem toNat_negSucc (n : Nat) : Eq (negSucc n).toNat Nat.zero := Omega.rfl

theorem toNat_neg_natCast (n : Nat) : Eq (ofNat n).neg.toNat Nat.zero :=
  Nat.rec (motive := fun n => Eq (ofNat n).neg.toNat Nat.zero) rfl (fun _ _ => rfl) n

theorem toNat_add_toNat_neg_eq_natAbs (n : Int) : Eq (n.toNat.add n.neg.toNat) n.natAbs :=
  Int.rec (motive := fun n => Eq (n.toNat.add n.neg.toNat) n.natAbs)
    (fun n => congrArg (Nat.add n) (toNat_neg_natCast n))
    (fun n => Nat.zero_add n.succ) n

theorem toNat_sub_toNat_neg (n : Int) : Eq ((ofNat n.toNat).sub (ofNat n.neg.toNat)) n :=
  Int.rec (motive := fun n => Eq ((ofNat n.toNat).sub (ofNat n.neg.toNat)) n)
    (fun n => (congrArg (fun k => (ofNat n).sub (ofNat k)) (toNat_neg_natCast n)).trans
      (Int.sub_zero (ofNat n)))
    (fun n => Int.zero_sub (ofNat n.succ)) n

theorem sign_zero : Eq (ofNat Nat.zero).sign (ofNat Nat.zero) := Omega.rfl

theorem sign_one : Eq (ofNat Nat.zero.succ).sign (ofNat Nat.zero.succ) := Omega.rfl

theorem sign_neg_one : Eq (negSucc Nat.zero).sign (negSucc Nat.zero) := Omega.rfl

theorem sign_natCast_add_one (n : Nat) : Eq ((ofNat n).add (ofNat Nat.zero.succ)).sign
    (ofNat Nat.zero.succ) := Omega.rfl

theorem sign_negSucc (x : Nat) : Eq (negSucc x).sign (negSucc Nat.zero) := Omega.rfl

theorem sign_neg (z : Int) : Eq z.neg.sign z.sign.neg :=
  Int.rec (motive := fun z => Eq z.neg.sign z.sign.neg)
    (fun n => Nat.rec (motive := fun n => Eq (ofNat n).neg.sign (ofNat n).sign.neg)
      rfl (fun _ _ => rfl) n) (fun _ => rfl) z

theorem sign_sign {x : Int} : Eq x.sign.sign x.sign :=
  Int.rec (motive := fun x => Eq x.sign.sign x.sign)
    (fun n => Nat.rec (motive := fun n => Eq (ofNat n).sign.sign (ofNat n).sign)
      rfl (fun _ _ => rfl) n) (fun _ => rfl) x

theorem natAbs_eq (a : Int) : Or (Eq a (ofNat a.natAbs)) (Eq a (ofNat a.natAbs).neg) :=
  Int.rec (motive := fun a => Or (Eq a (ofNat a.natAbs)) (Eq a (ofNat a.natAbs).neg))
    (fun _ => Or.inl rfl) (fun _ => Or.inr rfl) a

end Omega.Int

port_proof Int.natAbs_ofNat' by_reflexivity
port_proof Int.natAbs.eq_1 by_reflexivity
port_proof Int.natAbs.eq_2 by_reflexivity
port_proof Int.toNat.eq_1 by_reflexivity

namespace Omega.Int

theorem ofNat_le {m n : Nat} : Iff ((ofNat m).le (ofNat n)) (Nat.le m n) :=
  Iff.intro (fun h => (le.dest h).elim (fun _ e => Nat.le.intro (ofNat_inj.mp e)))
    (fun h => (Nat.le.dest h).elim (fun k e => le.intro k (congrArg ofNat e)))

theorem ofNat_lt {n m : Nat} : Iff ((ofNat n).lt (ofNat m)) (Nat.lt n m) := ofNat_le

theorem ofNat_zero_le (n : Nat) : (ofNat Nat.zero).le (ofNat n) := natCast_nonneg n

theorem toNat_of_nonneg {a : Int} (h : (ofNat Nat.zero).le a) : Eq (ofNat a.toNat) a :=
  (eq_ofNat_of_zero_le h).elim (fun _ e => (congrArg (fun z : Int => ofNat z.toNat) e).trans e.symm)

theorem le_toNat {n : Nat} {z : Int} (h : (ofNat Nat.zero).le z) :
    Iff (Nat.le n z.toNat) ((ofNat n).le z) :=
  Iff.intro (fun b => Eq.subst (motive := (ofNat n).le) (toNat_of_nonneg h) (ofNat_le.mpr b))
    (fun b => ofNat_le.mp (Eq.subst (motive := (ofNat n).le) (toNat_of_nonneg h).symm b))

theorem toNat_lt {n : Nat} {z : Int} (h : (ofNat Nat.zero).le z) :
    Iff (Nat.lt z.toNat n) (z.lt (ofNat n)) :=
  Iff.intro (fun b => Eq.subst (motive := fun x => Int.lt x (ofNat n)) (toNat_of_nonneg h) (ofNat_lt.mpr b))
    (fun b => ofNat_lt.mp (Eq.subst (motive := fun x => Int.lt x (ofNat n)) (toNat_of_nonneg h).symm b))

theorem eq_natAbs_of_nonneg {a : Int} (h : (ofNat Nat.zero).le a) : Eq a (ofNat a.natAbs) :=
  (eq_ofNat_of_zero_le h).elim (fun n e => Eq.subst (motive := fun z => Eq z (ofNat z.natAbs)) e.symm
    (Omega.rfl : Eq (ofNat n) (ofNat (ofNat n).natAbs)))

theorem le_natAbs {a : Int} : a.le (ofNat a.natAbs) :=
  (Int.le_total (ofNat Nat.zero) a).elim (fun h => Int.le_of_eq (eq_natAbs_of_nonneg h))
    (fun h => Int.le_trans h (natCast_nonneg a.natAbs))

protected theorem add_le_of_le_sub_right {a b c : Int} (h : a.le (c.sub b)) : (a.add b).le c :=
  Eq.subst (motive := (a.add b).le) (Int.sub_add_cancel c b) (Int.add_le_add_right h b)

protected theorem le_sub_right_of_add_le {a b c : Int} (h : (a.add b).le c) : a.le (c.sub b) :=
  Eq.subst (motive := fun x => Int.le x (c.sub b)) (Int.add_sub_cancel a b) (Int.add_le_add_right h b.neg)

protected theorem add_le_of_le_sub_left {a b c : Int} (h : b.le (c.sub a)) : (a.add b).le c :=
  Eq.subst (motive := fun x => Int.le x c) (Int.add_comm b a) (Int.add_le_of_le_sub_right h)

protected theorem le_sub_left_of_add_le {a b c : Int} (h : (a.add b).le c) : b.le (c.sub a) :=
  Int.le_sub_right_of_add_le (Eq.subst (motive := fun x => Int.le x c) (Int.add_comm a b) h)

protected theorem sub_le_sub_right {a b : Int} (h : a.le b) (c : Int) : (a.sub c).le (b.sub c) :=
  Int.add_le_add_right h c.neg

protected theorem le_of_sub_le_sub_right {a b c : Int} (h : (a.sub c).le (b.sub c)) : a.le b :=
  Eq.subst (motive := fun x => Int.le x b) (Int.sub_add_cancel a c)
    (Eq.subst (motive := ((a.sub c).add c).le) (Int.sub_add_cancel b c) (Int.add_le_add_right h c))

protected theorem sub_le_sub_right_iff {a b c : Int} : Iff ((a.sub c).le (b.sub c)) (a.le b) :=
  Iff.intro Int.le_of_sub_le_sub_right (fun h => Int.sub_le_sub_right h c)

protected theorem add_lt_add_left {a b : Int} (h : a.lt b) (c : Int) : (c.add a).lt (c.add b) :=
  Eq.subst (motive := fun x => Int.le x (c.add b)) (Int.add_assoc c a (ofNat Nat.zero.succ)).symm
    (Int.add_le_add_left h c)

protected theorem add_lt_add_right {a b : Int} (h : a.lt b) (c : Int) : (a.add c).lt (b.add c) :=
  Eq.subst (motive := fun x => Int.lt x (b.add c)) (Int.add_comm c a)
    (Eq.subst (motive := (c.add a).lt) (Int.add_comm c b) (Int.add_lt_add_left h c))

protected theorem sub_lt_sub_right {a b : Int} (h : a.lt b) (c : Int) : (a.sub c).lt (b.sub c) :=
  Int.add_lt_add_right h c.neg

protected theorem lt_of_sub_lt_sub_right {a b c : Int} (h : (a.sub c).lt (b.sub c)) : a.lt b :=
  Eq.subst (motive := fun x => Int.lt x b) (Int.sub_add_cancel a c)
    (Eq.subst (motive := ((a.sub c).add c).lt) (Int.sub_add_cancel b c) (Int.add_lt_add_right h c))

protected theorem sub_lt_sub_right_iff {a b c : Int} : Iff ((a.sub c).lt (b.sub c)) (a.lt b) :=
  Iff.intro Int.lt_of_sub_lt_sub_right (fun h => Int.sub_lt_sub_right h c)

theorem natAbs_eq_natAbs_iff {a b : Int} : Iff (Eq a.natAbs b.natAbs) (Or (Eq a b) (Eq a b.neg)) :=
  Iff.intro (fun h =>
    have same := congrArg ofNat h
    (natAbs_eq a).elim
      (fun ha => (natAbs_eq b).elim (fun hb => Or.inl (ha.trans (same.trans hb.symm)))
        (fun hb => Or.inr (ha.trans (same.trans ((Int.neg_neg (ofNat b.natAbs)).symm.trans (congrArg Int.neg hb.symm))))))
      (fun ha => (natAbs_eq b).elim (fun hb => Or.inr (ha.trans (congrArg Int.neg (same.trans hb.symm))))
        (fun hb => Or.inl (ha.trans ((congrArg Int.neg same).trans hb.symm)))))
    (fun pair => pair.elim (congrArg natAbs) (fun e => (congrArg natAbs e).trans (natAbs_neg b)))

end Omega.Int

port_proof Int.eq_succ_of_zero_lt
port_proof Int.le_add_of_nonneg_right
port_proof Int.mul_pos
port_proof Int.sub_pos_of_lt
port_proof Int.lt_of_sub_pos
port_proof Int.mul_lt_mul_of_pos_left
port_proof Int.lt_add_succ
port_proof Int.lt.intro
port_proof Int.lt_iff_le_and_ne
port_proof Int.lt_iff_le_and_not_ge by_constructive_casts
port_proof Int.mul_le_mul_of_nonneg_left by_constructive_casts
port_proof Int.mul_nonpos_of_nonneg_of_nonpos
port_proof Int.sub_nonneg_of_le

port_proof Int.le_of_not_le
port_proof Int.lt_of_not_ge
port_proof Int.not_le_of_gt
port_proof Int.not_le
port_proof Int.lt_trichotomy

port_proof Int.neg_lt_neg
port_proof Int.neg_pos_of_neg

port_proof Int.negSucc_lt_zero

namespace Omega.Int

theorem negSucc_not_nonneg (n : Nat) : Iff ((ofNat Nat.zero).le (negSucc n)) False :=
  Iff.intro (Int.not_le.mpr (negSucc_lt_zero n)) False.elim

end Omega.Int

port_proof Int.natAbs_pos by_constructive_casts

port_proof Int.neg_lt_neg_iff
port_proof Int.neg_lt_zero_iff by_constructive_casts
port_proof Int.neg_neg_of_pos
port_proof Int.sub_lt_self

namespace Omega.Int
private theorem toNatPred (i : Int) : Eq ((i.sub 1).toNat) (Nat.sub i.toNat 1) :=
  Int.casesOn (motive := fun i => Eq ((i.sub 1).toNat) (Nat.sub i.toNat 1)) i
    (fun n => Nat.casesOn (motive := fun n => Eq (((ofNat n).sub 1).toNat) (Nat.sub n 1)) n
      Omega.rfl (fun k => congrArg Int.toNat (Int.ofNat_sub (Nat.succ_le_succ (Nat.zero_le k))).symm))
    (fun _ => Omega.rfl)
end Omega.Int
port_proof Int.pred_toNat using Omega.Int.toNatPred

namespace Omega.Int

public protected theorem not_lt {a b : Int} : Iff (Not (a.lt b)) (b.le a) :=
  ⟨fun h => (@Decidable.em _ (Int.decLe b a)).elim id
      (fun denied => False.elim (h (Int.not_le.mp denied))),
    fun h lt => Int.not_le.mpr lt h⟩

end Omega.Int
port_proof Int.natAbs_of_nonneg
port_proof Int.neg_le_neg by_constructive_casts
port_proof Int.neg_nonneg_of_nonpos by_constructive_casts
port_proof Int.ofNat_natAbs_of_nonpos

port_proof Int.min_def by_reflexivity
port_proof Int.max_def by_reflexivity

port_proof Int.natCast_pos
port_proof Int.neg_le_neg_iff by_constructive_casts
port_proof Int.zero_le_neg_iff by_constructive_casts
port_proof Int.zero_lt_neg_iff by_constructive_casts
port_proof Int.not_lt_of_ge by_constructive_casts
port_proof Int.le_of_not_gt by_constructive_casts
port_proof Int.sub_neg_of_lt by_constructive_casts
port_proof Int.sub_nonpos_of_le by_constructive_casts

port_proof Int.instIsLinearOrder by_constructive_casts
port_definition Int.instTransLe with_native_code by_constructive_casts with_pinned_visibility
port_private_declaration Int.toNat_add.match_1_1
port_proof Int.toNat_add by_constructive_casts
port_private_declaration Int.toNat_mul.match_1_1
port_proof Int.toNat_mul by_constructive_casts
port_private_declaration Int.mul_nonneg.match_1_1
port_proof Int.mul_nonneg by_constructive_casts
port_proof Int.add_nonneg by_constructive_casts

port_proof Int.le_of_sub_nonneg by_constructive_casts
port_proof Int.sub_left_le_of_le_add by_constructive_casts
port_proof Int.mul_le_mul_of_nonneg_right by_constructive_casts
port_proof Int.le_of_neg_le_neg by_constructive_casts
port_proof Int.mul_le_mul_of_nonpos_right by_constructive_casts
port_proof Int.min_comm by_constructive_casts
port_proof Int.min_le_right by_constructive_casts
port_proof Int.min_le_left by_constructive_casts
port_proof Int.max_comm by_constructive_casts
port_proof Int.le_max_left by_constructive_casts
port_proof Int.le_max_right by_constructive_casts
port_proof Int.mul_le_mul_of_nonpos_left by_constructive_casts
port_private_declaration Int.le_min.match_1_1
port_proof Int.le_min by_constructive_casts
port_private_declaration Int.max_le.match_1_1
port_proof Int.max_le by_constructive_casts
port_proof Int.add_one_le_of_lt by_constructive_casts

port_proof Int.le_of_add_le_add_right by_constructive_casts
port_proof Int.zero_lt_one by_constructive_casts
port_proof Int.mul_lt_mul_of_pos_right by_constructive_casts

namespace Omega.Int

private theorem neIffLtOrGt {a b : Int} : Iff (Not (Eq a b)) (Or (Int.lt a b) (Int.lt b a)) :=
  Iff.intro
    (fun h => (Int.lt_trichotomy a b).elim Or.inl
      (fun rest => rest.elim (fun eq => False.elim (h eq)) Or.inr))
    (fun split => split.elim Int.ne_of_lt Int.ne_of_gt)

end Omega.Int

port_proof Int.ne_iff_lt_or_gt using Omega.Int.neIffLtOrGt
port_proof Int.lt_or_gt_of_ne by_constructive_casts
port_proof Int.eq_neg_natAbs_of_nonpos by_constructive_casts

port_proof Int.le_add_of_nonneg_left by_constructive_casts
port_proof Int.le_add_of_sub_left_le by_constructive_casts

port_proof Int.le_of_lt_add_one by_constructive_rules
port_proof Int.lt_add_of_sub_left_lt by_constructive_rules

port_proof Int.min_eq_left by_constructive_rules
port_proof Int.min_eq_right by_constructive_rules
port_proof Int.max_eq_right by_constructive_rules
port_proof Int.max_eq_left by_constructive_rules

port_proof Int.ofNat_max_zero by_constructive_rules
port_proof Int.ofNat_toNat by_constructive_rules with_pinned_visibility

port_proof Int.neg_nonpos_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.add_le_add_iff_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_iff_lt_add_one by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.add_lt_add_of_le_of_lt by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration Int.eq_zero_of_dvd_of_natAbs_lt_natAbs.match_1_1 keeping_private_names
port_proof Int.eq_zero_of_dvd_of_natAbs_lt_natAbs by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_eq_one_of_pos.match_1_1 keeping_private_names
port_proof Int.sign_eq_one_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.eq_negSucc_of_lt_zero.match_1_1 keeping_private_names
port_proof Int.eq_negSucc_of_lt_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_eq_neg_one_of_neg.match_1_1 keeping_private_names
port_proof Int.sign_eq_neg_one_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.mul_sign_self.match_1_1 keeping_private_names
port_proof Int.mul_sign_self by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.instLawfulOrderLT by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.instLawfulOrderLeftLeaningMin by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.instLawfulOrderLeftLeaningMax by_constructive_rules keeping_private_names with_pinned_visibility

port_definition Int.instTransLtLe with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Int.toNat_eq_max.match_1_1 keeping_private_names
port_proof Int.toNat_eq_max by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.eq_nat_or_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_neg_of_neg_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_nonpos_of_nonpos_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_add_lt_add_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_neg_lt_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_sub_lt_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_sub_left_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_sub_right_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_right_lt_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_le_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.le_iff_eq_or_lt.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.le_iff_eq_or_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_iff_lt_or_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_neg_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonpos_of_neg_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_natCast_of_ne_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_natCast_of_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.lt_add_one_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.succ_ofNat_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.eq_iff_le_and_ge.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.eq_iff_le_and_ge by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.NonNeg.elim by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_le_add_iff_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_le_add_three by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_le_iff_le_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_add_iff_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_add_of_lt_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_neg_of_neg_of_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_neg_of_nonpos_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_one_le_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_pos_of_nonneg_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_pos_of_pos_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.eq_zero_of_sign_eq_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.eq_zero_of_sign_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.exists_eq_neg_ofNat.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.exists_eq_neg_ofNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instCommutativeMax by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instCommutativeMin by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instIdempotentOpMax by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.min_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.instIdempotentOpMin by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Int.instTransLeLt with_native_code keeping_private_names with_pinned_visibility
port_definition Int.instTransLt with_native_code keeping_private_names with_pinned_visibility
port_proof Int.le_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_one_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_of_sub_le_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_of_sub_one_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_sub_one_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_le_sub_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_sub_one_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_le_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_one_of_le by_constructive_rules keeping_private_names with_pinned_visibility
private theorem intLtAsymm {a b : Omega.Int} (h₁ : a.lt b) (h₂ : b.lt a) : Omega.False :=
  Omega.Int.lt_irrefl _ (Omega.Int.lt_trans h₁ h₂)

port_proof Int.lt_asymm using intLtAsymm
port_definition Int.lt_iff_le_not_le with_native_code keeping_private_names with_pinned_visibility
port_proof Int.lt_min by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_add_one_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_or_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_or_lt_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul.eq_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_le_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_lt_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_lt_mul' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_self_le_mul_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_self_lt_mul_self by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.natAbs_add_of_nonneg.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.natAbs_add_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.natAbs_lt_natAbs_of_nonneg_of_lt.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.natAbs_lt_natAbs_of_nonneg_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.natAbs_sign.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.natAbs_sign by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.negSucc_le_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.negSucc_not_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_of_mul_neg_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_of_mul_neg_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_of_mul_pos_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_of_mul_pos_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.neg_of_sign_eq_neg_one.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration Int.neg_of_sign_eq_neg_one.match_1_3 by_constructive_rules keeping_private_names
port_private_declaration Int.neg_of_sign_eq_neg_one.match_1_5 by_constructive_rules keeping_private_names
port_proof Int.neg_of_sign_eq_neg_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonneg_of_mul_nonneg_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonpos_of_mul_nonneg_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonpos_of_mul_nonpos_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonpos_of_mul_nonpos_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.not_ofNat_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_natAbs_of_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.ofNat_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.one_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.one_nonneg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.one_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.pos_of_mul_pos_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.pos_of_mul_pos_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.pos_of_sign_eq_one.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.pos_of_sign_eq_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign_eq_neg_one_iff_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign_eq_one_iff_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_mul_natAbs.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_mul_natAbs by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_neg_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_neg_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_nonneg_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_nonneg_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign_of_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_pos_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_pos_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_trichotomy.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_trichotomy by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_le_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_le_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_le_sub_left_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_sub by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_sub_of_le_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_sub_of_lt_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_one_lt_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_one_lt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.toNat_add_nat.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.toNat_add_nat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat_natCast_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat_neg_nat by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.toNat_sub''.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.toNat_sub'' by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.add_le_zero_iff_le_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_le_zero_iff_le_neg' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_add_lt_add_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_add_iff_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_of_lt_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_of_lt_sub_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_sub_right_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_right_le_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_iff_sub_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_nonneg_iff_neg_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_nonneg_iff_neg_le' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_neg_add_le_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_neg_add_le_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_neg_le_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_neg_le_sub_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_neg_add_of_add_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_neg_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_neg_of_le_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_of_sub_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.lt.dest.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.lt.dest by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_neg_add_lt_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_neg_add_lt_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_neg_lt_sub_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_neg_lt_sub_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_pos_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_pos_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_neg_add_of_add_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_neg_of_lt_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_of_sub_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_sub_left_of_add_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_sub_right_of_add_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_sub_right_iff_add_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_add_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_add_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_eq_left_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_eq_right_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.max_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.min_add_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.min_add_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_lt_mul_of_neg_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_neg_of_pos_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_nonneg_of_nonpos_of_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_pos_of_neg_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.natAbs_add_le.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.natAbs_add_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_add_of_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_mul_natAbs_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_mul_self' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_sign_of_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_sub_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.natAbs_sub_of_nonneg_of_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.negSucc_max_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_le_left_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_le_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_le_right_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_left_lt_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_lt_left_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_lt_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_add_lt_right_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_le_of_neg_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_le_sub_left_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_le_sub_right_of_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_le_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_lt_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_lt_of_neg_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_lt_sub_left_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_lt_sub_right_of_lt_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_max_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_min_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.pos_of_neg_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_neg_iff_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_of_neg_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.neg_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonneg_of_mul_nonneg_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonneg_of_mul_nonpos_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonneg_of_mul_nonpos_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonneg_of_neg_nonpos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.nonpos_of_mul_nonneg_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.pos_of_mul_neg_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.pos_of_mul_neg_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.self_le_toNat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign_eq_zero_iff_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_mul.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_mul by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sign_mul_self by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Int.sign_nonpos_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Int.sign_nonpos_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_le_of_sub_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_le_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_lt_of_sub_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.sub_right_le_iff_le_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat_sub_eq_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.zero_eq_toNat_sub_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.zero_max_negSucc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.zero_max_ofNat by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Int.add_le_of_le_neg_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.add_lt_of_lt_neg_add by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.le_add_of_neg_add_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.lt_add_of_neg_add_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mem_toNat? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.mul_lt_mul_of_neg_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Int.toNat?.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_proof Int.natAbs_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_defeq_tags

port_alternative_proof Int.natAbs_eq_iff_mul_eq_zero from OmegaChecks.InitPort.Alternatives.Integer by_constructive_rules

attribute [defeq] Omega.Int.sign_one
attribute [defeq] Omega.Int.natAbs.eq_2
attribute [defeq] Omega.Int.toNat_natCast
attribute [defeq] Omega.Int.toNat_natCast_add_one
attribute [defeq] Omega.Int.mul.eq_3
attribute [defeq] Omega.Int.toNat_one
attribute [defeq] Omega.Int.toNat.eq_1
attribute [defeq] Omega.Int.natAbs_one
attribute [defeq] Omega.Int.sign_natCast_add_one
attribute [defeq] Omega.Int.natAbs_zero
attribute [defeq] Omega.Int.sign_negSucc
attribute [defeq] Omega.Int.natAbs_ofNat'
attribute [defeq] Omega.Int.natAbs_cast
attribute [defeq] Omega.Int.max_def
attribute [defeq] Omega.Int.mul.eq_1
attribute [defeq] Omega.Int.min_def
attribute [defeq] Omega.Int.mul.eq_4
attribute [defeq] Omega.Int.toNat_zero
attribute [defeq] Omega.Int.sign_of_add_one
attribute [defeq] Omega.Int.toNat.eq_2
attribute [defeq] Omega.Int.sign_zero
attribute [defeq] Omega.Int.natAbs_natCast
attribute [defeq] Omega.Int.natAbs.eq_1
attribute [defeq] Omega.Int.natAbs_negSucc
attribute [defeq] Omega.Int.sign_neg_one
attribute [defeq] Omega.Int.mul.eq_2
attribute [backward_defeq] Omega.Int.toNat?.eq_1
attribute [backward_defeq] Omega.Int.toNat?.eq_2
attribute [backward_defeq] Omega.Int.sign.eq_2
attribute [backward_defeq] Omega.Int.sign.eq_1
attribute [backward_defeq] Omega.Int.sign.eq_3
attribute [instance] Omega.Int.instTransLe
attribute [instance] Omega.Int.instTransLtLe
attribute [instance] Omega.Int.instTransLeLt
attribute [instance] Omega.Int.instTransLt
attribute [instance] Omega.Int.instCommutativeMin
attribute [instance] Omega.Int.instCommutativeMax
attribute [instance] Omega.Int.instIdempotentOpMin
attribute [instance] Omega.Int.instIdempotentOpMax
attribute [instance] Omega.Int.instIsLinearOrder
attribute [instance] Omega.Int.instLawfulOrderLT
attribute [instance] Omega.Int.instLawfulOrderLeftLeaningMin
attribute [instance] Omega.Int.instLawfulOrderLeftLeaningMax
