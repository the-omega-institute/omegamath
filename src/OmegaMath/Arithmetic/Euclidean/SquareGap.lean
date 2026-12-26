/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.FiniteRatio.Order
import OmegaMath.Algebra.QuadraticExt.Polynomial

/-!
Omega original.

A natural number strictly between two consecutive squares is not the square of a rational number.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega.Polynomial

private theorem mul_lt_mul_right {a b q : Nat} (h : Nat.lt a b) (hq : Nat.lt Nat.zero q) :
    Nat.lt (a.mul q) (b.mul q) :=
  have grow : Nat.lt (a.mul q) (a.succ.mul q) :=
    Eq.subst (motive := Nat.lt (a.mul q)) (Nat.succ_mul a q).symm
      (Eq.subst (motive := fun k => Nat.lt k ((a.mul q).add q)) (Nat.add_zero (a.mul q))
        (add_lt_add_left hq (a.mul q)))
  lt_of_lt_of_le grow (mul_le_mul_right h q)

private theorem square_le {a b : Nat} (h : Nat.le a b) : Nat.le (a.mul a) (b.mul b) :=
  Nat.le_trans (mul_le_mul_right h a) (mul_le_mul_left h b)

private theorem square_product (k q : Nat) :
    Eq ((k.mul q).mul (k.mul q)) ((k.mul k).mul (q.mul q)) :=
  Int.ofNat_inj.mp (prove intRing intRingLaws
    (.cons (Int.ofNat k) (.cons (Int.ofNat q) (Variables.nil intRing)))
    ((e0.mul e1).mul (e0.mul e1)) ((e0.mul e0).mul (e1.mul e1)) rfl)

/-- If `k² < n < (k+1)²`, then `n` times a nonzero square is never a square. -/
theorem no_square_eq_mul_square {n k : Nat} (low : Nat.lt (k.mul k) n)
    (high : Nat.lt n (k.succ.mul k.succ)) (p q : Nat) (hq : Not (Eq q Nat.zero))
    (h : Eq (p.mul p) (n.mul (q.mul q))) : False :=
  strongInduction (P := fun q => ∀ p : Nat, Not (Eq q Nat.zero) →
      Eq (p.mul p) (n.mul (q.mul q)) → False)
    (fun q smaller p hq h =>
      have pos := mul_pos (pos_of_ne_zero hq) (pos_of_ne_zero hq)
      have below : Nat.lt (k.mul q) p := (le_or_lt p (k.mul q)).elim
        (fun le => False.elim (lt_irrefl _ (lt_of_le_of_lt (square_le le)
          (Eq.subst (motive := Nat.lt ((k.mul q).mul (k.mul q))) h.symm
            (Eq.subst (motive := fun t => Nat.lt t (n.mul (q.mul q))) (square_product k q).symm
              (mul_lt_mul_right low pos)))))) (fun lt => lt)
      have above : Nat.lt p (k.succ.mul q) := (le_or_lt (k.succ.mul q) p).elim
        (fun le => False.elim (lt_irrefl _ (lt_of_lt_of_le (mul_lt_mul_right high pos)
          (Eq.subst (motive := fun t => Nat.le t (n.mul (q.mul q))) (square_product k.succ q)
            (Eq.subst (motive := Nat.le ((k.succ.mul q).mul (k.succ.mul q))) h
              (square_le le)))))) (fun lt => lt)
      (Nat.exists_eq_add_of_le (le_of_lt below)).elim (fun t ht =>
        have tpos : Not (Eq t Nat.zero) := fun e =>
          ne_of_lt below (ht.trans ((congrArg (Nat.add (k.mul q)) e).trans (Nat.add_zero _))).symm
        have tlt : Nat.lt t q := (le_or_lt q t).elim
          (fun le => False.elim (lt_irrefl p (lt_of_lt_of_le above
            (Eq.subst (motive := fun x => Nat.le x p) (Nat.succ_mul k q).symm
              (Eq.subst (motive := Nat.le ((k.mul q).add q)) ht.symm
                (add_le_add (Nat.le_refl (k.mul q)) le)))))) (fun lt => lt)
        let N := Int.ofNat n
        let K := Int.ofNat k
        let Q := Int.ofNat q
        let T := Int.ofNat t
        let s := (K.mul Q).add T
        let v := (N.mul Q).sub (K.mul s)
        have hs : Eq (s.mul s) (N.mul (Q.mul Q)) :=
          congrArg Int.ofNat ((congrArg (fun x : Nat => x.mul x) ht).symm.trans h)
        have descent : Eq (v.mul v) (N.mul (T.mul T)) :=
          (prove intRing intRingLaws (.cons N (.cons K (.cons Q (.cons T (Variables.nil intRing)))))
            (((e0.mul e2).sub (e1.mul ((e1.mul e2).add e3))).mul
              ((e0.mul e2).sub (e1.mul ((e1.mul e2).add e3))))
            ((e0.mul (e3.mul e3)).add ((e0.sub (e1.mul e1)).mul
              ((e0.mul (e2.mul e2)).sub (((e1.mul e2).add e3).mul ((e1.mul e2).add e3)))))
              rfl).trans
          ((congrArg (fun x : Int => (N.mul (T.mul T)).add ((N.sub (K.mul K)).mul x))
            (Int.sub_eq_zero.mpr hs.symm)).trans
            ((congrArg (N.mul (T.mul T)).add (Int.mul_zero _)).trans (Int.add_zero _)))
        smaller t tlt v.natAbs tpos (Int.ofNat_inj.mp (v.natAbs_mul_self.trans descent))))
    q p hq h

/-- No rational number squares to a natural number strictly between two consecutive squares. -/
theorem not_rational_square {n k : Nat} (low : Nat.lt (k.mul k) n)
    (high : Nat.lt n (k.succ.mul k.succ)) (s : FiniteRatio) :
    Not (s.square.Equivalent (FiniteRatio.ofInt (Int.ofNat n))) := fun h =>
  let d := s.denPred.succ
  have cross : Eq (s.num.mul s.num) (Int.ofNat (n.mul (d.mul d))) :=
    (Int.mul_one (s.num.mul s.num)).symm.trans (Eq.trans h
      (congrArg (Int.ofNat n).mul (IntRatio.denominator_mul s.denPred s.denPred)))
  no_square_eq_mul_square low high s.num.natAbs d (Nat.succ_ne_zero s.denPred)
    (Int.ofNat_inj.mp (s.num.natAbs_mul_self.trans cross))

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
/-- No rational number squares to five. -/
theorem five_not_rational_square (s : FiniteRatio) :
    Not (s.square.Equivalent (FiniteRatio.ofInt (Int.ofNat Nat.zero.succ.succ.succ.succ.succ))) :=
  not_rational_square (k := Nat.zero.succ.succ) (Nat.le_refl _)
    (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl _)))) s

set_option allowUnsafeReducibility true in
attribute [local semireducible] Omega.Nat.add Omega.Nat.mul in
/-- No rational number squares to eight. -/
theorem eight_not_rational_square (s : FiniteRatio) :
    Not (s.square.Equivalent (FiniteRatio.ofInt (Int.ofNat
      Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ))) :=
  not_rational_square (k := Nat.zero.succ.succ)
    (Nat.le.step (Nat.le.step (Nat.le.step (Nat.le_refl _))))
    (Nat.le_refl _) s

end Omega.Arithmetic
