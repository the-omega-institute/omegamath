/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Euclidean.NonsquareObstruction
public import OmegaMath.Data.FiniteRatio.Order

/-!
Omega original.

A natural number that is not a square, in particular one strictly between two consecutive squares,
is not the square of a rational number.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

/-- A natural number strictly between two consecutive squares is not a square. -/
theorem not_square_of_between {n k : Nat} (low : Nat.lt (k.mul k) n)
    (high : Nat.lt n (k.succ.mul k.succ)) (q : Nat) : Not (Eq (q.mul q) n) := fun h =>
  (le_or_lt q k).elim
    (fun le => lt_irrefl n (lt_of_le_of_lt
      (Eq.subst (motive := fun x => Nat.le x (k.mul k)) h (Nat.mul_le_mul le le)) low))
    (fun lt => lt_irrefl n (lt_of_lt_of_le high
      (Eq.subst (motive := Nat.le (k.succ.mul k.succ)) h (Nat.mul_le_mul lt lt))))

/-- If `k² < n < (k+1)²`, then `n` times a nonzero square is never a square. -/
theorem no_square_eq_mul_square {n k : Nat} (low : Nat.lt (k.mul k) n)
    (high : Nat.lt n (k.succ.mul k.succ)) (p q : Nat) (hq : Not (Eq q Nat.zero))
    (h : Eq (p.mul p) (n.mul (q.mul q))) : False :=
  hq (nonsquare_iff.mp (not_square_of_between low high) p q h)

/-- If a natural number is not a square, then no rational number squares to it. -/
theorem not_rational_square_of_nonsquare {n : Nat} (hn : ∀ q : Nat, Not (Eq (q.mul q) n))
    (s : FiniteRatio) : Not (s.square.Equivalent (FiniteRatio.ofInt (Int.ofNat n))) := fun h =>
  let d := s.denPred.succ
  have cross : Eq (s.num.mul s.num) (Int.ofNat (n.mul (d.mul d))) :=
    (Int.mul_one (s.num.mul s.num)).symm.trans (Eq.trans h
      (congrArg (Int.ofNat n).mul (IntRatio.denominator_mul s.denPred s.denPred)))
  Nat.succ_ne_zero s.denPred (nonsquare_iff.mp hn s.num.natAbs d
    (Int.ofNat_inj.mp (s.num.natAbs_mul_self.trans cross)))

/-- No rational number squares to a natural number strictly between two consecutive squares. -/
theorem not_rational_square {n k : Nat} (low : Nat.lt (k.mul k) n)
    (high : Nat.lt n (k.succ.mul k.succ)) (s : FiniteRatio) :
    Not (s.square.Equivalent (FiniteRatio.ofInt (Int.ofNat n))) :=
  not_rational_square_of_nonsquare (not_square_of_between low high) s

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
