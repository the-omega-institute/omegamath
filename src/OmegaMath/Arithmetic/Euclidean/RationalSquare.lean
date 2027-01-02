/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Euclidean.SquareGap
public import OmegaMath.Data.FiniteRatio.Dyadic

/-!
Omega original.

Squares of rational numbers. A quotient `m / n` is the square of a rational number exactly when the
product `m n` is the square of a natural number, so this can be decided. If `x > 0` is a rational
square and `n > 0`, then `x (n + 1) / n` is not one, because `n (n + 1)` lies strictly between two
consecutive squares. Hence every interval of positive length contains a rational number that is not
a rational square.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- Every natural number is a square or is not a square. -/
theorem square_or_not (n : Nat) :
    Or (Exists (fun q : Nat => Eq (q.mul q) n)) (∀ q : Nat, Not (Eq (q.mul q) n)) :=
  have equal_or (a b : Nat) : Or (Eq a b) (Not (Eq a b)) :=
    (le_or_lt a b).elim
      (fun h => (le_or_lt b a).elim (fun g => Or.inl (Nat.le_antisymm h g))
        (fun g => Or.inr (ne_of_lt g)))
      (fun h => Or.inr (fun e => ne_of_lt h e.symm))
  have search (N : Nat) : Or (Exists (fun q : Nat => Eq (q.mul q) n))
      (∀ q : Nat, Nat.lt q N → Not (Eq (q.mul q) n)) :=
    Nat.rec (motive := fun N => Or (Exists (fun q : Nat => Eq (q.mul q) n))
        (∀ q : Nat, Nat.lt q N → Not (Eq (q.mul q) n)))
      (Or.inr (fun q h => False.elim (Nat.not_lt_zero q h)))
      (fun N ih => ih.elim Or.inl (fun none => (equal_or (N.mul N) n).elim
        (fun e => Or.inl (Exists.intro N e))
        (fun ne => Or.inr (fun q h => (equal_or q N).elim
          (fun e => Eq.subst (motive := fun t : Nat => Not (Eq (t.mul t) n)) e.symm ne)
          (fun g => none q (lt_of_le_of_ne (Nat.le_of_lt_succ h) g)))))) N
  have small (q : Nat) : Nat.le q (q.mul q) :=
    (Nat.eq_zero_or_pos q).elim
      (fun z => Eq.subst (motive := fun t => Nat.le t (q.mul q)) z.symm (Nat.zero_le _))
      (fun h => Eq.subst (motive := fun t => Nat.le t (q.mul q)) (Nat.one_mul q)
        (mul_le_mul_right h q))
  (search n.succ).elim Or.inl (fun none => Or.inr (fun q e =>
    none q (Nat.lt_succ_of_le (Eq.subst (motive := Nat.le q) e (small q))) e))

/-- The quotient `m / n` is the square of a rational number exactly when `m n` is the square of a
natural number. -/
theorem natDiv_square_iff {m n : Nat} (hn : Nat.lt Nat.zero n) :
    Iff (Exists (fun s : FiniteRatio => s.square.Equivalent (natDiv m n)))
      (Exists (fun q : Nat => Eq (q.mul q) (m.mul n))) :=
  Iff.intro
    (fun h => (square_or_not (m.mul n)).elim (fun g => g) (fun none => h.elim (fun s hs =>
      let d := natDiv n Nat.one
      have square : Equivalent (d.mul d) (natDiv (n.mul n) Nat.one) :=
        FiniteRatio.natDiv_mul n n Nat.zero_lt_one Nat.zero_lt_one
      have cleared : Equivalent ((natDiv m n).mul (natDiv (n.mul n) Nat.one))
          (natDiv (m.mul n) Nat.one) :=
        equivalent_trans (FiniteRatio.natDiv_mul m (n.mul n) hn Nat.zero_lt_one)
          ((FiniteRatio.natDiv_equivalent_iff (mul_pos hn Nat.zero_lt_one) Nat.zero_lt_one).mpr
            ((Nat.mul_one _).trans ((Nat.mul_assoc m n n).symm.trans
              (congrArg (m.mul n).mul (Nat.mul_one n).symm))))
      False.elim (not_rational_square_of_nonsquare none (s.mul d)
        (equivalent_trans (FiniteRatio.mul_mul_mul_comm s d s d)
          (equivalent_trans (FiniteRatio.mul_congr hs square) cleared))))))
    (fun h => h.elim (fun q hq => Exists.intro (natDiv q n)
      (equivalent_trans (FiniteRatio.natDiv_mul q q hn hn)
        ((FiniteRatio.natDiv_equivalent_iff (mul_pos hn hn) hn).mpr
          ((congrArg (fun t : Nat => t.mul n) hq).trans (Nat.mul_assoc m n n))))))

/-- The square of a rational number is nonnegative. -/
theorem rational_square_nonneg (s : FiniteRatio) : Le zero s.square :=
  FiniteRatio.zero_le_iff_num_nonneg.mpr (Int.square_nonneg s.num)

/-- Every rational number is the square of a rational number or is not. -/
theorem rational_square_or_not (x : FiniteRatio) :
    Or (Exists (fun s : FiniteRatio => s.square.Equivalent x))
      (∀ s : FiniteRatio, Not (s.square.Equivalent x)) :=
  (FiniteRatio.lt_or_le x zero).elim
    (fun h => Or.inr (fun s e => FiniteRatio.lt_iff_not_le.mp h
      (FiniteRatio.le_trans (rational_square_nonneg s) (FiniteRatio.le_of_equivalent e))))
    (fun h => (Int.nonneg_def.mp (FiniteRatio.zero_le_iff_num_nonneg.mp h)).elim (fun m e =>
      have value : Eq (natDiv m x.denPred.succ) x :=
        congrArg (fun a : Int => FiniteRatio.mk a x.denPred) e.symm
      have iff := natDiv_square_iff (m := m) (Nat.zero_lt_succ x.denPred)
      Eq.subst (motive := fun y => Or (Exists (fun s : FiniteRatio => s.square.Equivalent y))
          (∀ s : FiniteRatio, Not (s.square.Equivalent y))) value
        ((square_or_not (m.mul x.denPred.succ)).elim (fun g => Or.inl (iff.mpr g))
          (fun none => Or.inr (fun s hs => (iff.mp (Exists.intro s hs)).elim none)))))

/-- For `n > 0` the quotient `(n + 1) / n` is not the square of a rational number. -/
theorem not_rational_square_succ_div {n : Nat} (hn : Nat.lt Nat.zero n) (s : FiniteRatio) :
    Not (s.square.Equivalent (natDiv n.succ n)) := fun h =>
  ((natDiv_square_iff hn).mp (Exists.intro s h)).elim
    (not_square_of_between (k := n)
      (Eq.subst (motive := Nat.lt (n.mul n)) (Nat.succ_mul n n).symm
        (Eq.subst (motive := fun t => Nat.lt t ((n.mul n).add n)) (Nat.add_zero (n.mul n))
          (add_lt_add_left hn (n.mul n))))
      (Eq.subst (motive := Nat.lt (n.succ.mul n)) (Nat.mul_succ n.succ n).symm
        (Eq.subst (motive := fun t => Nat.lt t ((n.succ.mul n).add n.succ))
          (Nat.add_zero (n.succ.mul n)) (add_lt_add_left (Nat.zero_lt_succ n) (n.succ.mul n)))))

/-- If `x > 0` and `n > 0`, the rational numbers `x` and `x (n + 1) / n` are not both squares of
rational numbers. -/
theorem not_both_rational_squares {x : FiniteRatio} (hx : Lt zero x) {n : Nat}
    (hn : Nat.lt Nat.zero n) {s t : FiniteRatio} (hs : s.square.Equivalent x)
    (ht : t.square.Equivalent (x.mul (natDiv n.succ n))) : False :=
  not_rational_square_succ_div hn (t.mul s.inv)
    (equivalent_trans (FiniteRatio.mul_mul_mul_comm t s.inv t s.inv)
      (equivalent_trans (FiniteRatio.mul_congr ht (equivalent_trans
          (equivalent_symm (FiniteRatio.inv_mul s s)) (FiniteRatio.inv_congr hs)))
        (equivalent_trans (FiniteRatio.mul_comm _ _)
          (FiniteRatio.inv_mul_cancel_left (FiniteRatio.ne_zero_of_pos hx) _))))

/-- Between any two rational numbers `a < b` there is a rational number that is not the square of a
rational number. -/
theorem exists_not_rational_square {a b : FiniteRatio} (h : Lt a b) :
    Exists (fun x => And (And (Lt a x) (Lt x b))
      (∀ s : FiniteRatio, Not (s.square.Equivalent x))) :=
  let g := (b.sub a).half.half
  have hg : Lt zero g :=
    FiniteRatio.half_pos (FiniteRatio.half_pos (FiniteRatio.sub_pos_iff.mpr h))
  have total : Equivalent (((a.add g).add g).add (g.add g)) b :=
    let R := rationalRingLaws
    have twice := FiniteRatio.half_add_half (b.sub a).half
    equivalent_trans (FiniteRatio.add_congr (R.add_assoc a g g) (equivalent_refl _))
      (equivalent_trans (FiniteRatio.add_congr (FiniteRatio.add_congr (equivalent_refl a) twice)
          twice)
        (equivalent_trans (R.add_assoc a _ _) (equivalent_trans
          (FiniteRatio.add_congr (equivalent_refl a) (FiniteRatio.half_add_half (b.sub a)))
          (equivalent_trans (R.add_comm _ _) (FiniteRatio.sub_add_cancel b a)))))
  let c := a.add g
  have above : Lt a c := FiniteRatio.lt_add_of_pos hg a
  have room : Lt (c.add g) b := FiniteRatio.lt_congr (equivalent_refl _) total
    (FiniteRatio.lt_add_of_pos (FiniteRatio.lt_of_lt_of_le hg
      (FiniteRatio.le_congr (rationalRingLaws.add_zero g) (equivalent_refl _)
        (FiniteRatio.add_le_add_left (FiniteRatio.le_of_lt hg) g))) (c.add g))
  have below : Lt c b := FiniteRatio.lt_of_lt_of_le (FiniteRatio.lt_add_of_pos hg c)
    (FiniteRatio.le_of_lt room)
  (FiniteRatio.lt_or_le zero c).elim
    (fun hc => (rational_square_or_not c).elim
      (fun hs => hs.elim (fun _ hs =>
        let k := (c.inv.mul g).denPred
        let n := Nat.one.succ.pow k
        have hn : Nat.lt Nat.zero n := Nat.two_pow_pos k
        have part : Equivalent (natDiv n.succ n) (one.add (dyadic k)) :=
          equivalent_trans (equivalent_symm (FiniteRatio.sub_add_cancel (natDiv n.succ n) one))
            (equivalent_trans (rationalRingLaws.add_comm _ _)
              (FiniteRatio.add_congr (equivalent_refl one) (equivalent_trans
                (FiniteRatio.natDiv_sub (m := n.succ) (m' := Nat.one) (w := Nat.one) hn
                  Nat.zero_lt_one ((congrArg (fun t : Nat => t.add Nat.one) (Nat.one_mul n)).trans
                    (Nat.mul_one n.succ).symm))
                ((FiniteRatio.natDiv_equivalent_iff (mul_pos hn Nat.zero_lt_one) hn).mpr
                  (congrArg Nat.one.mul (Nat.mul_one n).symm)))))
        have step : Le (c.mul (dyadic k)) g := FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt hc)
            (FiniteRatio.dyadic_le_of_pos (FiniteRatio.mul_pos (FiniteRatio.inv_pos_iff.mpr hc)
              hg)))
          (FiniteRatio.le_of_equivalent (equivalent_trans
            (equivalent_symm (rationalRingLaws.mul_assoc c c.inv g))
            (equivalent_trans (FiniteRatio.mul_congr (FiniteRatio.mul_inv_cancel_of_ne
              (FiniteRatio.ne_zero_of_pos hc)) (equivalent_refl g)) (FiniteRatio.one_mul g))))
        have value : Equivalent (c.mul (natDiv n.succ n)) (c.add (c.mul (dyadic k))) :=
          equivalent_trans (FiniteRatio.mul_congr (equivalent_refl c) part)
            (equivalent_trans (rationalRingLaws.mul_add c one (dyadic k))
              (FiniteRatio.add_congr (rationalRingLaws.mul_one c) (equivalent_refl _)))
        Exists.intro (c.mul (natDiv n.succ n)) (And.intro
          (And.intro
            (FiniteRatio.lt_of_lt_of_le above (FiniteRatio.le_congr
              (rationalRingLaws.add_zero c) (equivalent_symm value)
              (FiniteRatio.add_le_add_left (FiniteRatio.mul_nonneg (FiniteRatio.le_of_lt hc)
                (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos k))) c)))
            (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_congr (equivalent_symm value)
              (equivalent_refl _) (FiniteRatio.add_le_add_left step c)) room))
          (fun _ ht => not_both_rational_squares hc hn hs ht))))
      (fun none => Exists.intro c (And.intro (And.intro above below) none)))
    (fun hc =>
      have hh : Lt zero g.half := FiniteRatio.half_pos hg
      let d := a.add g.half
      have near : Lt d c := FiniteRatio.lt_congr (equivalent_refl d)
        (equivalent_trans (rationalRingLaws.add_assoc a g.half g.half)
          (FiniteRatio.add_congr (equivalent_refl a) (FiniteRatio.half_add_half g)))
        (FiniteRatio.lt_add_of_pos hh d)
      Exists.intro d (And.intro (And.intro (FiniteRatio.lt_add_of_pos hh a)
          (FiniteRatio.lt_of_lt_of_le near (FiniteRatio.le_of_lt below)))
        (fun s e => FiniteRatio.lt_iff_not_le.mp (FiniteRatio.lt_of_lt_of_le near hc)
          (FiniteRatio.le_trans (rational_square_nonneg s) (FiniteRatio.le_of_equivalent e)))))

end Omega.Arithmetic
