/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Data.FiniteRatio.Order
public import OmegaMath.Algebra.BigOperators.Range
public import OmegaMath.Arithmetic.NonnegativityCertificate

/-!
Omega original.

Repeated halving of an interval, controlled by reported peak sums. A window is accepted when the
report plus its error bound stays below `8/5`. An accepted window then holds at most one occurrence,
and a bounded number of halvings ends either with such windows covering the interval or with a
window at the last level that was not accepted.
-/

noncomputable section

@[expose] public section

namespace Omega.WindowBisection

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-! ### Sums of nonnegative ratios -/

/-- The sum of the first `n` ratios of a sequence. -/
def total (f : Nat → FiniteRatio) (n : Nat) : FiniteRatio :=
  sumRange FiniteRatio.zero FiniteRatio.add f n

private theorem le_add_of_nonneg (a b : FiniteRatio) (h : FiniteRatio.Le .zero b) :
    FiniteRatio.Le a (a.add b) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero a) (rationalRingLaws.refl _)
    (FiniteRatio.add_le_add_left h a)

private theorem le_add_of_nonneg_left (a b : FiniteRatio) (h : FiniteRatio.Le .zero a) :
    FiniteRatio.Le b (a.add b) :=
  FiniteRatio.le_congr (rationalRingLaws.zero_add b) (rationalRingLaws.refl _)
    (FiniteRatio.add_le_add_right h b)

private theorem total_nonneg (f : Nat → FiniteRatio) (terms : ∀ i, FiniteRatio.Le .zero (f i))
    (n : Nat) : FiniteRatio.Le .zero (total f n) :=
  Nat.rec (motive := fun n => FiniteRatio.Le .zero (total f n)) (FiniteRatio.le_refl _)
    (fun n ih => FiniteRatio.le_trans ih (le_add_of_nonneg _ _ (terms n))) n

/-- A bound below one term is a bound below the sum of nonnegative terms. -/
theorem le_total_of_le (f : Nat → FiniteRatio) (terms : ∀ i, FiniteRatio.Le .zero (f i))
    (t : FiniteRatio) (n i : Nat) (hi : Nat.lt i n)
    (h : FiniteRatio.Le t (f i)) : FiniteRatio.Le t (total f n) :=
  Nat.rec (motive := fun n => Nat.lt i n → FiniteRatio.Le t (total f n))
    (fun hi => False.elim (Nat.not_succ_le_zero _ hi))
    (fun n ih hi => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hi)).elim
      (fun e => FiniteRatio.le_trans (Eq.subst (motive := fun i => FiniteRatio.Le t (f i)) e h)
        (le_add_of_nonneg_left _ _ (total_nonneg f terms n)))
      (fun lt => FiniteRatio.le_trans (ih lt) (le_add_of_nonneg _ _ (terms n)))) n hi

/-- Two different terms at least `t` give a sum of nonnegative terms at least `t + t`. -/
theorem two_le_total (f : Nat → FiniteRatio) (terms : ∀ i, FiniteRatio.Le .zero (f i))
    (t : FiniteRatio) (n i j : Nat) (hij : Nat.lt i j) (hj : Nat.lt j n)
    (hi : FiniteRatio.Le t (f i)) (h : FiniteRatio.Le t (f j)) :
    FiniteRatio.Le (t.add t) (total f n) :=
  Nat.rec (motive := fun n => Nat.lt j n → FiniteRatio.Le (t.add t) (total f n))
    (fun hj => False.elim (Nat.not_succ_le_zero _ hj))
    (fun n ih hj => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ hj)).elim
      (fun e => FiniteRatio.add_le_add
        (le_total_of_le f terms t n i (Eq.subst (motive := Nat.lt i) e hij) hi)
        (Eq.subst (motive := fun j => FiniteRatio.Le t (f j)) e h))
      (fun lt => FiniteRatio.le_trans (ih lt) (le_add_of_nonneg _ _ (terms n)))) n hj

/-! ### Peaks -/

/-- The value `h^2/(h^2+x^2)` of a unit peak of height `h` at horizontal distance `x`. -/
def peak (h x : Int) : FiniteRatio := ⟨h.mul h, ((h.mul h).add (x.mul x)).natAbs.pred⟩

private theorem square_eq_ofNat (a : Int) : Exists (fun n : Nat => Eq (a.mul a) (.ofNat n)) :=
  Int.casesOn (motive := fun s => Int.NonNeg s → Exists (fun n : Nat => Eq s (.ofNat n)))
    (a.mul a) (fun n _ => ⟨n, rfl⟩) (fun n h => False.elim (Int.not_nonneg_negSucc n h))
    (Eq.subst (motive := Int.NonNeg) (Int.natAbs_mul_self (a := a)) (.mk _))

private theorem peak_denominator (h x : Int) (positive : Not (Eq h Int.zero)) :
    Eq (IntRatio.denominator (peak h x).denPred) ((h.mul h).add (x.mul x)) :=
  match square_eq_ofNat h, square_eq_ofNat x with
  | ⟨0, e⟩, _ => False.elim ((Int.mul_eq_zero.mp e).elim positive positive)
  | ⟨.succ m, e⟩, ⟨n, g⟩ =>
    have sum : Eq ((h.mul h).add (x.mul x)) (.ofNat (m.add n).succ) :=
      (Eq.map₂ Int.add e g).trans (congrArg Int.ofNat (Nat.succ_add m n))
    Eq.subst (motive := fun s : Int => Eq (IntRatio.denominator s.natAbs.pred) s) sum.symm rfl

/-- A peak is nonnegative. -/
theorem peak_nonneg (h x : Int) : FiniteRatio.Le .zero (peak h x) :=
  match square_eq_ofNat h with
  | ⟨n, e⟩ => Eq.subst (motive := fun s : Int => FiniteRatio.Le .zero
      ⟨s, ((h.mul h).add (x.mul x)).natAbs.pred⟩) e.symm
    (Eq.subst (motive := fun s : Int => s.le ((Int.ofNat n).mul (.ofNat 1)))
      (Int.zero_mul (IntRatio.denominator (peak h x).denPred)).symm (Int.ofNat_le.mpr
        (Nat.zero_le _)))

/-- The ratio `4/5`. -/
def fourFifths : FiniteRatio := ⟨.ofNat 4, 4⟩

/-- A peak of nonzero height is at least `4/5` exactly when twice the distance is at most the
height, in squares. -/
theorem fourFifths_le_peak_iff (h x : Int) (positive : Not (Eq h Int.zero)) :
    Iff (FiniteRatio.Le fourFifths (peak h x)) (((Int.ofNat 4).mul (x.mul x)).le (h.mul h)) :=
  let e := Expr.var
  let env := values (.cons (h.mul h) (.cons (x.mul x) .nil))
  have same : Eq (((h.mul h).mul (.ofNat 5)).sub
      ((Int.ofNat 4).mul ((h.mul h).add (x.mul x))))
        ((h.mul h).sub ((Int.ofNat 4).mul (x.mul x))) :=
    Expr.certify env (((e 0).mul (.const (.ofNat 5))).sub
      ((Expr.const (.ofNat 4)).mul ((e 0).add (e 1))))
      ((e 0).sub ((Expr.const (.ofNat 4)).mul (e 1))) rfl
  have clear := peak_denominator h x positive
  Iff.intro
    (fun g => Eq.subst (motive := Int.NonNeg) same (Eq.subst (motive := fun d : Int =>
      ((Int.ofNat 4).mul d).le ((h.mul h).mul (.ofNat 5))) clear g))
    (fun g => Eq.subst (motive := fun d : Int =>
      ((Int.ofNat 4).mul d).le ((h.mul h).mul (.ofNat 5))) clear.symm
        (Eq.subst (motive := Int.NonNeg) same.symm g))

/-! ### Windows -/

/-- The power `2^d` as an integer. -/
def scale (d : Nat) : Int := Nat.rec Int.one (fun _ s => (Int.ofNat 2).mul s) d

/-- The position `y` lies in the closed window number `k` among the `2^d` equal parts of the
interval from `0` to `w`, stated after multiplication by `2^d`. -/
def InWindow (w : Int) (d k : Nat) (y : Int) : Prop :=
  And (((Int.ofNat k).mul w).le ((scale d).mul y))
    (((scale d).mul y).le (((Int.ofNat k).add Int.one).mul w))

/-- A position in a window lies in at least one of its closed halves. -/
theorem inWindow_half (w : Int) (d k : Nat) (y : Int) (h : InWindow w d k y) :
    Or (InWindow w d.succ (Nat.mul 2 k) y) (InWindow w d.succ (Nat.mul 2 k).succ y) :=
  let e := Expr.var
  let two : Expr := .const (.ofNat 2)
  let one : Expr := .const (.ofNat 1)
  let env := values (.cons (.ofNat k) (.cons w (.cons (scale d) (.cons y .nil))))
  let s := (e 2).mul (e 3)
  let mid := ((two.mul (e 0)).add one).mul (e 1)
  let lower := s.sub ((e 0).mul (e 1))
  let upper := (((e 0).add one).mul (e 1)).sub s
  let doubled := (two.mul (e 2)).mul (e 3)
  (Int.le_total (doubled.eval env) (mid.eval env)).elim
    (fun g => Or.inl ⟨nonneg env (doubled.sub ((two.mul (e 0)).mul (e 1)))
        (.close 0 0 (.cons 2 .nil)) (.cons lower .nil) rfl ⟨h.left, True.intro⟩, g⟩)
    (fun g => Or.inr ⟨g, nonneg env (((((two.mul (e 0)).add one).add one).mul (e 1)).sub doubled)
        (.close 0 0 (.cons 2 .nil)) (.cons upper .nil) rfl ⟨h.right, True.intro⟩⟩)

/-- Twice the distance of a position from the centre of a window, multiplied by `2^d`. The window
has the length `w`, so twice this length is `2w`. -/
def offset (w : Int) (d k : Nat) (y : Int) : Int :=
  ((Int.ofNat 2).mul ((scale d).mul y)).sub (((Int.ofNat (Nat.mul 2 k)).add Int.one).mul w)

/-- The exact sum of the peaks of all occurrences at the centre of a window, with the length of the
window as the height. -/
def reading (w : Int) (y : Nat → Int) (n d k : Nat) : FiniteRatio :=
  total (fun i => peak ((Int.ofNat 2).mul w) (offset w d k (y i))) n

private theorem square_le {a b : Int} (h : (b.neg).le a) (g : a.le b) :
    (a.mul a).le (b.mul b) :=
  let e := Expr.var
  Eq.subst (motive := Int.NonNeg) (Expr.certify (values (.cons a (.cons b .nil)))
      (((e 1).sub (e 0)).mul ((e 0).sub (e 1).neg)) (((e 1).mul (e 1)).sub ((e 0).mul (e 0))) rfl)
    (Int.nonneg_mul g h)

/-- Every position in a window contributes a peak of at least `4/5`. -/
theorem fourFifths_le_of_inWindow (w : Int) (positive : Not (Eq w Int.zero)) (d k : Nat) (y : Int)
    (h : InWindow w d k y) :
    FiniteRatio.Le fourFifths (peak ((Int.ofNat 2).mul w) (offset w d k y)) :=
  let e := Expr.var
  let two : Expr := .const (.ofNat 2)
  let one : Expr := .const (.ofNat 1)
  let env := values (.cons (.ofNat k) (.cons w (.cons ((scale d).mul y) .nil)))
  let centre := ((two.mul (e 0)).add one).mul (e 1)
  let x := (two.mul (e 2)).sub centre
  let lower := (e 2).sub ((e 0).mul (e 1))
  let upper := (((e 0).add one).mul (e 1)).sub (e 2)
  have above : ((x.eval env).le w) := nonneg env ((e 1).sub x)
    (.close 0 0 (.cons 2 .nil)) (.cons upper .nil) rfl ⟨h.right, True.intro⟩
  have below : (w.neg.le (x.eval env)) := nonneg env (x.sub (e 1).neg)
    (.close 0 0 (.cons 2 .nil)) (.cons lower .nil) rfl ⟨h.left, True.intro⟩
  have bound : ((offset w d k y).mul (offset w d k y)).le (w.mul w) := square_le below above
  (fourFifths_le_peak_iff _ _ (Int.mul_ne_zero (Int.ofNat_succ_ne_zero 1) positive)).mpr
    (nonneg (values (.cons ((offset w d k y).mul (offset w d k y)) (.cons w .nil)))
      (((two.mul (e 1)).mul (two.mul (e 1))).sub ((Expr.const (.ofNat 4)).mul (e 0)))
      (.close 0 0 (.cons 4 .nil)) (.cons (((e 1).mul (e 1)).sub (e 0)) .nil) rfl
        ⟨bound, True.intro⟩)

/-- At most one of the first `n` occurrences lies in the window. Occurrences are counted by their
position in the list, so equal positions count separately. -/
def AtMostOne (w : Int) (y : Nat → Int) (n d k : Nat) : Prop :=
  ∀ i j, Nat.lt i n → Nat.lt j n → InWindow w d k (y i) → InWindow w d k (y j) → Eq i j

/-- If the report exceeds the exact reading minus the error bound and the report plus the error
bound is less than `8/5`, then the window holds at most one occurrence. -/
theorem atMostOne_of_report (w : Int) (positive : Not (Eq w Int.zero)) (y : Nat → Int)
    (n d k : Nat) (report error : FiniteRatio)
    (bound : FiniteRatio.Le (reading w y n d k) (report.add error))
    (small : FiniteRatio.Lt (report.add error) (fourFifths.add fourFifths)) :
    AtMostOne w y n d k :=
  fun i j hi hj p q =>
    let f := fun i => peak ((Int.ofNat 2).mul w) (offset w d k (y i))
    have contradiction : ∀ i j, Nat.lt i j → Nat.lt j n → InWindow w d k (y i) →
        InWindow w d k (y j) → False := fun i j hij hj p q =>
      FiniteRatio.lt_iff_not_le.mp (FiniteRatio.lt_of_le_of_lt bound small)
        (two_le_total f (fun _ => peak_nonneg _ _) fourFifths n i j hij hj
          (fourFifths_le_of_inWindow w positive d k (y i) p)
          (fourFifths_le_of_inWindow w positive d k (y j) q))
    (Nat.lt_or_ge i j).elim (fun h => False.elim (contradiction i j h hj p q))
      (fun h => (Nat.eq_or_lt_of_le h).elim (fun e => e.symm)
        (fun h => False.elim (contradiction j i h hi q p)))

/-! ### The procedure -/

/-- Accept a window, or else halve it while levels remain and require both halves to succeed. The
result is true when accepted windows cover the starting window. -/
def certify (accept : Nat → Nat → Bool) (levels : Nat) : Nat → Nat → Bool :=
  Nat.rec accept (fun _ next d k => Bool.rec
    (Bool.rec .false (next d.succ (Nat.mul 2 k).succ) (next d.succ (Nat.mul 2 k)))
      .true (accept d k)) levels

/-- The result of the procedure is always decided. If it is true, every position in the starting
window lies in an accepted window whose level is at least `d` and at most `d+levels`. If it is
false, some window at the last level was not accepted. -/
theorem certify_cases (w : Int) (accept : Nat → Nat → Bool) (levels d k : Nat) :
    And (Eq (certify accept levels d k) Bool.true → ∀ y, InWindow w d k y →
        Exists (fun d' => Exists (fun k' => And (And (Nat.le d d') (Nat.le d' (d.add levels)))
          (And (Eq (accept d' k') Bool.true) (InWindow w d' k' y)))))
      (Eq (certify accept levels d k) Bool.false →
        Exists (fun k' => Eq (accept (d.add levels) k') Bool.false)) :=
  Nat.rec (motive := fun levels => ∀ d k,
      And (Eq (certify accept levels d k) Bool.true → ∀ y, InWindow w d k y →
          Exists (fun d' => Exists (fun k' => And (And (Nat.le d d') (Nat.le d' (d.add levels)))
            (And (Eq (accept d' k') Bool.true) (InWindow w d' k' y)))))
        (Eq (certify accept levels d k) Bool.false →
          Exists (fun k' => Eq (accept (d.add levels) k') Bool.false)))
    (fun d k => ⟨fun h _ g => ⟨d, k, ⟨Nat.le_refl d, Nat.le_refl d⟩, h, g⟩, fun h => ⟨k, h⟩⟩)
    (fun levels ih d k =>
      let first := certify accept levels d.succ (Nat.mul 2 k)
      let second := certify accept levels d.succ (Nat.mul 2 k).succ
      let value : Bool → Bool → Bool → Bool := fun a b c => Bool.rec (Bool.rec .false c b) .true a
      have left := ih d.succ (Nat.mul 2 k)
      have right := ih d.succ (Nat.mul 2 k).succ
      have back : ∀ {k'}, Eq (accept (d.succ.add levels) k') Bool.false →
          Eq (accept (d.add levels.succ) k') Bool.false := fun {k'} h =>
        Eq.subst (motive := fun t => Eq (accept t k') Bool.false) (Nat.succ_add d levels) h
      let Found := fun (a b : Nat) (y : Int) => Exists (fun d' => Exists (fun k' =>
        And (And (Nat.le a d') (Nat.le d' b)) (And (Eq (accept d' k') Bool.true)
          (InWindow w d' k' y))))
      have deeper : ∀ {y}, Found d.succ (d.succ.add levels) y → Found d (d.add levels.succ) y :=
        fun ⟨d', k', range, found⟩ => ⟨d', k', ⟨Nat.le_trans (Nat.le_succ d) range.left,
          Eq.subst (motive := Nat.le d') (Nat.succ_add d levels) range.right⟩, found⟩
      have unfold : ∀ n d k, Eq (certify accept n.succ d k) (value (accept d k)
          (certify accept n d.succ (Nat.mul 2 k)) (certify accept n d.succ (Nat.mul 2 k).succ)) :=
        fun _ _ _ => rfl
      ⟨fun h y inside =>
        have split : ∀ a b c : Bool, Eq (value a b c) Bool.true →
            Or (Eq a Bool.true) (And (Eq b Bool.true) (Eq c Bool.true)) := fun a b c =>
          Bool.rec (motive := fun a => Eq (value a b c) Bool.true →
              Or (Eq a Bool.true) (And (Eq b Bool.true) (Eq c Bool.true)))
            (Bool.rec (motive := fun b => Eq (value .false b c) Bool.true →
                Or (Eq Bool.false Bool.true) (And (Eq b Bool.true) (Eq c Bool.true)))
              (fun e => Bool.noConfusion e) (fun e => Or.inr ⟨rfl, e⟩) b)
            (fun _ => Or.inl rfl) a
        (split (accept d k) first second ((unfold levels d k).symm.trans h)).elim
          (fun a => ⟨d, k, ⟨Nat.le_refl d, Nat.le_add_right d levels.succ⟩, a, inside⟩)
          (fun both => (inWindow_half w d k y inside).elim
            (fun g => deeper (left.left both.left y g))
            (fun g => deeper (right.left both.right y g))),
      fun h =>
        have split : ∀ a b c : Bool, Eq (value a b c) Bool.false →
            Or (Eq b Bool.false) (Eq c Bool.false) := fun a b c =>
          Bool.rec (motive := fun a => Eq (value a b c) Bool.false →
              Or (Eq b Bool.false) (Eq c Bool.false))
            (Bool.rec (motive := fun b => Eq (value .false b c) Bool.false →
                Or (Eq b Bool.false) (Eq c Bool.false))
              (fun _ => Or.inl rfl) (fun e => Or.inr e) b)
            (fun e => Bool.noConfusion e) a
        (split (accept d k) first second ((unfold levels d k).symm.trans h)).elim
          (fun b => match left.right b with | ⟨k', g⟩ => ⟨k', back g⟩)
          (fun c => match right.right c with | ⟨k', g⟩ => ⟨k', back g⟩)⟩) levels d k

/-- When every accepted window has a report with a valid error bound below `8/5`, a successful run
shows that no value of the interval occurs twice among the listed occurrences. -/
theorem no_repetition_of_certify (w : Int) (positive : Not (Eq w Int.zero)) (y : Nat → Int)
    (n : Nat) (accept : Nat → Nat → Bool) (report error : Nat → Nat → FiniteRatio)
    (bound : ∀ d k, FiniteRatio.Le (reading w y n d k) ((report d k).add (error d k)))
    (small : ∀ d k, Eq (accept d k) Bool.true →
      FiniteRatio.Lt ((report d k).add (error d k)) (fourFifths.add fourFifths))
    (levels : Nat) (success : Eq (certify accept levels 0 0) Bool.true) (i j : Nat)
    (hi : Nat.lt i n) (hj : Nat.lt j n) (inside : InWindow w 0 0 (y i)) (same : Eq (y i) (y j)) :
    Eq i j :=
  match (certify_cases w accept levels 0 0).left success (y i) inside with
  | ⟨d, k, _, h, g⟩ => atMostOne_of_report w positive y n d k (report d k) (error d k) (bound d k)
      (small d k h) i j hi hj g (Eq.subst (motive := InWindow w d k) same g)

end Omega.WindowBisection
