/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticRoots
public import OmegaMath.Arithmetic.RatioInterval.Sequence.BinaryGrid
public import OmegaMath.Matrix.RationalMat2

/-!
Omega original.

Rational enclosures of the two eigenvalues of a two by two matrix of exact ratios. An enclosure is
a sequence of rational intervals across which the characteristic polynomial changes sign. For every
matrix with nonnegative discriminant the two sequences meet the trace with their sum and the
determinant with their product. For a symmetric matrix the starting intervals are read off from the
entries, and from level one on the sequences are apart by at least the greater of `|a - d|` and
`|b|`.
-/

noncomputable section

@[expose] public section

namespace Omega.RationalMat2

open Omega.Polynomial (Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one min max dyadic twoPow natDiv polyEval)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Ordered Overlap point Rises SignChange Same Mem Inside)
open RatioInterval.Quadratic (Pair upperRoot lowerRoot separationLevel)

/-! ### Every matrix with nonnegative discriminant -/

/-- For every matrix with nonnegative discriminant, at any two levels the enclosures of the lower
and of the upper eigenvalue have a sum that meets the trace and a product that meets the
determinant. -/
theorem trace_det_overlap {A : RationalMat2} (h : Le zero A.disc) (k m : Nat) :
    let S := lowerRoot A.trace A.det k
    let U := upperRoot A.trace A.det m
    And (Overlap (S.add U) (point A.trace)) (Overlap (S.mul U) (point A.det)) :=
  have p := RatioInterval.Quadratic.pair_roots h k m
  And.intro p.overlap_add p.overlap_mul

/-- For every matrix with nonnegative discriminant, the enclosures of the two eigenvalues are apart
at all levels from the separation level on exactly when the discriminant is not zero. -/
theorem separated_iff {A : RationalMat2} (h : Le zero A.disc) :
    let N := separationLevel A.trace A.det
      ((RatioInterval.Quadratic.lowerStart A.trace A.det).width.add
        (RatioInterval.Quadratic.upperStart A.trace A.det).width)
    Iff (Not (Equivalent A.disc zero)) (∀ k m, Nat.le N k → Nat.le N m →
      Lt (lowerRoot A.trace A.det k).upper (upperRoot A.trace A.det m).lower) :=
  (RatioInterval.Quadratic.pair_start h).separated_iff

/-- The discriminant is nonnegative exactly when the characteristic polynomial changes sign across
some rational interval, so a matrix with negative discriminant has no enclosure at all. -/
theorem disc_nonneg_iff {A : RationalMat2} :
    Iff (Le zero A.disc) (Exists (SignChange (polyEval A.characteristic))) :=
  RatioInterval.Quadratic.discriminant_nonneg_iff

/-- Where the characteristic polynomial changes sign across an ordered interval inside `K`, every
ratio `x` of the interval is an approximate eigenvalue with the vector `(b, x - a)`: the first
coordinate of `(A - x)(b, x - a)` is zero and the second has absolute value at most the slope bound
on `K` times the width. -/
theorem approximate_eigenvector (A : RationalMat2) {I K : RatioInterval} (o : Ordered I)
    (i : Inside I K) (h : SignChange (polyEval A.characteristic) I) {x : FiniteRatio}
    (hx : Mem x I) :
    let v := A.b
    let w := x.sub A.a
    And (Equivalent (((A.a.mul v).add (A.b.mul w)).sub (x.mul v)) zero)
      (Le (((A.c.mul v).add (A.d.mul w)).sub (x.mul w)).abs
        ((RatioInterval.slopeBound A.characteristic K).mul I.width.abs)) :=
  have r := A.residual x
  And.intro r.left (FiniteRatio.le_congr
    (equivalent_symm (equivalent_trans (FiniteRatio.abs_congr r.right) (FiniteRatio.abs_neg _)))
    (equivalent_refl _) (RatioInterval.abs_polyEval_le o i h hx))

/-! ### Symmetric matrices -/

/-- The interval from `max a d` to `max a d + |b|`. -/
def symmetricUpper (A : RationalMat2) : RatioInterval :=
  ⟨max A.a A.d, (max A.a A.d).add A.b.abs⟩

/-- The interval from `min a d - |b|` to `min a d`. -/
def symmetricLower (A : RationalMat2) : RatioInterval :=
  ⟨(min A.a A.d).sub A.b.abs, min A.a A.d⟩

/-- The bisection of the characteristic polynomial from `[max a d, max a d + |b|]`. -/
def upperEigenvalue (A : RationalMat2) : Nat → RatioInterval :=
  RatioInterval.Sequence.bisect (polyEval A.characteristic) A.symmetricUpper

/-- The bisection of the characteristic polynomial from `[min a d - |b|, min a d]`. -/
def lowerEigenvalue (A : RationalMat2) : Nat → RatioInterval :=
  RatioInterval.Sequence.bisect (fun x => (polyEval A.characteristic x).neg) A.symmetricLower

private theorem max_min (a d : FiniteRatio) :
    Or (And (Equivalent a (max a d)) (Equivalent d (min a d)))
      (And (Equivalent d (max a d)) (Equivalent a (min a d))) :=
  (FiniteRatio.le_total a d).elim
    (fun h => Or.inr (And.intro
      (FiniteRatio.le_antisymm (FiniteRatio.le_max_right a d)
        (FiniteRatio.max_le h (FiniteRatio.le_refl d)))
      (FiniteRatio.le_antisymm (FiniteRatio.le_min (FiniteRatio.le_refl a) h)
        (FiniteRatio.min_le_left a d))))
    (fun h => Or.inl (And.intro
      (FiniteRatio.le_antisymm (FiniteRatio.le_max_left a d)
        (FiniteRatio.max_le (FiniteRatio.le_refl a) h))
      (FiniteRatio.le_antisymm (FiniteRatio.le_min h (FiniteRatio.le_refl d))
        (FiniteRatio.min_le_right a d))))

private theorem square_nonneg (x : FiniteRatio) : Le zero (x.mul x) :=
  (FiniteRatio.le_total zero x).elim (fun h => FiniteRatio.mul_nonneg h h)
    (fun h => FiniteRatio.le_congr (rationalRingLaws.mul_zero x) (equivalent_refl _)
      (FiniteRatio.mul_le_mul_of_nonpos_left h h))

private abbrev vars (a b c d : FiniteRatio) : Variables FiniteRatio :=
  .cons a (.cons b (.cons c (.cons d (Variables.nil rationalRing))))

section

variable {A : RationalMat2} (h : A.Symmetric)
include h

/-- For a symmetric matrix the characteristic polynomial is
`(x - max a d) (x - min a d) - |b|²`. -/
theorem characteristic_symmetric (x : FiniteRatio) :
    Equivalent (polyEval A.characteristic x)
      (((x.sub (max A.a A.d)).mul (x.sub (min A.a A.d))).sub (A.b.abs.mul A.b.abs)) :=
  have off : Equivalent (A.b.neg.mul A.c.neg) (A.b.abs.mul A.b.abs) :=
    equivalent_trans (prove rationalRing rationalRingLaws (vars A.b A.c zero zero)
        (.mul (.neg e0) (.neg e1)) (.mul e0 e1) rfl)
      (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl A.b) (equivalent_symm h))
        (equivalent_trans (equivalent_symm (FiniteRatio.abs_of_nonneg (square_nonneg A.b)))
          (FiniteRatio.abs_mul A.b A.b)))
  have shift : ∀ {y z : FiniteRatio}, Equivalent y z → Equivalent (x.sub y) (x.sub z) :=
    fun e => FiniteRatio.add_congr (equivalent_refl x) (FiniteRatio.neg_congr e)
  have diagonal : Equivalent ((x.sub A.a).mul (x.sub A.d))
      ((x.sub (max A.a A.d)).mul (x.sub (min A.a A.d))) :=
    (max_min A.a A.d).elim
      (fun g => FiniteRatio.mul_congr (shift g.left) (shift g.right))
      (fun g => equivalent_trans (FiniteRatio.mul_comm _ _)
        (FiniteRatio.mul_congr (shift g.left) (shift g.right)))
  equivalent_trans (equivalent_symm (A.det_shifted x))
    (FiniteRatio.add_congr diagonal (FiniteRatio.neg_congr off))

omit h in
private theorem spread_nonneg (A : RationalMat2) :
    Le zero ((max A.a A.d).sub (min A.a A.d)) :=
  FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.min_le_max A.a A.d)

/-- For a symmetric matrix the two starting intervals enclose the two eigenvalues. -/
theorem symmetric_pair : Pair A.trace A.det A.symmetricLower A.symmetricUpper :=
  let m := max A.a A.d
  let n := min A.a A.d
  let β := A.b.abs
  have hβ : Le zero β := FiniteRatio.abs_nonneg A.b
  have r := spread_nonneg A
  have sum : Equivalent A.trace (m.add n) := (max_min A.a A.d).elim
    (fun g => FiniteRatio.add_congr g.left g.right)
    (fun g => equivalent_trans (rationalRingLaws.add_comm A.a A.d)
      (FiniteRatio.add_congr g.left g.right))
  have at_max : Le (polyEval A.characteristic m) zero := FiniteRatio.le_congr
    (equivalent_symm (equivalent_trans (A.characteristic_symmetric h m)
      (prove rationalRing rationalRingLaws (vars m n β zero)
        (.sub (.mul (.sub e0 e0) (.sub e0 e1)) (.mul e2 e2)) (.neg (.mul e2 e2)) rfl)))
    (equivalent_refl zero) (FiniteRatio.neg_nonpos (square_nonneg β))
  have at_min : Le (polyEval A.characteristic n) zero := FiniteRatio.le_congr
    (equivalent_symm (equivalent_trans (A.characteristic_symmetric h n)
      (prove rationalRing rationalRingLaws (vars m n β zero)
        (.sub (.mul (.sub e1 e0) (.sub e1 e1)) (.mul e2 e2)) (.neg (.mul e2 e2)) rfl)))
    (equivalent_refl zero) (FiniteRatio.neg_nonpos (square_nonneg β))
  have outer := FiniteRatio.mul_nonneg hβ r
  have top : Le zero (polyEval A.characteristic (m.add β)) := FiniteRatio.le_congr
    (equivalent_refl zero)
    (equivalent_symm (equivalent_trans (A.characteristic_symmetric h (m.add β))
      (prove rationalRing rationalRingLaws (vars m n β zero)
        (.sub (.mul (.sub (.add e0 e2) e0) (.sub (.add e0 e2) e1)) (.mul e2 e2))
        (.mul e2 (.sub e0 e1)) rfl))) outer
  have bottom : Le zero (polyEval A.characteristic (n.sub β)) := FiniteRatio.le_congr
    (equivalent_refl zero)
    (equivalent_symm (equivalent_trans (A.characteristic_symmetric h (n.sub β))
      (prove rationalRing rationalRingLaws (vars m n β zero)
        (.sub (.mul (.sub (.sub e1 e2) e0) (.sub (.sub e1 e2) e1)) (.mul e2 e2))
        (.mul e2 (.sub e0 e1)) rfl))) outer
  have order : Le n m := FiniteRatio.min_le_max A.a A.d
  Pair.mk
    (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero n)
      (FiniteRatio.add_le_add_left (FiniteRatio.neg_nonpos hβ) n))
    (FiniteRatio.le_congr (rationalRingLaws.add_zero m) (equivalent_refl _)
      (FiniteRatio.add_le_add_left hβ m))
    (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm sum)
      (FiniteRatio.add_le_add_right order n))
    (FiniteRatio.le_congr (equivalent_symm sum) (equivalent_refl _)
      (FiniteRatio.add_le_add_left order m))
    (And.intro (FiniteRatio.neg_nonpos bottom) (FiniteRatio.neg_nonneg at_min))
    (And.intro at_max top)

/-- For a symmetric matrix, at any two levels the two bisections enclose the two eigenvalues, their
sum meets the trace and their product meets the determinant. -/
theorem symmetric_trace_det (k m : Nat) :
    let S := A.lowerEigenvalue k
    let U := A.upperEigenvalue m
    And (Pair A.trace A.det S U)
      (And (Overlap (S.add U) (point A.trace)) (Overlap (S.mul U) (point A.det))) :=
  have p := (A.symmetric_pair h).bisect k m
  And.intro p (And.intro p.overlap_add p.overlap_mul)

omit h in
/-- Both bisections have width `|b| / 2^k` at level `k`. -/
theorem width_eigenvalues (A : RationalMat2) (k : Nat) :
    let w := A.b.abs.mul (dyadic k)
    And (Equivalent (A.lowerEigenvalue k).width w) (Equivalent (A.upperEigenvalue k).width w) :=
  And.intro
    (equivalent_trans (RatioInterval.Sequence.width_bisect _ A.symmetricLower k)
      (FiniteRatio.mul_congr (FiniteRatio.sub_sub_self _ _) (equivalent_refl _)))
    (equivalent_trans (RatioInterval.Sequence.width_bisect _ A.symmetricUpper k)
      (FiniteRatio.mul_congr (FiniteRatio.add_sub_cancel_left _ _) (equivalent_refl _)))

/-- If `|b| ≤ 2^s`, both bisections read from level `s` on are ordered, nested and at most `2^-k`
wide at level `k`. -/
theorem isDyadic_eigenvalues {s : Nat} (hs : Le A.b.abs (twoPow s)) :
    let read := RatioInterval.Sequence.sample (RatioInterval.Sequence.shift s)
    And (RatioInterval.Sequence.IsDyadic (read A.lowerEigenvalue))
      (RatioInterval.Sequence.IsDyadic (read A.upperEigenvalue)) :=
  have p := A.symmetric_pair h
  have z := equivalent_refl (twoPow s)
  And.intro
    (RatioInterval.Sequence.isDyadic_bisect _ p.orderedLower (FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.sub_sub_self _ _)) z hs))
    (RatioInterval.Sequence.isDyadic_bisect _ p.orderedUpper (FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.add_sub_cancel_left _ _)) z hs))

private theorem midpoint_gap (small : Lt ((max A.a A.d).sub (min A.a A.d)) A.b.abs) :
    And (Eq (A.upperEigenvalue Nat.one).lower A.symmetricUpper.midpoint)
      (Eq (A.lowerEigenvalue Nat.one).upper A.symmetricLower.midpoint) :=
  let m := max A.a A.d
  let n := min A.a A.d
  let β := A.b.abs
  let c : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
  let η := β.half
  let g := (β.sub (m.sub n)).add η
  have hβ : Lt zero β := FiniteRatio.lt_of_le_of_lt (spread_nonneg A) small
  have hη : Lt zero η := FiniteRatio.half_pos hβ
  have hg : Lt zero g := FiniteRatio.lt_congr (rationalRingLaws.add_zero zero)
    (equivalent_refl _)
    (FiniteRatio.add_lt_add_of_lt_of_le (FiniteRatio.sub_pos_iff.mpr small) hη.left)
  have twice : Equivalent β (η.add η) := equivalent_symm (FiniteRatio.half_add_half β)
  have value : ∀ x : FiniteRatio, Equivalent (polyEval A.characteristic x)
      (((x.sub m).mul (x.sub n)).sub ((η.add η).mul (η.add η))) := fun x =>
    equivalent_trans (A.characteristic_symmetric h x) (FiniteRatio.add_congr (equivalent_refl _)
      (FiniteRatio.neg_congr (FiniteRatio.mul_congr twice twice)))
  have error : Equivalent (η.mul (((η.add η).sub (m.sub n)).add η)) (η.mul g) :=
    FiniteRatio.mul_congr (equivalent_refl η) (FiniteRatio.add_congr (FiniteRatio.add_congr
      (equivalent_symm twice) (equivalent_refl _)) (equivalent_refl η))
  have up : Equivalent A.symmetricUpper.midpoint (m.add η) :=
    equivalent_trans (prove rationalRing rationalRingLaws (vars m β c zero)
        (.mul (.add e0 (.add e0 e1)) e2) (.add (.add (.mul e0 e2) (.mul e0 e2)) (.mul e1 e2)) rfl)
      (FiniteRatio.add_congr (FiniteRatio.half_add_half m) (equivalent_refl η))
  have down : Equivalent A.symmetricLower.midpoint (n.sub η) :=
    equivalent_trans (prove rationalRing rationalRingLaws (vars n β c zero)
        (.mul (.add (.sub e0 e1) e0) e2) (.sub (.add (.mul e0 e2) (.mul e0 e2)) (.mul e1 e2)) rfl)
      (FiniteRatio.add_congr (FiniteRatio.half_add_half n) (equivalent_refl η.neg))
  have negative : Lt (η.mul g).neg zero :=
    FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl zero)
      (equivalent_symm (FiniteRatio.neg_neg _)) (FiniteRatio.mul_pos hη hg))
  have vUp : Lt (polyEval A.characteristic A.symmetricUpper.midpoint) zero :=
    FiniteRatio.lt_congr (equivalent_symm (equivalent_trans (FiniteRatio.polyEval_congr _ up)
      (equivalent_trans (value (m.add η)) (equivalent_trans
        (prove rationalRing rationalRingLaws (vars m n η zero)
          (.sub (.mul (.sub (.add e0 e2) e0) (.sub (.add e0 e2) e1))
            (.mul (.add e2 e2) (.add e2 e2)))
          (.neg (.mul e2 (.add (.sub (.add e2 e2) (.sub e0 e1)) e2))) rfl)
        (FiniteRatio.neg_congr error))))) (equivalent_refl zero) negative
  have vDown : Lt (polyEval A.characteristic A.symmetricLower.midpoint) zero :=
    FiniteRatio.lt_congr (equivalent_symm (equivalent_trans (FiniteRatio.polyEval_congr _ down)
      (equivalent_trans (value (n.sub η)) (equivalent_trans
        (prove rationalRing rationalRingLaws (vars m n η zero)
          (.sub (.mul (.sub (.sub e1 e2) e0) (.sub (.sub e1 e2) e1))
            (.mul (.add e2 e2) (.add e2 e2)))
          (.neg (.mul e2 (.add (.sub (.add e2 e2) (.sub e0 e1)) e2))) rfl)
        (FiniteRatio.neg_congr error))))) (equivalent_refl zero) negative
  And.intro (congrArg RatioInterval.lower (RatioInterval.halve_of_neg vUp))
    (congrArg RatioInterval.upper (RatioInterval.halve_of_nonneg
      (f := fun x => (polyEval A.characteristic x).neg) (FiniteRatio.neg_nonneg vDown.left)))

/-- For a symmetric matrix the two bisections are, at all levels from one on, at least
`max |a - d| |b|` apart. The two levels may differ. -/
theorem symmetric_gap {k m : Nat} (hk : Nat.le Nat.one k) (hm : Nat.le Nat.one m) :
    Le (max (A.a.sub A.d).abs A.b.abs)
      ((A.upperEigenvalue m).lower.sub (A.lowerEigenvalue k).upper) :=
  let M := max A.a A.d
  let n := min A.a A.d
  let β := A.b.abs
  let r := M.sub n
  have p := A.symmetric_pair h
  have spread : Le (A.a.sub A.d).abs r := FiniteRatio.abs_le_iff.mpr (And.intro
    (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.neg_sub M n)) (equivalent_refl _)
      (FiniteRatio.add_le_add (FiniteRatio.min_le_left A.a A.d)
        (FiniteRatio.neg_le_neg (FiniteRatio.le_max_right A.a A.d))))
    (FiniteRatio.add_le_add (FiniteRatio.le_max_left A.a A.d)
      (FiniteRatio.neg_le_neg (FiniteRatio.min_le_right A.a A.d))))
  have finish : ∀ {s u : FiniteRatio}, Le (max (A.a.sub A.d).abs β) (u.sub s) →
      Le u (A.upperEigenvalue m).lower → Le (A.lowerEigenvalue k).upper s →
      Le (max (A.a.sub A.d).abs β)
        ((A.upperEigenvalue m).lower.sub (A.lowerEigenvalue k).upper) := fun g l l' =>
    FiniteRatio.le_trans g (FiniteRatio.add_le_add l (FiniteRatio.neg_le_neg l'))
  (FiniteRatio.lt_or_le r β).elim
    (fun small =>
      let c : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
      have e := A.midpoint_gap h small
      have wide : Equivalent (A.symmetricUpper.midpoint.sub A.symmetricLower.midpoint)
          (r.add β) :=
        equivalent_trans (prove rationalRing rationalRingLaws (vars M n β c)
            (.sub (.mul (.add e0 (.add e0 e2)) e3) (.mul (.add (.sub e1 e2) e1) e3))
            (.add (.sub (.add (.mul e0 e3) (.mul e0 e3)) (.add (.mul e1 e3) (.mul e1 e3)))
              (.add (.mul e2 e3) (.mul e2 e3))) rfl)
          (FiniteRatio.add_congr (FiniteRatio.add_congr (FiniteRatio.half_add_half M)
            (FiniteRatio.neg_congr (FiniteRatio.half_add_half n))) (FiniteRatio.half_add_half β))
      have hr := spread_nonneg A
      have enough : Le (max (A.a.sub A.d).abs β) (r.add β) := FiniteRatio.max_le
        (FiniteRatio.le_trans spread (FiniteRatio.le_congr (rationalRingLaws.add_zero r)
          (equivalent_refl _) (FiniteRatio.add_le_add_left (FiniteRatio.abs_nonneg A.b) r)))
        (FiniteRatio.le_congr (rationalRingLaws.zero_add β) (equivalent_refl _)
          (FiniteRatio.add_le_add_right hr β))
      finish (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm wide) enough)
        (FiniteRatio.le_trans (FiniteRatio.le_of_eq e.left.symm)
          (RatioInterval.Sequence.nested_bisect _ p.orderedUpper Nat.one m hm).left)
        (FiniteRatio.le_trans
          (RatioInterval.Sequence.nested_bisect _ p.orderedLower Nat.one k hk).right
          (FiniteRatio.le_of_eq e.right)))
    (fun big => finish (s := n) (u := M) (FiniteRatio.max_le spread big)
      (RatioInterval.Sequence.bisect_inside _ p.orderedUpper m).left
      (RatioInterval.Sequence.bisect_inside _ p.orderedLower k).right)

/-- For a symmetric matrix the two bisections are apart at every pair of levels from one on
exactly when the discriminant is not zero. -/
theorem symmetric_separated_iff :
    Iff (Not (Equivalent A.disc zero)) (∀ k m, Nat.le Nat.one k → Nat.le Nat.one m →
      Lt (A.lowerEigenvalue k).upper (A.upperEigenvalue m).lower) :=
  Iff.intro
    (fun ne _ _ hk hm =>
      let G := max (A.a.sub A.d).abs A.b.abs
      have pos : Lt zero G := (FiniteRatio.lt_or_le zero G).elim (fun l => l) (fun l =>
        have vanish : ∀ {x : FiniteRatio}, Le x.abs G → Equivalent x zero := fun {x} g =>
          have bound := FiniteRatio.le_trans g l
          FiniteRatio.le_antisymm (FiniteRatio.le_trans (FiniteRatio.le_abs_self x) bound)
            (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _)
              (equivalent_symm FiniteRatio.neg_zero)
              (FiniteRatio.le_trans (FiniteRatio.neg_le_abs x) bound)))
        have za := vanish (FiniteRatio.le_max_left (A.a.sub A.d).abs A.b.abs)
        have zb : Equivalent (A.b.mul A.c) zero := FiniteRatio.mul_eq_zero_iff.mpr
          (Or.inl (vanish (FiniteRatio.le_max_right (A.a.sub A.d).abs A.b.abs)))
        have two := equivalent_trans (FiniteRatio.add_congr zb zb)
          (rationalRingLaws.add_zero zero)
        False.elim (ne (equivalent_trans A.disc_eq (equivalent_trans
          (FiniteRatio.add_congr (FiniteRatio.mul_eq_zero_iff.mpr (Or.inl za))
            (equivalent_trans (FiniteRatio.add_congr two two) (rationalRingLaws.add_zero zero)))
          (rationalRingLaws.add_zero zero)))))
      FiniteRatio.sub_pos_iff.mp (FiniteRatio.lt_of_lt_of_le pos (A.symmetric_gap h hk hm)))
    (fun g e => FiniteRatio.ne_zero_of_pos
      (((A.symmetric_pair h).bisect Nat.one Nat.one).discriminant_pos
        (g Nat.one Nat.one (Nat.le_refl _) (Nat.le_refl _))) e)

/-- For a symmetric matrix the bisections from the entries and those from half the trace overlap
at every pair of levels. -/
theorem symmetric_overlap_roots (k m : Nat) :
    And (Overlap (A.lowerEigenvalue k) (lowerRoot A.trace A.det m))
      (Overlap (A.upperEigenvalue k) (upperRoot A.trace A.det m)) :=
  have p := (A.symmetric_pair h).bisect k k
  have q := RatioInterval.Quadratic.pair_roots (A.disc_nonneg_of_symmetric h) m m
  have back : ∀ {T : RatioInterval}, Rises (fun x => (polyEval A.characteristic x).neg) T →
      SignChange (polyEval A.characteristic) T := fun g =>
    have z := equivalent_symm FiniteRatio.neg_zero
    Or.inr (And.intro
      (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _) z g.left))
      (FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr z (equivalent_refl _) g.right)))
  And.intro
    (RatioInterval.Quadratic.overlap_below p.orderedLower q.orderedLower p.below q.below
      (back p.falls) (back q.falls))
    (RatioInterval.Quadratic.overlap_above p.orderedUpper q.orderedUpper p.above q.above
      (Or.inl p.rises) (Or.inl q.rises))

end

/-! ### A worked matrix -/

private abbrev two : Nat := Nat.one.succ
private abbrev three : Nat := two.succ
private abbrev four : Nat := three.succ
private abbrev five : Nat := four.succ
private abbrev eight : Nat := four.add four
private abbrev ten : Nat := five.add five

/-- The symmetric matrix with rows `(2, 1)` and `(1, 1)`. Its trace is `3` and its determinant
is `1`. -/
def fibonacci : RationalMat2 := ⟨natDiv Nat.one.succ Nat.one, one, one, one⟩

/-- The matrix with rows `(2, 1)` and `(1, 1)` is symmetric, has trace `3`, determinant `1` and
discriminant `5`. -/
theorem fibonacci_data :
    And fibonacci.Symmetric (And (Equivalent fibonacci.trace (natDiv Nat.one.succ.succ Nat.one))
      (And (Equivalent fibonacci.det one)
        (Equivalent fibonacci.disc (natDiv Nat.one.succ.succ.succ.succ Nat.one)))) :=
  And.intro (equivalent_refl one) (And.intro rfl (And.intro rfl rfl))

private theorem congr (x y : FiniteRatio) (h : Equivalent x y) :
    Equivalent (polyEval fibonacci.characteristic x) (polyEval fibonacci.characteristic y) :=
  FiniteRatio.polyEval_congr fibonacci.characteristic h

private theorem congr_neg (x y : FiniteRatio) (h : Equivalent x y) :
    Equivalent (polyEval fibonacci.characteristic x).neg
      (polyEval fibonacci.characteristic y).neg :=
  FiniteRatio.neg_congr (congr x y h)

private theorem at_nonneg {m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.le ((three.mul (m.mul n)).add (Nat.zero.mul (n.mul n)))
      ((m.mul m).add (Nat.one.mul (n.mul n)))) :
    Le zero (polyEval fibonacci.characteristic (natDiv m n)) :=
  RatioInterval.signedQuadratic_nonneg (c := Nat.one) (e := Nat.zero) (t := three) hn h

private theorem at_neg {m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.lt ((m.mul m).add (Nat.one.mul (n.mul n)))
      ((three.mul (m.mul n)).add (Nat.zero.mul (n.mul n)))) :
    Lt (polyEval fibonacci.characteristic (natDiv m n)) zero :=
  RatioInterval.signedQuadratic_neg (c := Nat.one) (e := Nat.zero) (t := three) hn h

private theorem at_pos {m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Nat.lt ((three.mul (m.mul n)).add (Nat.zero.mul (n.mul n)))
      ((m.mul m).add (Nat.one.mul (n.mul n)))) :
    Lt (polyEval fibonacci.characteristic (natDiv m n)).neg zero :=
  FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl zero)
    (equivalent_symm (FiniteRatio.neg_neg _))
    (RatioInterval.signedQuadratic_pos (c := Nat.one) (e := Nat.zero) (t := three) hn h))

private theorem upper_zero : Same (fibonacci.upperEigenvalue Nat.zero)
    (RatioInterval.cell two Nat.one) := And.intro rfl rfl

private theorem lower_zero : Same (fibonacci.lowerEigenvalue Nat.zero)
    (RatioInterval.cell Nat.zero Nat.one) := And.intro rfl rfl

private theorem upper_one : Same (fibonacci.upperEigenvalue Nat.one)
    (RatioInterval.cell five two) :=
  RatioInterval.halve_cell_right congr (a := two) (n := Nat.one) (Nat.zero_lt_succ _) upper_zero
    (at_neg (m := five) (n := two) (Nat.zero_lt_succ _) (Nat.le.intro (k := Nat.zero) rfl))

private theorem upper_two : Same (fibonacci.upperEigenvalue two)
    (RatioInterval.cell ten four) :=
  RatioInterval.halve_cell_left congr (a := five) (n := two) (Nat.zero_lt_succ _) upper_one
    (at_nonneg (m := ten.succ) (n := four) (Nat.zero_lt_succ _) (Nat.le.intro (k := five) rfl))

private theorem upper_three : Same (fibonacci.upperEigenvalue three)
    (RatioInterval.cell (ten.add ten) eight) :=
  RatioInterval.halve_cell_left congr (a := ten) (n := four) (Nat.zero_lt_succ _) upper_two
    (at_nonneg (m := (ten.add ten).succ) (n := eight) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := Nat.one) rfl))

private theorem lower_one : Same (fibonacci.lowerEigenvalue Nat.one)
    (RatioInterval.cell Nat.zero two) :=
  RatioInterval.halve_cell_left congr_neg (a := Nat.zero) (n := Nat.one) (Nat.zero_lt_succ _)
    lower_zero (FiniteRatio.neg_nonneg (at_neg (m := Nat.one) (n := two) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := Nat.zero) rfl)).left)

private theorem lower_two : Same (fibonacci.lowerEigenvalue two)
    (RatioInterval.cell Nat.one four) :=
  RatioInterval.halve_cell_right congr_neg (a := Nat.zero) (n := two) (Nat.zero_lt_succ _)
    lower_one (at_pos (m := Nat.one) (n := four) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := four) rfl))

private theorem lower_three : Same (fibonacci.lowerEigenvalue three)
    (RatioInterval.cell three eight) :=
  RatioInterval.halve_cell_right congr_neg (a := Nat.one) (n := four) (Nat.zero_lt_succ _)
    lower_two (at_pos (m := three) (n := eight) (Nat.zero_lt_succ _)
      (Nat.le.intro (k := Nat.zero) rfl))

/-- For the matrix with rows `(2, 1)` and `(1, 1)` the upper bisection starts with `[2, 3]`,
`[5/2, 3]`, `[5/2, 11/4]` and `[5/2, 21/8]`. -/
theorem fibonacci_upper :
    let U := fibonacci.upperEigenvalue
    let two : Nat := Nat.one.succ
    let three : Nat := two.succ
    let four : Nat := three.succ
    let five : Nat := four.succ
    And (And (Same (U Nat.zero) ⟨natDiv two Nat.one, natDiv three Nat.one⟩)
        (Same (U Nat.one) ⟨natDiv five two, natDiv three Nat.one⟩))
      (And (Same (U two) ⟨natDiv five two, natDiv (five.add five).succ four⟩)
        (Same (U three) ⟨natDiv five two,
          natDiv ((five.add five).add (five.add five)).succ (four.add four)⟩)) :=
  And.intro
    (And.intro upper_zero (RatioInterval.same_trans upper_one (And.intro rfl rfl)))
    (And.intro (RatioInterval.same_trans upper_two (And.intro rfl rfl))
      (RatioInterval.same_trans upper_three (And.intro rfl rfl)))

/-- For the matrix with rows `(2, 1)` and `(1, 1)` the lower bisection starts with `[0, 1]`,
`[0, 1/2]`, `[1/4, 1/2]` and `[3/8, 1/2]`. -/
theorem fibonacci_lower :
    let S := fibonacci.lowerEigenvalue
    let two : Nat := Nat.one.succ
    let three : Nat := two.succ
    let four : Nat := three.succ
    And (And (Same (S Nat.zero) ⟨zero, one⟩) (Same (S Nat.one) ⟨zero, natDiv Nat.one two⟩))
      (And (Same (S two) ⟨natDiv Nat.one four, natDiv Nat.one two⟩)
        (Same (S three) ⟨natDiv three (four.add four), natDiv Nat.one two⟩)) :=
  And.intro
    (And.intro (RatioInterval.same_trans lower_zero (And.intro rfl rfl))
      (RatioInterval.same_trans lower_one (And.intro rfl rfl)))
    (And.intro (RatioInterval.same_trans lower_two (And.intro rfl rfl))
      (RatioInterval.same_trans lower_three (And.intro rfl rfl)))

end Omega.RationalMat2
