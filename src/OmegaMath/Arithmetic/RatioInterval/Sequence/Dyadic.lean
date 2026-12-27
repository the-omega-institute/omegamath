/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.Monotone
public import OmegaMath.Data.FiniteRatio.Dyadic
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Moduli
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Inverse

/-!
Omega original.

Nested sequences of intervals of exact ratios whose width at level `k` is at most `2^-k`. The
class is closed under sums, products and inverses away from zero once the inputs are read at
explicitly shifted levels, and every nested sequence with a modulus enters it by sampling.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- At every level `k` the absolute width is at most `2^-k`. -/
def DyadicRate (I : Nat → RatioInterval) : Prop := ∀ k, Le (I k).width.abs (dyadic k)

/-- An ordered nested sequence of intervals whose width at level `k` is at most `2^-k`. -/
structure IsDyadic (I : Nat → RatioInterval) : Prop where
  ordered : Ordered I
  nested : Nested I
  rate : DyadicRate I

/-- The sequence whose level `k` is level `f k` of the given one. -/
def sample (f : Nat → Nat) (I : Nat → RatioInterval) : Nat → RatioInterval := fun k => I (f k)

/-- A later argument has at least the same value. -/
abbrev Monotone (f : Nat → Nat) : Prop := Arithmetic.Monotone f

/-! ### Sampling -/

/-- Sampling keeps the endpoints in order. -/
theorem ordered_sample {I : Nat → RatioInterval} (h : Ordered I) (f : Nat → Nat) :
    Ordered (sample f I) := fun k => h (f k)

/-- Sampling a nested sequence at levels that never go back gives a nested sequence. -/
theorem nested_sample {I : Nat → RatioInterval} (h : Nested I) {f : Nat → Nat}
    (hf : Monotone f) : Nested (sample f I) := fun k m l => h (f k) (f m) (hf k m l)

/-- A sequence in which every interval contains the next one is nested. -/
theorem nested_of_step {I : Nat → RatioInterval} (h : ∀ k, Inside (I k.succ) (I k)) : Nested I :=
  fun k _ l => Nat.le.rec (motive := fun m _ => Inside (I m) (I k))
    (inside_refl _) (fun {m} _ ih => inside_trans (h m) ih) l

/-- Nested sequences that overlap still overlap after each of them is sampled at arbitrary
levels. -/
theorem overlap_sample {I J : Nat → RatioInterval} (hI : Nested I) (hJ : Nested J)
    (h : Overlap I J) (f g : Nat → Nat) : Overlap (sample f I) (sample g J) := fun k =>
  let p := Nat.max (f k) (g k)
  have a := hI (f k) p (Nat.le_max_left _ _)
  have b := hJ (g k) p (Nat.le_max_right _ _)
  And.intro (FiniteRatio.le_trans a.left (FiniteRatio.le_trans (h p).left b.right))
    (FiniteRatio.le_trans b.left (FiniteRatio.le_trans (h p).right a.right))

/-- The magnitudes of an ordered nested sequence never increase. -/
theorem magnitude_antitone {I : Nat → RatioInterval} (o : Ordered I) (h : Nested I) {k m : Nat}
    (l : Nat.le k m) : Le (I m).magnitude (I k).magnitude :=
  magnitude_le_of_inside (o m) (h k m l)

/-! ### Rates and moduli -/

/-- The interval `[0, 2^-k]` at level `k`. -/
def shrinking : Nat → RatioInterval := fun k => ⟨zero, dyadic k⟩

private theorem width_shrinking (k : Nat) : Equivalent (shrinking k).width (dyadic k) :=
  FiniteRatio.sub_zero (dyadic k)

private theorem abs_width_shrinking (k : Nat) :
    Equivalent (shrinking k).width.abs (dyadic k) :=
  equivalent_trans (FiniteRatio.abs_congr (width_shrinking k))
    (FiniteRatio.abs_of_nonneg (FiniteRatio.dyadic_pos k).left)

/-- The intervals `[0, 2^-k]` are ordered, nested and at the dyadic rate. -/
theorem isDyadic_shrinking : IsDyadic shrinking :=
  IsDyadic.mk (fun k => (FiniteRatio.dyadic_pos k).left)
    (fun _ _ l => And.intro (FiniteRatio.le_refl zero) (FiniteRatio.dyadic_le_iff.mpr l))
    (fun k => FiniteRatio.le_of_equivalent (abs_width_shrinking k))

/-- A level function is a modulus of every sequence at the dyadic rate exactly when its level for
each positive `ε` satisfies `2^-level ≤ ε`. -/
theorem modulus_of_dyadicRate_iff {μ : FiniteRatio → Nat} :
    Iff (∀ I, DyadicRate I → Modulus μ I) (∀ ε, Lt zero ε → Le (dyadic (μ ε)) ε) :=
  Iff.intro
    (fun h ε hε => FiniteRatio.le_congr (abs_width_shrinking (μ ε)) (equivalent_refl ε)
      (h shrinking isDyadic_shrinking.rate ε hε (μ ε) (Nat.le_refl _)))
    (fun h _ hI ε hε k hk => FiniteRatio.le_trans (hI k)
      (FiniteRatio.le_trans (FiniteRatio.dyadic_le_iff.mpr hk) (h ε hε)))

/-- A sequence at the dyadic rate has the modulus that sends a fraction with denominator `d + 1`
to the level `d`. -/
theorem modulus_of_dyadicRate {I : Nat → RatioInterval} (h : DyadicRate I) :
    Modulus (fun ε => ε.denPred) I :=
  modulus_of_dyadicRate_iff.mpr (fun _ hε => FiniteRatio.dyadic_le_of_pos hε) I h

/-- Sampling at or beyond the levels that a modulus assigns to `2^-k` gives the dyadic rate. -/
theorem dyadicRate_sample {I : Nat → RatioInterval} {μ : FiniteRatio → Nat} (h : Modulus μ I)
    {f : Nat → Nat} (hf : ∀ k, Nat.le (μ (dyadic k)) (f k)) : DyadicRate (sample f I) :=
  fun k => h (dyadic k) (FiniteRatio.dyadic_pos k) (f k) (hf k)

/-- The greatest of the numbers `j` and `μ (2^-j)` for `j ≤ k`. -/
def sampleLevel (μ : FiniteRatio → Nat) (k : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) (μ (dyadic Nat.zero))
    (fun j level => Nat.max level (Nat.max j.succ (μ (dyadic j.succ)))) k

/-- The sampling level at `k` is at least `k` and at least the modulus at `2^-k`. -/
theorem le_sampleLevel (μ : FiniteRatio → Nat) (k : Nat) :
    And (Nat.le k (sampleLevel μ k)) (Nat.le (μ (dyadic k)) (sampleLevel μ k)) :=
  Nat.rec (motive := fun k => And (Nat.le k (sampleLevel μ k))
      (Nat.le (μ (dyadic k)) (sampleLevel μ k)))
    (And.intro (Nat.zero_le _) (Nat.le_refl _))
    (fun k _ => And.intro
      (Nat.le_trans (Nat.le_max_left k.succ (μ (dyadic k.succ))) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right k.succ (μ (dyadic k.succ))) (Nat.le_max_right _ _))) k

/-- A function that never decreases in one step is monotone. -/
theorem monotone_of_step {f : Nat → Nat} (h : ∀ k, Nat.le (f k) (f k.succ)) : Monotone f :=
  Arithmetic.monotone_of_step h

/-- The sampling levels never decrease. -/
theorem sampleLevel_monotone (μ : FiniteRatio → Nat) : Monotone (sampleLevel μ) :=
  monotone_of_step (fun _ => Nat.le_max_left _ _)

/-- An ordered nested sequence sampled at levels that never go back is ordered, nested and at the
dyadic rate as soon as the sampled interval at `k` has width at most `2^-k`. -/
theorem isDyadic_sample_of_levels {I : Nat → RatioInterval} {f : Nat → Nat} (o : Ordered I)
    (n : Nested I) (hf : Monotone f) (h : ∀ k, Le (I (f k)).width.abs (dyadic k)) :
    IsDyadic (sample f I) :=
  IsDyadic.mk (ordered_sample o f) (nested_sample n hf) h

/-- The absolute widths of an ordered nested sequence never increase. -/
theorem abs_width_antitone {I : Nat → RatioInterval} (o : Ordered I) (n : Nested I) {k m : Nat}
    (l : Nat.le k m) : Le (I m).width.abs (I k).width.abs :=
  FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent
      (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr (o m))))
    (FiniteRatio.le_trans (FiniteRatio.add_le_add (n k m l).right
      (FiniteRatio.neg_le_neg (n k m l).left)) (FiniteRatio.le_abs_self _))

/-- If level `f k` of an ordered nested sequence has width at most `2^-k` for every `k`, then the
sequence read at the greatest of `f 0, …, f k` is ordered, nested and at the dyadic rate. Nothing
is assumed about later levels or about the order of the chosen levels. -/
theorem isDyadic_sample_runningMax {I : Nat → RatioInterval} {f : Nat → Nat} (o : Ordered I)
    (n : Nested I) (h : ∀ k, Le (I (f k)).width.abs (dyadic k)) :
    IsDyadic (sample (Arithmetic.runningMax f) I) :=
  isDyadic_sample_of_levels o n (Arithmetic.runningMax_monotone f)
    (fun k => FiniteRatio.le_trans (abs_width_antitone o n (Arithmetic.le_runningMax f k)) (h k))

/-- Being ordered, nested and at the dyadic rate depends only on the values of the endpoints. -/
theorem isDyadic_congr {I J : Nat → RatioInterval} (e : Same I J) (h : IsDyadic I) : IsDyadic J :=
  IsDyadic.mk (fun k => ordered_congr (e k) (h.ordered k))
    (fun k m l => inside_congr (e m) (e k) (h.nested k m l))
    (fun k => FiniteRatio.le_congr
      (FiniteRatio.abs_congr (rationalRingLaws.sub_congr (e k).right (e k).left))
      (equivalent_refl _) (h.rate k))

/-- Every ordered nested sequence with a modulus `μ` reaches the dyadic rate when level `k` is read
at the greatest of `j` and `μ (2^-j)` for `j ≤ k`. -/
theorem isDyadic_sample_of_modulus {I : Nat → RatioInterval} {μ : FiniteRatio → Nat} (o : Ordered I)
    (n : Nested I) (h : Modulus μ I) : IsDyadic (sample (sampleLevel μ) I) :=
  isDyadic_sample_of_levels o n (sampleLevel_monotone μ)
    (dyadicRate_sample h (fun k => (le_sampleLevel μ k).right))

/-- Reading a sequence at the dyadic rate at later levels keeps it ordered, nested and at the dyadic
rate. -/
theorem isDyadic_sample {I : Nat → RatioInterval} (h : IsDyadic I) {f : Nat → Nat}
    (hf : Monotone f) (l : ∀ k, Nat.le k (f k)) : IsDyadic (sample f I) :=
  IsDyadic.mk (ordered_sample h.ordered f) (nested_sample h.nested hf)
    (fun k => FiniteRatio.le_trans (h.rate (f k)) (FiniteRatio.dyadic_le_iff.mpr (l k)))

/-! ### Constants and negatives -/

/-- A constant sequence `[c, c]` is ordered, nested and at the dyadic rate. -/
theorem isDyadic_const (c : FiniteRatio) : IsDyadic (const c) :=
  IsDyadic.mk (fun _ => FiniteRatio.le_refl c)
    (fun _ _ _ => And.intro (FiniteRatio.le_refl c) (FiniteRatio.le_refl c))
    (fun k => FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_self c))
      (FiniteRatio.dyadic_pos k).left)

/-- Reflection keeps a sequence ordered, nested and at the dyadic rate, without shifting levels. -/
theorem isDyadic_neg {I : Nat → RatioInterval} (h : IsDyadic I) : IsDyadic (neg I) :=
  IsDyadic.mk (fun k => (ordered_neg_iff (I k)).mpr (h.ordered k))
    (fun k m l => inside_neg_iff.mpr (h.nested k m l))
    (fun k => FiniteRatio.le_congr
      (equivalent_symm (FiniteRatio.abs_congr (width_neg (I k)))) (equivalent_refl _) (h.rate k))

/-! ### Sums -/

/-- The levels `k + n`. -/
def shift (n : Nat) : Nat → Nat := fun k => k.add n

/-- Shifted levels never go back. -/
theorem shift_monotone (n : Nat) : Monotone (shift n) := fun _ _ l => Nat.add_le_add_right l n

/-- For two sequences at the dyadic rate, the sum of their levels `k + 1` has width at most
`2^-k`. -/
theorem dyadicRate_add {I J : Nat → RatioInterval} (hI : DyadicRate I) (hJ : DyadicRate J) :
    DyadicRate (add (sample (shift Nat.one) I) (sample (shift Nat.one) J)) := fun k =>
  FiniteRatio.le_trans (abs_width_add_le (I k.succ) (J k.succ))
    (FiniteRatio.le_trans (FiniteRatio.add_le_add (hI k.succ) (hJ k.succ))
      (FiniteRatio.le_of_equivalent (FiniteRatio.dyadic_add_self k)))

/-- The sum of two ordered nested sequences at the dyadic rate, read one level later, is again
ordered, nested and at the dyadic rate. -/
theorem isDyadic_add {I J : Nat → RatioInterval} (hI : IsDyadic I) (hJ : IsDyadic J) :
    IsDyadic (add (sample (shift Nat.one) I) (sample (shift Nat.one) J)) :=
  IsDyadic.mk (fun k => ordered_add (hI.ordered k.succ) (hJ.ordered k.succ))
    (fun k m l => inside_add (hI.nested k.succ m.succ (Nat.succ_le_succ l))
      (hJ.nested k.succ m.succ (Nat.succ_le_succ l)))
    (dyadicRate_add hI.rate hJ.rate)

/-- The shift by one level cannot be dropped for sums: `[0, 2^-k]` added to itself level by level
is too wide at every level. -/
theorem add_shrinking_too_wide (k : Nat) :
    Lt (dyadic k) (add shrinking shrinking k).width.abs :=
  let d := dyadic k
  have value : Equivalent (add shrinking shrinking k).width.abs (d.add d) :=
    equivalent_trans (FiniteRatio.abs_congr (equivalent_trans
        (width_add (shrinking k) (shrinking k))
        (FiniteRatio.add_congr (width_shrinking k) (width_shrinking k))))
      (FiniteRatio.abs_of_nonneg (FiniteRatio.le_trans (FiniteRatio.dyadic_pos k).left
        (FiniteRatio.lt_add_of_pos (FiniteRatio.dyadic_pos k) d).left))
  FiniteRatio.lt_congr (equivalent_refl d) (equivalent_symm value)
    (FiniteRatio.lt_add_of_pos (FiniteRatio.dyadic_pos k) d)

/-! ### Products -/

private theorem weighted_le {A w : FiniteRatio} {s k : Nat} (nn : Le zero w)
    (hA : Le A (twoPow s)) (hw : Le w (dyadic (k.add s.succ))) :
    Le (A.mul w) (dyadic k.succ) :=
  FiniteRatio.le_trans (FiniteRatio.mul_le_mul hA hw nn (FiniteRatio.twoPow_pos s).left)
    (Eq.subst (motive := fun n => Le ((twoPow s).mul (dyadic n)) (dyadic k.succ))
      (Nat.succ_add k s)
      (FiniteRatio.le_of_equivalent (FiniteRatio.twoPow_mul_dyadic s k.succ)))

/-- If the sampled magnitudes of `I` and `J` are at most `2^s` and `2^t`, the product of level
`k + t + 1` of `I` with level `k + s + 1` of `J` has width at most `2^-k`. -/
theorem dyadicRate_mul {I J : Nat → RatioInterval} {s t : Nat} (hI : DyadicRate I)
    (hJ : DyadicRate J) (hs : ∀ k : Nat, Le (I (k.add t.succ)).magnitude (twoPow s))
    (ht : ∀ k : Nat, Le (J (k.add s.succ)).magnitude (twoPow t)) :
    DyadicRate (mul (sample (shift t.succ) I) (sample (shift s.succ) J)) := fun k =>
  FiniteRatio.le_trans (abs_width_mul_le (I (k.add t.succ)) (J (k.add s.succ)))
    (FiniteRatio.le_trans
      (FiniteRatio.add_le_add
        (weighted_le (FiniteRatio.abs_nonneg _) (hs k) (hJ (k.add s.succ)))
        (weighted_le (FiniteRatio.abs_nonneg _) (ht k) (hI (k.add t.succ))))
      (FiniteRatio.le_of_equivalent (FiniteRatio.dyadic_add_self k)))

/-- Let the magnitude of `I` be at most `2^s` at level `t + 1`, and that of `J` at most `2^t` at
level `s + 1`. Then level `k + t + 1` of `I` times level `k + s + 1` of `J` is ordered, nested and
at the dyadic rate. -/
theorem isDyadic_mul {I J : Nat → RatioInterval} {s t : Nat} (hI : IsDyadic I)
    (hJ : IsDyadic J) (hs : Le (I t.succ).magnitude (twoPow s))
    (ht : Le (J s.succ).magnitude (twoPow t)) :
    IsDyadic (mul (sample (shift t.succ) I) (sample (shift s.succ) J)) :=
  IsDyadic.mk (fun _ => ordered_mul _ _)
    (fun _ _ l => mul_inside (hI.ordered _) (hJ.ordered _)
      (hI.nested _ _ (Nat.add_le_add_right l t.succ))
      (hJ.nested _ _ (Nat.add_le_add_right l s.succ)))
    (dyadicRate_mul hI.rate hJ.rate
      (fun k => FiniteRatio.le_trans
        (magnitude_antitone hI.ordered hI.nested (Nat.le_add_left t.succ k)) hs)
      (fun k => FiniteRatio.le_trans
        (magnitude_antitone hJ.ordered hJ.nested (Nat.le_add_left s.succ k)) ht))

/-- The sequence `[1/2, 1], [1/2, 1], [1, 1], [1, 1], …`. -/
private def late (k : Nat) : RatioInterval :=
  Nat.rec (motive := fun _ => RatioInterval) ⟨dyadic Nat.one, one⟩
    (fun j _ => Nat.rec (motive := fun _ => RatioInterval) ⟨dyadic Nat.one, one⟩
      (fun _ _ => point one) j) k

private theorem isDyadic_late : IsDyadic late :=
  have half : Le (dyadic Nat.one) one := FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le Nat.one)
  have refl : ∀ I, Inside I I := fun _ =>
    And.intro (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)
  have small : Le (late Nat.one).width.abs (dyadic Nat.one) :=
    FiniteRatio.le_of_equivalent (equivalent_trans
      (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr half)) rfl)
  IsDyadic.mk
    (fun k => Nat.rec (motive := fun k => RatioInterval.Ordered (late k)) half
      (fun j _ => Nat.rec (motive := fun j => RatioInterval.Ordered (late j.succ)) half
        (fun _ _ => FiniteRatio.le_refl one) j) k)
    (nested_of_step (fun k => Nat.rec (motive := fun k => Inside (late k.succ) (late k)) (refl _)
      (fun j _ => Nat.rec (motive := fun j => Inside (late j.succ.succ) (late j.succ))
        (And.intro half (FiniteRatio.le_refl one)) (fun _ _ => refl _) j) k))
    (fun k => Nat.rec (motive := fun k => Le (late k).width.abs (dyadic k))
      (FiniteRatio.le_trans small half)
      (fun j _ => Nat.rec (motive := fun j => Le (late j.succ).width.abs (dyadic j.succ)) small
        (fun n _ => (isDyadic_const one).rate n.succ.succ) j) k)

/-- The extra shift by one level cannot be dropped for products: two sequences at the dyadic rate
with all magnitudes at most one can have a level by level product that is not at that rate. -/
theorem mul_needs_shift : Exists (fun I : Nat → RatioInterval =>
    And (IsDyadic I) (And (∀ k, Le (I k).magnitude (twoPow Nat.zero))
      (Not (DyadicRate (mul I I))))) :=
  have half : Le (dyadic Nat.one) one := FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le Nat.one)
  Exists.intro late (And.intro isDyadic_late (And.intro
    (fun k => FiniteRatio.le_trans
      (magnitude_antitone isDyadic_late.ordered isDyadic_late.nested (Nat.zero_le k))
      (FiniteRatio.max_le
        (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent
            (FiniteRatio.abs_of_nonneg (FiniteRatio.dyadic_pos Nat.one).left)) half)
        (FiniteRatio.le_of_equivalent (FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one))))
    (fun h =>
      let I := late Nat.one
      let three := Nat.one.succ.succ
      have low : Le (I.mul I).lower (natDiv Nat.one three.succ) :=
        (mul_lower_le_corners I I).left.left
      have high : Le one (I.mul I).upper := (corners_le_mul_upper I I).right.right
      have wide : Le (natDiv three three.succ) (I.mul I).width :=
        FiniteRatio.le_trans (y := one.sub (natDiv Nat.one three.succ))
          (FiniteRatio.le_of_equivalent rfl)
          (FiniteRatio.add_le_add high (FiniteRatio.neg_le_neg low))
      Arithmetic.lt_irrefl three.succ (Nat.le_of_succ_le
        ((FiniteRatio.natDiv_le_iff (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).mp
          (FiniteRatio.le_trans wide
            (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (h Nat.one))))))))

/-- An exponent `s` read off the first interval, for which `2^s` bounds its magnitude. -/
def magnitudeLevel (I : Nat → RatioInterval) : Nat := (I Nat.zero).magnitude.num.natAbs

/-- Every interval of an ordered nested sequence has magnitude at most two to the exponent read
off its first interval. -/
theorem magnitude_le_magnitudeLevel {I : Nat → RatioInterval} (o : Ordered I) (n : Nested I)
    (k : Nat) : Le (I k).magnitude (twoPow (magnitudeLevel I)) :=
  FiniteRatio.le_trans (magnitude_antitone o n (Nat.zero_le k))
    (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.abs_le_twoPow _))

/-- Any two ordered nested sequences at the dyadic rate have such a product at levels computed from
their first intervals. -/
theorem isDyadic_mul_magnitudeLevel {I J : Nat → RatioInterval} (hI : IsDyadic I)
    (hJ : IsDyadic J) :
    IsDyadic (mul (sample (shift (magnitudeLevel J).succ) I)
      (sample (shift (magnitudeLevel I).succ) J)) :=
  isDyadic_mul hI hJ (magnitude_le_magnitudeLevel hI.ordered hI.nested _)
    (magnitude_le_magnitudeLevel hJ.ordered hJ.nested _)

/-! ### Inverses -/

/-- The levels `max N (k + 2 t)`. -/
def inverseLevel (N t : Nat) : Nat → Nat := fun k => Nat.max N (k.add (t.add t))

/-- The levels at which a sequence is read for its inverse never go back. -/
theorem inverseLevel_monotone (N t : Nat) : Monotone (inverseLevel N t) := fun _ _ l =>
  Nat.max_le.mpr (And.intro (Nat.le_max_left _ _)
    (Nat.le_trans (Nat.add_le_add_right l (t.add t)) (Nat.le_max_right _ _)))

/-- If both endpoints have absolute value at least `2^-t` from level `N` on, the inverse of level
`max N (k + 2 t)` has width at most `2^-k`. The endpoints may have different signs. -/
theorem dyadicRate_inv {I : Nat → RatioInterval} (hI : DyadicRate I) {N t : Nat}
    (hN : ∀ m, Nat.le N m → And (Le (dyadic t) (I m).lower.abs) (Le (dyadic t) (I m).upper.abs)) :
    DyadicRate (inv (sample (inverseLevel N t) I)) := fun k =>
  let δ := dyadic t
  let m := inverseLevel N t k
  have hδ := FiniteRatio.dyadic_pos t
  have far := hN m (Nat.le_max_left _ _)
  have goal : Equivalent (dyadic (k.add (t.add t))) ((δ.mul δ).mul (dyadic k)) :=
    equivalent_symm (equivalent_trans (FiniteRatio.mul_comm (δ.mul δ) (dyadic k))
      (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.dyadic_mul t t))
        (FiniteRatio.dyadic_mul k (t.add t))))
  FiniteRatio.le_of_mul_le_mul_left (FiniteRatio.mul_pos hδ hδ)
    (FiniteRatio.le_trans (abs_width_inv_le (I := I m) hδ far.left far.right)
      (FiniteRatio.le_trans (hI m)
        (FiniteRatio.le_congr (equivalent_refl _) goal
          (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right _ _)))))

/-- An interval inside one that lies at distance at least `δ` on one side of zero avoids zero,
and its endpoints keep that distance. -/
private theorem far_of_inside {I J : RatioInterval} {δ : FiniteRatio} (hδ : Lt zero δ)
    (o : RatioInterval.Ordered I) (h : Inside I J)
    (far : Or (Le δ J.lower) (Le J.upper δ.neg)) :
    And (RatioInterval.AvoidsZero I) (And (Le δ I.lower.abs) (Le δ I.upper.abs)) :=
  far.elim
    (fun g =>
      have l : Le δ I.lower := FiniteRatio.le_trans g h.left
      have u : Le δ I.upper := FiniteRatio.le_trans l o
      And.intro (Or.inl (And.intro (FiniteRatio.lt_of_lt_of_le hδ l)
          (FiniteRatio.lt_of_lt_of_le hδ u)))
        (And.intro (FiniteRatio.le_trans l (FiniteRatio.le_abs_self _))
          (FiniteRatio.le_trans u (FiniteRatio.le_abs_self _))))
    (fun g =>
      have u : Le I.upper δ.neg := FiniteRatio.le_trans h.right g
      have l : Le I.lower δ.neg := FiniteRatio.le_trans o u
      have below : ∀ {x}, Le x δ.neg → And (Lt x zero) (Le δ x.abs) := fun {x} e =>
        have p : Le δ x.neg := FiniteRatio.le_congr (FiniteRatio.neg_neg δ) (equivalent_refl _)
          (FiniteRatio.neg_le_neg e)
        And.intro (FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_of_lt_of_le hδ p))
          (FiniteRatio.le_trans p (FiniteRatio.neg_le_abs x))
      And.intro (Or.inr (And.intro (below l).left (below u).left))
        (And.intro (below l).right (below u).right))

/-- If level `N` lies at distance at least `2^-t` on one side of zero, the inverse of level
`max N (k + 2 t)` avoids zero, and is ordered, nested and at the dyadic rate. -/
theorem isDyadic_inv {I : Nat → RatioInterval} (hI : IsDyadic I) {N t : Nat}
    (far : Or (Le (dyadic t) (I N).lower) (Le (I N).upper (dyadic t).neg)) :
    And (AvoidsZero (inv (sample (inverseLevel N t) I)))
      (IsDyadic (inv (sample (inverseLevel N t) I))) :=
  have later : ∀ m, Nat.le N m → And (RatioInterval.AvoidsZero (I m))
      (And (Le (dyadic t) (I m).lower.abs) (Le (dyadic t) (I m).upper.abs)) := fun m hm =>
    far_of_inside (FiniteRatio.dyadic_pos t) (hI.ordered m) (hI.nested N m hm) far
  have away : ∀ k, RatioInterval.AvoidsZero (I (inverseLevel N t k)) := fun _ =>
    (later _ (Nat.le_max_left _ _)).left
  And.intro (fun k => (RatioInterval.avoids_inv_iff _).mpr (away k))
    (IsDyadic.mk (fun k => (ordered_inv_iff (away k)).mpr (hI.ordered _))
      (fun k m l => (inside_inv_iff (away m) (away k)).mpr
        (hI.nested _ _ (inverseLevel_monotone N t k m l)))
      (dyadicRate_inv hI.rate (fun m hm => (later m hm).right)))

/-- An exponent `t` read off the denominators of an interval, for which `2^-t` bounds the
distance of the endpoints from zero when both have the same sign. -/
def gapLevel (I : RatioInterval) : Nat := Nat.max I.lower.denPred I.upper.denPred

/-- An interval that avoids zero lies at distance at least `2^-t` on one side of zero, for the
exponent `t` read off its denominators. -/
theorem far_of_avoidsZero {I : RatioInterval} (h : RatioInterval.AvoidsZero I) :
    Or (Le (dyadic (gapLevel I)) I.lower) (Le I.upper (dyadic (gapLevel I)).neg) :=
  h.elim
    (fun p => Or.inl (FiniteRatio.le_trans
      (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_left _ _)) (FiniteRatio.dyadic_le_of_pos p.left)))
    (fun n => Or.inr (FiniteRatio.le_congr (FiniteRatio.neg_neg _) (equivalent_refl _)
      (FiniteRatio.neg_le_neg (FiniteRatio.le_trans
        (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right _ _))
        (FiniteRatio.dyadic_le_of_pos (FiniteRatio.neg_pos_of_neg n.right))))))

/-- A sequence at the dyadic rate with one level `N` that avoids zero has an inverse at levels
computed from that interval. -/
theorem isDyadic_inv_gapLevel {I : Nat → RatioInterval} (hI : IsDyadic I) {N : Nat}
    (h : RatioInterval.AvoidsZero (I N)) :
    And (AvoidsZero (inv (sample (inverseLevel N (gapLevel (I N))) I)))
      (IsDyadic (inv (sample (inverseLevel N (gapLevel (I N))) I))) :=
  isDyadic_inv hI (far_of_avoidsZero h)

end Omega.RatioInterval.Sequence
