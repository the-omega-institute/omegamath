/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Extension
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Overlap

/-!
Omega original.

For `a ≤ b` with `[a, b]` in the domain of a monotone interval map, the integral enclosures
are nested. If the values on the pieces have width at most `w`, the enclosure has width at most
`(b - a) w`. A modulus for the map lets us sample levels of width at most `2 ^ -k`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3)
open FiniteRatio (Le Lt Equivalent zero one dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point sum)
open RatioInterval (inside_trans inside_of_same same_symm same_trans same_refl)
open RatioInterval.Sequence (IsDyadic Nested sample shift sampleLevel)
open RatioPolynomial (ratios ratiosLaws)

variable {D : RatioInterval}

/-! ### Refinement -/

/-- The sum of `m` copies of `d J` is `(m d) J`. -/
private theorem sum_copies {d : FiniteRatio} (hd : Le zero d) {J : RatioInterval} (o : Ordered J)
    (m : Nat) :
    Same (sum (fun _ => (point d).mul J) m) ((point (ratios.nsmul m d)).mul J) :=
  Nat.rec (motive := fun m =>
      Same (sum (fun _ => (point d).mul J) m) ((point (ratios.nsmul m d)).mul J))
    (same_symm (RatioInterval.zero_mul J))
    (fun m ih => same_trans (RatioInterval.add_congr ih (same_refl _))
      (same_symm (RatioInterval.add_point_mul (nsmul_nonneg m hd) hd o))) m

/-- Interval sums depend only on the values of the start and of the length. -/
theorem pieces_congr (F : IntervalMap D) {a a' ℓ ℓ' : FiniteRatio} (ha : Equivalent a a')
    (hℓ : Equivalent ℓ ℓ') (nonneg : Le zero ℓ) (N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D) :
    Same (pieces F.toFun a ℓ N) (pieces F.toFun a' ℓ' N) :=
  RatioInterval.sum_congr N (fun i l => RatioInterval.mul_congr (And.intro hℓ hℓ)
    (F.congr (ordered_cell nonneg i) (hD i l)
      (And.intro (node_congr ha hℓ i) (node_congr ha hℓ i.succ))))

/-- The interval sum over `M + N` pieces is the sum over the first `M` pieces plus the sum over the
`N` pieces that start where these end. -/
theorem pieces_append (F : IntervalMap D) {a ℓ : FiniteRatio} (nonneg : Le zero ℓ) (M N : Nat)
    (hD : ∀ i, Nat.lt i (M.add N) → Inside (cell a ℓ i) D) :
    Same (pieces F.toFun a ℓ (M.add N))
      ((pieces F.toFun a ℓ M).add (pieces F.toFun (node a ℓ M) ℓ N)) :=
  same_trans (RatioInterval.sum_append _ M N)
    (RatioInterval.add_congr (same_refl _) (RatioInterval.sum_congr N (fun i l =>
      RatioInterval.mul_congr (same_refl _)
        (F.congr (ordered_cell nonneg (M.add i)) (hD _ (Nat.add_lt_add_left l M))
          (And.intro (node_add a ℓ M i) (node_add a ℓ M i.succ))))))

/-- Cutting every piece into `m` equal parts makes the interval sum smaller: for `ℓ = m d` with
`d ≥ 0`, the sum over the `m N` parts lies inside the sum over the `N` pieces. The number `m` may be
zero. -/
theorem pieces_refine (F : IntervalMap D) {a ℓ d : FiniteRatio} {m : Nat} (hd : Le zero d)
    (h : Equivalent ℓ (ratios.nsmul m d)) (N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D) :
    Inside (pieces F.toFun a d (m.mul N)) (pieces F.toFun a ℓ N) :=
  have hℓ : Le zero ℓ :=
    FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm h) (nsmul_nonneg m hd)
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      Inside (pieces F.toFun a d (m.mul N)) (pieces F.toFun a ℓ N))
    (fun _ => RatioInterval.inside_refl _)
    (fun N ih hD =>
      let K := cell a ℓ N
      have hK : Inside K D := hD N (Nat.lt_succ_self N)
      have oK : Ordered K := ordered_cell hℓ N
      have part (j : Nat) (l : Nat.lt j m) : Inside (cell a d ((m.mul N).add j)) K :=
        And.intro
          (FiniteRatio.le_congr (node_mul h N) (equivalent_refl _)
            (node_le hd (Nat.le_add_right (m.mul N) j)))
          (FiniteRatio.le_congr (equivalent_refl _) (node_mul h N.succ)
            (node_le hd (Nat.add_le_add_left l (m.mul N))))
      have last : Inside (sum (fun j => (point d).mul (F.toFun (cell a d ((m.mul N).add j)))) m)
          ((point ℓ).mul (F.toFun K)) :=
        inside_trans
          (RatioInterval.sum_inside m (fun j l => RatioInterval.mul_inside (FiniteRatio.le_refl d)
            (F.ordered _ (ordered_cell hd _) (inside_trans (part j l) hK))
            (RatioInterval.inside_refl _) (F.inside _ K (ordered_cell hd _) (part j l) hK)))
          (inside_of_same (same_trans (sum_copies hd (F.ordered K oK hK) m)
            (RatioInterval.mul_congr (And.intro (equivalent_symm h) (equivalent_symm h))
              (same_refl _))))
      inside_trans (inside_of_same (RatioInterval.sum_append _ (m.mul N) m))
        (RatioInterval.inside_add (ih (fun i l => hD i (Nat.le_succ_of_le l))) last)) N hD

/-- The enclosures of the integral of a monotone interval map from `a` to `b` are nested. -/
theorem nested_enclosure (F : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : Nested (enclosure F.toFun a b) :=
  RatioInterval.Sequence.nested_of_step (fun n =>
    Eq.subst (motive := fun N => Inside (pieces F.toFun a (pieceLength a b n.succ) N)
        (enclosure F.toFun a b n)) (Nat.mul_comm Nat.one.succ (Nat.one.succ.pow n))
      (pieces_refine F (pieceLength_nonneg hab n.succ) (pieceLength_succ a b n) _
        (fun _ l => inside_trans (cell_pieceLength_inside hab n l) hD)))

/-! ### Widths -/

/-- If the values on the pieces have width at most `w`, the width of the interval sum is at most the
total length times `w`. -/
theorem width_pieces_le (F : IntervalMap D) {a ℓ w : FiniteRatio} (hℓ : Le zero ℓ) (N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D)
    (hw : ∀ i, Nat.lt i N → Le (F.toFun (cell a ℓ i)).width w) :
    Le (pieces F.toFun a ℓ N).width ((ratios.nsmul N ℓ).mul w) :=
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      (∀ i, Nat.lt i N → Le (F.toFun (cell a ℓ i)).width w) →
      Le (pieces F.toFun a ℓ N).width ((ratios.nsmul N ℓ).mul w))
    (fun _ _ => FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.sub_self zero)
      (equivalent_symm (FiniteRatio.zero_mul w))))
    (fun N ih hD hw =>
      have now := Nat.lt_succ_self N
      FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_add _ _))
        (equivalent_symm (rationalRingLaws.add_mul _ _ w))
        (FiniteRatio.add_le_add
          (ih (fun i l => hD i (Nat.le_succ_of_le l)) (fun i l => hw i (Nat.le_succ_of_le l)))
          (FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_point_mul hℓ
              (F.ordered _ (ordered_cell hℓ N) (hD N now)))) (equivalent_refl _)
            (FiniteRatio.mul_le_mul_of_nonneg_left hℓ (hw N now))))) N hD hw

/-- If the values on the pieces have width at least `w`, the width of the interval sum is at least
the total length times `w`. -/
theorem le_width_pieces (F : IntervalMap D) {a ℓ w : FiniteRatio} (hℓ : Le zero ℓ) (N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D)
    (hw : ∀ i, Nat.lt i N → Le w (F.toFun (cell a ℓ i)).width) :
    Le ((ratios.nsmul N ℓ).mul w) (pieces F.toFun a ℓ N).width :=
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      (∀ i, Nat.lt i N → Le w (F.toFun (cell a ℓ i)).width) →
      Le ((ratios.nsmul N ℓ).mul w) (pieces F.toFun a ℓ N).width)
    (fun _ _ => FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.zero_mul w)
      (equivalent_symm (FiniteRatio.sub_self zero))))
    (fun N ih hD hw =>
      have now := Nat.lt_succ_self N
      FiniteRatio.le_congr (equivalent_symm (rationalRingLaws.add_mul _ _ w))
        (equivalent_symm (RatioInterval.width_add _ _))
        (FiniteRatio.add_le_add
          (ih (fun i l => hD i (Nat.le_succ_of_le l)) (fun i l => hw i (Nat.le_succ_of_le l)))
          (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm
              (RatioInterval.width_point_mul hℓ (F.ordered _ (ordered_cell hℓ N) (hD N now))))
            (FiniteRatio.mul_le_mul_of_nonneg_left hℓ (hw N now))))) N hD hw

private theorem width_eq_abs (F : RatioInterval → RatioInterval) (a b : FiniteRatio) (n : Nat) :
    Equivalent (enclosure F a b n).width.abs (enclosure F a b n).width :=
  FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr (ordered_enclosure F a b n))

/-- If the values on the pieces of level `n` have width at most `w`, the level-`n` enclosure of the
integral from `a` to `b` has width at most `(b - a) w`. -/
theorem abs_width_enclosure_le (F : IntervalMap D) {a b w : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (n : Nat) (hw : ∀ i, Nat.lt i (Nat.one.succ.pow n) →
      Le (F.toFun (cell a (pieceLength a b n) i)).width w) :
    Le (enclosure F.toFun a b n).width.abs ((b.sub a).mul w) :=
  FiniteRatio.le_congr (equivalent_symm (width_eq_abs F.toFun a b n))
    (FiniteRatio.mul_congr (nsmul_twoPow (b.sub a) n) (equivalent_refl w))
    (width_pieces_le F (pieceLength_nonneg hab n) _
      (fun _ l => inside_trans (cell_pieceLength_inside hab n l) hD) hw)

private theorem factor_form (M x d : FiniteRatio) :
    Equivalent (x.mul (M.mul (x.mul d))) ((M.mul (x.mul x)).mul d) :=
  prove rationalRing rationalRingLaws (.cons M (.cons x (.cons d (Variables.nil rationalRing))))
    (.mul e1 (.mul e0 (.mul e1 e2))) (.mul (.mul e0 (.mul e1 e1)) e2) rfl

/-- If every value is at most `M` times as wide as the input, the level-`n` enclosure of the
integral from `a` to `b` has width at most `M (b - a)² / 2 ^ n`. -/
theorem abs_width_enclosure_le_factor (F : IntervalMap D) {a b M : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (hM : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) (n : Nat) :
    Le (enclosure F.toFun a b n).width.abs
      ((M.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)) :=
  FiniteRatio.le_congr (equivalent_refl _) (factor_form M (b.sub a) (dyadic n))
    (abs_width_enclosure_le F hab hD n (fun i l => FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.mul_congr (equivalent_refl M) (width_cell a (pieceLength a b n) i))
      (hM _ (ordered_cell (pieceLength_nonneg hab n) i)
        (inside_trans (cell_pieceLength_inside hab n l) hD))))

/-- If every value is exactly `M` times as wide as the input, the level-`n` enclosure of the
integral from `a` to `b` has width exactly `M (b - a)² / 2 ^ n`. -/
theorem abs_width_enclosure_eq_factor (F : IntervalMap D) {a b M : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (hM : ∀ I, Ordered I → Inside I D → Equivalent (F.toFun I).width (M.mul I.width)) (n : Nat) :
    Equivalent (enclosure F.toFun a b n).width.abs
      ((M.mul ((b.sub a).mul (b.sub a))).mul (dyadic n)) :=
  have hℓ := pieceLength_nonneg hab n
  have inD := fun i (l : Nat.lt i (Nat.one.succ.pow n)) =>
    inside_trans (cell_pieceLength_inside hab n l) hD
  FiniteRatio.le_antisymm
    (abs_width_enclosure_le_factor F hab hD
      (fun I o i => FiniteRatio.le_of_equivalent (hM I o i)) n)
    (FiniteRatio.le_congr
      (equivalent_trans (FiniteRatio.mul_congr (nsmul_twoPow (b.sub a) n) (equivalent_refl _))
        (factor_form M (b.sub a) (dyadic n)))
      (equivalent_symm (width_eq_abs F.toFun a b n))
      (le_width_pieces F hℓ _ inD (fun i l => FiniteRatio.ge_of_equivalent (equivalent_trans
        (hM _ (ordered_cell hℓ i) (inD i l))
        (FiniteRatio.mul_congr (equivalent_refl M) (width_cell a (pieceLength a b n) i))))))

/-! ### The integral as a stream -/

/-- A level from which on the enclosures of the integral of `F` from `a` to `b` have width at most
`ε`: the least `n` for which the length `(b - a) / 2 ^ n` of the pieces is at most the width that
the rate of `F` gives for `ε / (b - a + 1)`. -/
def level (F : Extension D) (a b ε : FiniteRatio) : Nat :=
  FiniteRatio.leastExponent
    ((b.sub a).mul (F.precision (ε.mul ((b.sub a).add one).inv)).inv)

/-- The integral of the interval extension `F` from `a` to `b`: the sequence of its enclosures, read
at computed levels at which the width is at most `2 ^ -k`. The endpoints are rational, and the
function must be supplied with an interval extension, so it has rational values at rational points.
For functions with irrational values at rational points, such as the exponential function, the
integral is defined in `StreamExtension.integral`. The theorems assume `a ≤ b`. -/
def integral (F : Extension D) (a b : FiniteRatio) : Nat → RatioInterval :=
  sample (sampleLevel (level F a b)) (enclosure F.map.toFun a b)

/-- The computed level is the least one that the rate allows: `n` is at least this level exactly
when the length `(b - a) / 2 ^ n` of the pieces is at most the width that the rate of `F` gives
for `ε / (b - a + 1)`. -/
theorem level_le_iff (F : Extension D) {a b ε : FiniteRatio} (hab : Le a b) (hε : Lt zero ε)
    {k : Nat} : Iff (Nat.le (level F a b ε) k)
      (Le (pieceLength a b k) (F.precision (ε.mul ((b.sub a).add one).inv))) :=
  let x := b.sub a
  let δ := F.precision (ε.mul ((b.sub a).add one).inv)
  have hδ : Lt zero δ := F.precision_pos _
    (Extension.share_pos (FiniteRatio.sub_nonneg_iff.mpr hab) hε)
  Iff.intro (fun hk =>
    have hd : Le zero (dyadic k) := FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos k)
    have big : Le (x.mul δ.inv) (twoPow (level F a b ε)) :=
      FiniteRatio.le_twoPow_leastExponent _
    have unit : Le ((twoPow (level F a b ε)).mul (dyadic k)) one :=
      FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_left
          (FiniteRatio.le_of_lt (FiniteRatio.twoPow_pos _)) (FiniteRatio.dyadic_le_iff.mpr hk))
        (FiniteRatio.le_of_equivalent
          (Eq.subst (motive := fun j => Equivalent ((twoPow (level F a b ε)).mul (dyadic j)) one)
            (Nat.zero_add _) (equivalent_trans (FiniteRatio.twoPow_mul_dyadic _ Nat.zero)
              FiniteRatio.dyadic_zero)))
    FiniteRatio.le_congr
        (equivalent_trans (prove rationalRing rationalRingLaws
            (.cons δ (.cons x (.cons δ.inv (.cons (dyadic k) (Variables.nil rationalRing)))))
            (.mul e0 (.mul (.mul e1 e2) e3)) (.mul (.mul e0 e2) (.mul e1 e3)) rfl)
          (equivalent_trans (FiniteRatio.mul_congr
              (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hδ))
              (equivalent_refl _)) (FiniteRatio.one_mul _)))
        (ratiosLaws.mul_one δ)
        (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt hδ)
          (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right hd big) unit))) (fun h =>
    have t := FiniteRatio.twoPow_pos k
    have total : Equivalent ((twoPow k).mul (pieceLength a b k)) (b.sub a) :=
      equivalent_trans (equivalent_symm (nsmul_eq _ _)) (nsmul_twoPow (b.sub a) k)
    FiniteRatio.leastExponent_le (FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_trans (rationalRingLaws.mul_assoc (twoPow k) δ δ.inv)
        (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hδ)))
          (ratiosLaws.mul_one _)))
      (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.inv_nonneg (FiniteRatio.le_of_lt hδ))
        (FiniteRatio.le_congr total (equivalent_refl _)
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.le_of_lt t) h)))))

/-- The rate of an interval extension gives an explicit modulus: from the level computed from the
rate on, the enclosures of the integral have width at most `ε`. -/
theorem modulus_enclosure (F : Extension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Modulus (level F a b) (enclosure F.map.toFun a b) :=
  fun ε hε k hk =>
    let x := b.sub a
    let w := ε.mul (x.add one).inv
    let δ := F.precision w
    have hx : Le zero x := FiniteRatio.sub_nonneg_iff.mpr hab
    have hy : Lt zero (x.add one) :=
      FiniteRatio.lt_of_le_of_lt hx (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one x)
    have hw : Lt zero w := FiniteRatio.mul_pos hε (FiniteRatio.inv_pos_iff.mpr hy)
    have short : Le (pieceLength a b k) δ := (level_le_iff F hab hε).mp hk
    FiniteRatio.le_trans
      (abs_width_enclosure_le F.map hab hD k (fun i l =>
        F.narrow w _ hw (ordered_cell (pieceLength_nonneg hab k) i)
          (inside_trans (cell_pieceLength_inside hab k l) hD)
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (width_cell a _ i)) short)))
      (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.le_of_lt hw)
          (FiniteRatio.le_of_lt (FiniteRatio.lt_add_of_pos FiniteRatio.zero_lt_one x)))
        (FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.mul_comm _ _)
          (FiniteRatio.inv_mul_cancel_right (FiniteRatio.ne_zero_of_pos hy) ε))))

/-- The integral of an interval extension over `[a, b]` is an ordered nested sequence of intervals
of width at most `2 ^ -k`. -/
theorem isDyadic_integral (F : Extension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : IsDyadic (integral F a b) :=
  RatioInterval.Sequence.isDyadic_sample_of_modulus (ordered_enclosure F.map.toFun a b)
    (nested_enclosure F.map hab hD) (modulus_enclosure F hab hD)

/-- The shift of the levels that belongs to the factor `M`: the least exponent `s`
with `2 ^ s ≥ M (b - a)²`. -/
def factorShift (M a b : FiniteRatio) : Nat :=
  FiniteRatio.leastExponent (M.mul ((b.sub a).mul (b.sub a)))

/-- If every value is at most `M` times as wide as the input, the enclosures of the integral from
`a` to `b`, read `s` levels later with `2 ^ s ≥ M (b - a)²`, are ordered, nested and of width at
most `2 ^ -k`. -/
theorem isDyadic_enclosure_of_factor (F : IntervalMap D) {a b M : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (hM : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) {s : Nat}
    (hs : Le (M.mul ((b.sub a).mul (b.sub a))) (twoPow s)) :
    IsDyadic (sample (shift s) (enclosure F.toFun a b)) :=
  RatioInterval.Sequence.isDyadic_sample_of_levels (ordered_enclosure F.toFun a b)
    (nested_enclosure F hab hD) (RatioInterval.Sequence.shift_monotone s)
    (fun k => FiniteRatio.le_trans (abs_width_enclosure_le_factor F hab hD hM (k.add s))
      (FiniteRatio.le_trans
        (FiniteRatio.mul_le_mul_of_nonneg_right
          (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos (k.add s))) hs)
        (FiniteRatio.le_of_equivalent (FiniteRatio.twoPow_mul_dyadic s k))))

/-- The shift computed from the factor `M` and the endpoints is large enough. -/
theorem le_twoPow_factorShift (M a b : FiniteRatio) :
    Le (M.mul ((b.sub a).mul (b.sub a))) (twoPow (factorShift M a b)) :=
  FiniteRatio.le_twoPow_leastExponent _

end Omega.Integral
