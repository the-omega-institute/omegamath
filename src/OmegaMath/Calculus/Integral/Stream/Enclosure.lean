/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Value
public import OmegaMath.Calculus.Integral.Enclosure

/-!
Omega original.

The integral of a stream extension between rational endpoints. Level `n` uses the map number `n` on
`2 ^ n` equal pieces. For `a ≤ b` with `[a, b]` inside the domain the enclosures are nested, and the
rate of the stream extension gives a level from which on they have width at most `ε`. Read at these
levels they are an ordered nested sequence of intervals of width at most `2 ^ -k`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent IsDyadic Modulus Nested sample sampleLevel)

variable {D : RatioInterval}

/-! ### The level of a mesh -/

/-- The least `n` for which the pieces of `[a, b]` at level `n` have length at most `δ`, computed as
the least `n` with `(b - a) / δ ≤ 2 ^ n`. -/
def meshLevel (a b δ : FiniteRatio) : Nat := FiniteRatio.ceilLog2 ((b.sub a).mul δ.inv)

/-- An interval extension with the given constant rate. -/
private def constantRate (δ : FiniteRatio) (h : Lt zero δ) : Extension D where
  map := {
    toFun := fun _ => point zero
    ordered := fun _ _ _ => FiniteRatio.le_refl zero
    inside := fun _ _ _ _ _ => inside_refl _ }
  precision _ := δ
  precision_pos _ _ := h
  narrow _ _ hε _ _ _ := FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self zero)) (FiniteRatio.le_of_lt hε)

/-- For `a ≤ b` and `δ > 0` the pieces at level `k` have length at most `δ` exactly when `k` is at
least the computed level. -/
theorem meshLevel_le_iff {a b δ : FiniteRatio} (hab : Le a b) (hδ : Lt zero δ) {k : Nat} :
    Iff (Nat.le (meshLevel a b δ) k) (Le (pieceLength a b k) δ) :=
  Eq.subst (motive := fun n => Iff (Nat.le n k) (Le (pieceLength a b k) δ))
    (FiniteRatio.ceilLog2_eq_leastExponent _).symm
    (level_le_iff (constantRate (D := point zero) δ hδ) hab FiniteRatio.zero_lt_one)

namespace StreamExtension

/-! ### The enclosures -/

/-- The level-`n` enclosure of the integral of `F` from `a` to `b`: cut `[a, b]` into `2 ^ n` equal
pieces and add the length of a piece times the value of the map number `n` there. -/
def enclosure (F : StreamExtension D) (a b : FiniteRatio) : Nat → RatioInterval :=
  fun n => Integral.enclosure (F.map n).toFun a b n

/-- The interval sum gets smaller when a later map is used on a finer mesh. -/
theorem enclosure_inside (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) {n n' k k' : Nat} (l : Nat.le n n') (g : Nat.le k k') :
    Inside (Integral.enclosure (F.map n').toFun a b k')
      (Integral.enclosure (F.map n).toFun a b k) :=
  inside_trans (RatioInterval.sum_inside _ (fun i l' =>
      have hI := inside_trans (cell_pieceLength_inside hab k' l') hD
      have oI := ordered_cell (pieceLength_nonneg hab k') i (a := a)
      RatioInterval.mul_inside (RatioInterval.ordered_point _) ((F.map n').ordered _ oI hI)
        (inside_refl _) (F.inside_map l oI (inside_refl _) hI)))
    (nested_enclosure (F.map n) hab hD k k' g)

/-- The enclosures of the integral have their endpoints in order. -/
theorem ordered_enclosure (F : StreamExtension D) (a b : FiniteRatio) :
    RatioInterval.Sequence.Ordered (F.enclosure a b) :=
  fun n => Integral.ordered_enclosure (F.map n).toFun a b n

/-- The enclosures of the integral of a stream extension are nested. -/
theorem nested_enclosure (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : Nested (F.enclosure a b) :=
  fun _ _ l => F.enclosure_inside hab hD l l

/-- A level from which on the enclosures of the integral from `a` to `b` have width at most `ε`.
With `w = ε / (b - a + 1)` it is the greater of `stage w` and the level at which the pieces have
length at most `precision w`. -/
def level (F : StreamExtension D) (a b ε : FiniteRatio) : Nat :=
  let w := ε.mul ((b.sub a).add one).inv
  Nat.max (meshLevel a b (F.precision w)) (F.stage w)

/-- The level computed from the rate of a stream extension is a modulus of the enclosures of its
integral. -/
theorem modulus_enclosure (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : Modulus (F.level a b) (F.enclosure a b) :=
  fun ε hε k hk =>
    let w := ε.mul ((b.sub a).add one).inv
    have hx : Le zero (b.sub a) := FiniteRatio.sub_nonneg_iff.mpr hab
    have hw : Lt zero w := Extension.share_pos hx hε
    have short : Le (pieceLength a b k) (F.precision w) :=
      (meshLevel_le_iff hab (F.precision_pos w hw)).mp
        (Nat.le_trans (Nat.le_max_left _ _) hk)
    FiniteRatio.le_trans
      (abs_width_enclosure_le (F.map k) hab hD k (fun i l =>
        F.narrow w _ k hw (ordered_cell (pieceLength_nonneg hab k) i)
          (inside_trans (cell_pieceLength_inside hab k l) hD)
          (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (width_cell a _ i)) short)
          (Nat.le_trans (Nat.le_max_right _ _) hk)))
      (Extension.mul_share_le hx hε (FiniteRatio.le_refl w))

/-- The enclosures of the integral of a stream extension are an ordered nested sequence whose widths
become arbitrarily small. -/
theorem convergent_enclosure (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : Convergent (F.enclosure a b) :=
  RatioInterval.Sequence.convergent_of_modulus (F.ordered_enclosure a b)
    (F.nested_enclosure hab hD) (F.modulus_enclosure hab hD)

/-! ### The integral -/

/-- The integral of the stream extension `F` from `a` to `b`: the enclosures, read at computed
levels at which the width is at most `2 ^ -k`. The endpoints are rational and the theorems assume
`a ≤ b`; the values of the function may be irrational everywhere. -/
def integral (F : StreamExtension D) (a b : FiniteRatio) : Nat → RatioInterval :=
  sample (sampleLevel (F.level a b)) (F.enclosure a b)

/-- The integral of a stream extension over `[a, b]` is an ordered nested sequence of intervals of
width at most `2 ^ -k`. -/
theorem isDyadic_integral (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : IsDyadic (F.integral a b) :=
  RatioInterval.Sequence.isDyadic_sample_of_modulus (F.ordered_enclosure a b)
    (F.nested_enclosure hab hD) (F.modulus_enclosure hab hD)

/-- The integral overlaps every ordered nested sequence that the enclosures overlap. The levels at
which either of them is read are irrelevant. -/
theorem overlap_integral (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) {J : Nat → RatioInterval} (hJ : Nested J)
    (h : RatioInterval.Sequence.Overlap (F.enclosure a b) J) (f : Nat → Nat) :
    RatioInterval.Sequence.Overlap (F.integral a b) (sample f J) :=
  RatioInterval.Sequence.overlap_sample (F.nested_enclosure hab hD) hJ h _ f

/-- The integral of an interval extension, read as a stream extension, overlaps its integral as an
interval extension at every level. -/
theorem overlap_integral_ofExtension (F : Extension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) :
    RatioInterval.Sequence.Overlap ((ofExtension F).integral a b) (Integral.integral F a b) :=
  (ofExtension F).overlap_integral hab hD (Integral.nested_enclosure F.map hab hD)
    (RatioInterval.Sequence.overlap_self_iff.mpr ((ofExtension F).ordered_enclosure a b)) _

end StreamExtension

end Omega.Integral
