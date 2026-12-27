/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Enclosure

/-!
Omega original.

Comparison and linearity of integrals. The enclosures of two integrals are compared through the
values of the two interval maps at single points: if these overlap at every rational point of
`[a, b]`, the enclosures overlap at all pairs of levels. In particular two interval extensions of
the same function on the rational points have overlapping integrals. The enclosures of a sum and of
a multiple are the sums and the multiples of the enclosures.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Same Inside Ordered Overlap point sum)
open RatioInterval (inside_trans inside_of_same same_symm same_trans same_refl)
open RatioInterval.Sequence (IsDyadic sample shift)

variable {D : RatioInterval}

/-! ### Monotonicity and dependence on the values at points -/

private theorem point_inside_cell {a ℓ : FiniteRatio} (h : Le zero ℓ) (i : Nat) :
    Inside (point (node a ℓ i)) (cell a ℓ i) :=
  And.intro (FiniteRatio.le_refl _) (node_le h (Nat.le_succ i))

private theorem lower_le_upper_same_level (F G : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Le (F.toFun (point x)).lower (G.toFun (point x)).upper)
    (n : Nat) : Le (enclosure F.toFun a b n).lower (enclosure G.toFun a b n).upper :=
  have hℓ := pieceLength_nonneg hab n
  RatioInterval.sum_rel (fun I J => Le I.lower J.upper) (FiniteRatio.le_refl zero)
    (fun _ _ _ _ => FiniteRatio.add_le_add) _ (fun i l =>
      let I := cell a (pieceLength a b n) i
      let x := node a (pieceLength a b n) i
      have inside : Inside I ⟨a, b⟩ := cell_pieceLength_inside hab n l
      have hI : Inside I D := inside_trans inside hD
      have oI : Ordered I := ordered_cell hℓ i
      have at_point := point_inside_cell hℓ i (a := a)
      have here : Le (F.toFun I).lower (G.toFun I).upper :=
        FiniteRatio.le_trans (F.inside (point x) I (FiniteRatio.le_refl x) at_point hI).left
          (FiniteRatio.le_trans (h x inside.left
              (FiniteRatio.le_trans oI inside.right))
            (G.inside (point x) I (FiniteRatio.le_refl x) at_point hI).right)
      FiniteRatio.le_congr
        (equivalent_symm (RatioInterval.point_mul_of_nonneg hℓ (F.ordered I oI hI)).left)
        (equivalent_symm (RatioInterval.point_mul_of_nonneg hℓ (G.ordered I oI hI)).right)
        (FiniteRatio.mul_le_mul_of_nonneg_left hℓ here))

/-- Monotonicity of the integral. If at every rational point `x` of `[a, b]` the lower endpoint of
`F([x, x])` is at most the upper endpoint of `G([x, x])`, the lower endpoint of every enclosure of
the integral of `F` from `a` to `b` is at most the upper endpoint of every enclosure of that of
`G`. -/
theorem lower_le_upper_enclosure (F G : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Le (F.toFun (point x)).lower (G.toFun (point x)).upper)
    (n m : Nat) : Le (enclosure F.toFun a b n).lower (enclosure G.toFun a b m).upper :=
  let N := Nat.max n m
  FiniteRatio.le_trans (nested_enclosure F hab hD n N (Nat.le_max_left n m)).left
    (FiniteRatio.le_trans (lower_le_upper_same_level F G hab hD h N)
      (nested_enclosure G hab hD m N (Nat.le_max_right n m)).right)

/-- If `F([x, x])` and `G([x, x])` overlap at every rational point `x` of `[a, b]`, the enclosures
of the integrals of `F` and `G` from `a` to `b` overlap at all pairs of levels. No rate is needed.
-/
theorem overlap_enclosure (F G : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Le a x → Le x b → Overlap (F.toFun (point x)) (G.toFun (point x))) (n m : Nat) :
    Overlap (enclosure F.toFun a b n) (enclosure G.toFun a b m) :=
  And.intro (lower_le_upper_enclosure F G hab hD (fun x l u => (h x l u).left) n m)
    (lower_le_upper_enclosure G F hab hD (fun x l u => (h x l u).right) m n)

/-- Let `F([x, x])` contain `f(x)` and `G([x, x])` contain `g(x)` at every rational point `x` of
`[a, b]`. If `f(x) ≤ g(x)` there, the lower endpoint of every interval of the integral of `F` is at
most the upper endpoint of every interval of the integral of `G`. -/
theorem integral_mono (F G : Extension D) {f g : FiniteRatio → FiniteRatio} {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (hf : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
    (hg : ∀ x, Le a x → Le x b → Mem (g x) (G.map.toFun (point x)))
    (h : ∀ x, Le a x → Le x b → Le (f x) (g x)) (k m : Nat) :
    Le (integral F a b k).lower (integral G a b m).upper :=
  lower_le_upper_enclosure F.map G.map hab hD (fun x l u =>
    have inside : Inside (point x) D := inside_trans (J := ⟨a, b⟩) (And.intro l u) hD
    have oF := F.map.ordered (point x) (FiniteRatio.le_refl x) inside
    have oG := G.map.ordered (point x) (FiniteRatio.le_refl x) inside
    FiniteRatio.le_trans ((RatioInterval.mem_iff_of_ordered oF).mp (hf x l u)).left
      (FiniteRatio.le_trans (h x l u)
        ((RatioInterval.mem_iff_of_ordered oG).mp (hg x l u)).right)) _ _

/-- Two interval extensions whose values at `[x, x]` contain the same number `f(x)`, for every
rational point `x` of `[a, b]`, have integrals from `a` to `b` that overlap at every level. The
integral therefore depends, up to overlap, only on the function on the rational points. -/
theorem integral_unique (F G : Extension D) {f : FiniteRatio → FiniteRatio} {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (hF : ∀ x, Le a x → Le x b → Mem (f x) (F.map.toFun (point x)))
    (hG : ∀ x, Le a x → Le x b → Mem (f x) (G.map.toFun (point x))) :
    RatioInterval.Sequence.Overlap (integral F a b) (integral G a b) :=
  fun k => And.intro
    (integral_mono F G hab hD hF hG (fun x _ _ => FiniteRatio.le_refl (f x)) k k)
    (integral_mono G F hab hD hG hF (fun x _ _ => FiniteRatio.le_refl (f x)) k k)

/-! ### Sums and multiples -/

/-- At every level the enclosure of the integral of a sum equals the sum of the enclosures. -/
theorem enclosure_add (F G : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (n : Nat) : Same (enclosure (F.add G).toFun a b n)
      ((enclosure F.toFun a b n).add (enclosure G.toFun a b n)) :=
  same_trans (RatioInterval.sum_congr _ (fun i l =>
      have hI := inside_trans (cell_pieceLength_inside hab n l) hD
      have oI := ordered_cell (pieceLength_nonneg hab n) i
      RatioInterval.point_mul_add _ (F.ordered _ oI hI) (G.ordered _ oI hI)))
    (RatioInterval.sum_add _ _ _)

/-- At every level the enclosure of the integral of the multiple by `c`, of either sign, equals the
multiple of the enclosure. -/
theorem enclosure_smul (c : FiniteRatio) (F : IntervalMap D) (a b : FiniteRatio) (n : Nat) :
    Same (enclosure (F.smul c).toFun a b n) ((point c).mul (enclosure F.toFun a b n)) :=
  same_trans (RatioInterval.sum_congr _ (fun _ _ =>
      same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
        (same_trans (RatioInterval.mul_congr (RatioInterval.mul_comm _ _) (same_refl _))
          (RatioInterval.mul_assoc _ _ _))))
    (same_symm (RatioInterval.point_mul_sum c _ (fun _ _ => RatioInterval.ordered_mul _ _)))

/-- The enclosures of the integral of a sum overlap the sums of the enclosures of the integrals, at
all levels of the three sequences. -/
theorem overlap_enclosure_add (F G : IntervalMap D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (n m k : Nat) : Overlap (enclosure (F.add G).toFun a b n)
      ((enclosure F.toFun a b m).add (enclosure G.toFun a b k)) :=
  let N := Nat.max n (Nat.max m k)
  have hm : Nat.le m N := Nat.le_trans (Nat.le_max_left m k) (Nat.le_max_right n _)
  have hk : Nat.le k N := Nat.le_trans (Nat.le_max_right m k) (Nat.le_max_right n _)
  RatioInterval.overlap_of_inside (ordered_enclosure (F.add G).toFun a b N)
    (nested_enclosure (F.add G) hab hD n N (Nat.le_max_left n _))
    (inside_trans (inside_of_same (enclosure_add F G hab hD N))
      (RatioInterval.inside_add (nested_enclosure F hab hD m N hm)
        (nested_enclosure G hab hD k N hk)))

/-- The enclosures of the integral of a multiple overlap the multiples of the enclosures of the
integral, at all pairs of levels. -/
theorem overlap_enclosure_smul (c : FiniteRatio) (F : IntervalMap D) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) (n m : Nat) :
    Overlap (enclosure (F.smul c).toFun a b n) ((point c).mul (enclosure F.toFun a b m)) :=
  let N := Nat.max n m
  RatioInterval.overlap_of_inside (ordered_enclosure (F.smul c).toFun a b N)
    (nested_enclosure (F.smul c) hab hD n N (Nat.le_max_left n m))
    (inside_trans (inside_of_same (enclosure_smul c F a b N))
      (RatioInterval.mul_inside (FiniteRatio.le_refl c) (ordered_enclosure F.toFun a b N)
        (RatioInterval.inside_refl _) (nested_enclosure F hab hD m N (Nat.le_max_right n m))))

/-- The integral of a sum of interval extensions overlaps the sum of their integrals, read one level
later as the sum of two streams, and that sum is again a stream of width at most `2 ^ -k`. -/
theorem integral_add (F G : Extension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (integral F a b))
      (sample (shift Nat.one) (integral G a b))
    And (IsDyadic total) (RatioInterval.Sequence.Overlap (integral (F.add G) a b) total) :=
  And.intro (RatioInterval.Sequence.isDyadic_add (isDyadic_integral F hab hD)
      (isDyadic_integral G hab hD))
    (fun _ => overlap_enclosure_add F.map G.map hab hD _ _ _)

/-- The integral of the multiple of an interval extension by `c` overlaps the multiple of its
integral by `c`, at every level. -/
theorem integral_smul (c : FiniteRatio) (F : Extension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : RatioInterval.Sequence.Overlap (integral (F.smul c) a b)
      (RatioInterval.Sequence.mul (RatioInterval.Sequence.const c) (integral F a b)) :=
  fun _ => overlap_enclosure_smul c F.map hab hD _ _

end Omega.Integral
