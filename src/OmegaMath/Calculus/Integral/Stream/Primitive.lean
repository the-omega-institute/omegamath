/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Enclosure

/-!
Omega original.

Integrals from primitives. Let `G` assign a convergent interval sequence to every rational point of
`[a, b]`, and let every difference `G(y) - G(x)` for rational `x ≤ y` in `[a, b]` overlap
`(y - x) F([x, y])` at every level. Then the integral of the stream extension `F` from `a` to `b`
overlaps `G(b) - G(a)`. The condition is also necessary for this to hold on all rational
subintervals.

For a fixed mesh the differences of `G` over the pieces add up to `G(b) - G(a)`. The level at which
`G` is read goes to infinity while the mesh stays fixed.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point sum inside_trans inside_refl inside_of_same)
open RatioInterval.Sequence (Convergent IsDyadic Nested sample shift overlap_mono)
open RatioInterval.Sequence (point_congr left_inside right_inside)

variable {D : RatioInterval}

/-! ### Differences of intervals -/

/-- The difference `J - I` overlaps `[0, 0]` exactly when `I` and `J` overlap. -/
theorem overlap_sub_zero_iff {I J : RatioInterval} :
    Iff (RatioInterval.Overlap (J.add I.neg) (point zero)) (RatioInterval.Overlap I J) :=
  Iff.intro
    (fun h => And.intro (FiniteRatio.sub_nonneg_iff.mp h.right)
      (FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl _)
        (FiniteRatio.neg_sub J.lower I.upper) (FiniteRatio.neg_nonneg h.left))))
    (fun h => And.intro
      (FiniteRatio.le_congr (FiniteRatio.neg_sub I.upper J.lower) (equivalent_refl _)
        (FiniteRatio.neg_nonpos (FiniteRatio.sub_nonneg_iff.mpr h.right)))
      (FiniteRatio.sub_nonneg_iff.mpr h.left))

/-- If `p i` lies in `g i` for all `i ≤ N`, the sum of the differences `g (i + 1) - g i` over
`i < N` contains `p N - p 0`. -/
private theorem telescope {p : Nat → FiniteRatio} {g : Nat → RatioInterval} (N : Nat)
    (h : ∀ i, Nat.le i N → Inside (point (p i)) (g i)) :
    Inside (point ((p N).sub (p Nat.zero))) (sum (fun i => (g i.succ).add (g i).neg) N) :=
  Nat.rec (motive := fun N => (∀ i, Nat.le i N → Inside (point (p i)) (g i)) →
      Inside (point ((p N).sub (p Nat.zero))) (sum (fun i => (g i.succ).add (g i).neg) N))
    (fun _ => inside_of_same (And.intro (FiniteRatio.sub_self _) (FiniteRatio.sub_self _)))
    (fun N ih h =>
      have split : Equivalent ((p N.succ).sub (p Nat.zero))
          (((p N).sub (p Nat.zero)).add ((p N.succ).sub (p N))) :=
        equivalent_symm (equivalent_trans (rationalRingLaws.add_comm _ _)
          (FiniteRatio.sub_add_sub_cancel (p N.succ) (p N) (p Nat.zero)))
      inside_trans (inside_of_same (point_congr split))
        (RatioInterval.inside_add (ih (fun i l => h i (Nat.le_succ_of_le l)))
          (RatioInterval.inside_add (J := point (p N).neg) (h N.succ (Nat.le_refl _))
            (RatioInterval.inside_neg_iff.mpr (h N (Nat.le_succ N)))))) N h

/-- For `a ≤ b` every point of the mesh of level `n` lies in `[a, b]`. -/
theorem node_pieceLength_inside {a b : FiniteRatio} (h : Le a b) (n : Nat) {i : Nat}
    (l : Nat.le i (Nat.one.succ.pow n)) :
    Inside (point (node a (pieceLength a b n) i)) ⟨a, b⟩ :=
  have hℓ := pieceLength_nonneg h n
  And.intro (FiniteRatio.le_congr (node_zero a _) (equivalent_refl _)
      (node_le hℓ (Nat.zero_le i)))
    (FiniteRatio.le_congr (equivalent_refl _) (node_pieceLength a b n) (node_le hℓ l))

namespace StreamExtension

/-- Every enclosure of the integral from `a` to `b` lies inside `(b - a) F([a, b])`, where `F` is
read at the same level. -/
theorem enclosure_inside_whole (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (n : Nat) :
    Inside (F.enclosure a b n) ((point (b.sub a)).mul ((F.map n).toFun ⟨a, b⟩)) :=
  have hℓ := pieceLength_nonneg hab Nat.zero
  have length : Equivalent (pieceLength a b Nat.zero) (b.sub a) :=
    equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _) FiniteRatio.dyadic_zero)
      (RatioPolynomial.ratiosLaws.mul_one _)
  have whole : Same (cell a (pieceLength a b Nat.zero) Nat.zero) ⟨a, b⟩ :=
    And.intro (node_zero a _) (node_pieceLength a b Nat.zero)
  have inD : Inside (cell a (pieceLength a b Nat.zero) Nat.zero) D :=
    inside_trans (inside_of_same whole) hD
  inside_trans (F.enclosure_inside hab hD (Nat.le_refl n) (Nat.zero_le n))
    (inside_of_same (RatioInterval.same_trans (RatioInterval.zero_add _)
      (RatioInterval.mul_congr (point_congr length)
        ((F.map n).congr (ordered_cell hℓ Nat.zero) inD whole))))

/-! ### Primitives -/

/-- `G` is a primitive of `F` on `E`: for rational `x ≤ y` in `E` the difference `G(y) - G(x)`
overlaps `(y - x) F([x, y])` at every level. The values of `G` are interval sequences. -/
def Primitive (F : StreamExtension D) (G : FiniteRatio → Nat → RatioInterval)
    (E : RatioInterval) : Prop :=
  ∀ x y, Le x y → Inside ⟨x, y⟩ E → ∀ n, RatioInterval.Overlap ((G y n).add (G x n).neg)
    ((point (y.sub x)).mul ((F.map n).toFun ⟨x, y⟩))

/-- A primitive takes overlapping values at equal ratios. -/
theorem Primitive.congr {F : StreamExtension D} {G : FiniteRatio → Nat → RatioInterval}
    {E : RatioInterval} (h : F.Primitive G E) {x y : FiniteRatio} (hx : Inside (point x) E)
    (e : Equivalent x y) : RatioInterval.Sequence.Overlap (G x) (G y) :=
  fun n =>
    have flat : Equivalent (y.sub x) zero :=
      equivalent_trans (FiniteRatio.add_congr (equivalent_symm e) (equivalent_refl _))
        (FiniteRatio.sub_self x)
    overlap_sub_zero_iff.mp (RatioInterval.overlap_congr (RatioInterval.same_refl _)
      (RatioInterval.same_trans
        (RatioInterval.mul_congr (point_congr flat) (RatioInterval.same_refl _))
        (RatioInterval.zero_mul _))
      (h x y (FiniteRatio.le_of_equivalent e)
        (And.intro hx.left (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent e) hx.right)) n))

/-- A primitive on `E` is a primitive on every smaller interval. -/
theorem Primitive.restrict {F : StreamExtension D} {G : FiniteRatio → Nat → RatioInterval}
    {E E' : RatioInterval} (h : F.Primitive G E) (i : Inside E' E) : F.Primitive G E' :=
  fun x y l g => h x y l (inside_trans g i)

private theorem overlap_primitive_mesh (F : StreamExtension D)
    (G : FiniteRatio → Nat → RatioInterval) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (c : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (G x))
    (h : F.Primitive G ⟨a, b⟩) (n : Nat) :
    RatioInterval.Sequence.Overlap (fun _ => F.enclosure a b n)
      (RatioInterval.Sequence.add (G b) (RatioInterval.Sequence.neg (G a))) :=
  let ℓ := pieceLength a b n
  let N := Nat.one.succ.pow n
  let x := node a ℓ
  let S : Nat → RatioInterval := fun m => sum (fun i => (G (x i.succ) m).add (G (x i) m).neg) N
  have hℓ : Le zero ℓ := pieceLength_nonneg hab n
  have inE : ∀ i, Nat.le i N → Inside (point (x i)) ⟨a, b⟩ :=
    fun _ l => node_pieceLength_inside hab n l
  have cS : Convergent S := RatioInterval.Sequence.convergent_sum
    (f := fun i m => (G (x i.succ) m).add (G (x i) m).neg) N
    (fun i l => (c (x i.succ) (inE i.succ l)).add (c (x i) (inE i (Nat.le_of_succ_le l))).neg)
  have ca : Convergent (G a) := c a (left_inside hab)
  have cb : Convergent (G b) := c b (right_inside hab)
  have c0 : Convergent (G (x Nat.zero)) := c _ (inE Nat.zero (Nat.zero_le N))
  have cN : Convergent (G (x N)) := c _ (inE N (Nat.le_refl N))
  have mesh : RatioInterval.Sequence.Overlap (fun _ => F.enclosure a b n) S := fun m =>
    let M := Nat.max n m
    overlap_mono (RatioInterval.sum_rel RatioInterval.Overlap
      (RatioInterval.overlap_self_iff _ |>.mpr (FiniteRatio.le_refl zero))
      (fun _ _ _ _ => RatioInterval.overlap_add) N (fun i l =>
        have oI : Ordered (cell a ℓ i) := ordered_cell hℓ i
        have hI : Inside (cell a ℓ i) ⟨a, b⟩ := cell_pieceLength_inside hab n l
        have w : Equivalent ((x i.succ).sub (x i)) ℓ := width_cell a ℓ i
        RatioInterval.overlap_symm (overlap_mono (h (x i) (x i.succ) oI hI M) (inside_refl _)
          (inside_trans (inside_of_same (RatioInterval.mul_congr (point_congr w)
              (RatioInterval.same_refl _)))
            (RatioInterval.mul_inside (RatioInterval.ordered_point ℓ)
              ((F.map M).ordered _ oI (inside_trans hI hD)) (inside_refl _)
              (F.inside_map (Nat.le_max_left n m) oI (inside_refl _) (inside_trans hI hD)))))))
      (inside_refl _) (cS.nested m M (Nat.le_max_right n m))
  have ends : RatioInterval.Sequence.Overlap S
      (RatioInterval.Sequence.add (G (x N)) (RatioInterval.Sequence.neg (G (x Nat.zero)))) :=
    fun m =>
      have at_lower : ∀ i, Nat.le i N → Inside (point (G (x i) m).lower) (G (x i) m) :=
        fun i l => And.intro (FiniteRatio.le_refl _) ((c (x i) (inE i l)).ordered m)
      RatioInterval.overlap_of_inside (RatioInterval.ordered_point _)
        (telescope (p := fun i => (G (x i) m).lower) (g := fun i => G (x i) m) N at_lower)
        (RatioInterval.inside_add (J := point (G (x Nat.zero) m).lower.neg)
          (at_lower N (Nat.le_refl N))
          (RatioInterval.inside_neg_iff.mpr (at_lower Nat.zero (Nat.zero_le N))))
  have shiftEnds : RatioInterval.Sequence.Overlap
      (RatioInterval.Sequence.add (G (x N)) (RatioInterval.Sequence.neg (G (x Nat.zero))))
      (RatioInterval.Sequence.add (G b) (RatioInterval.Sequence.neg (G a))) :=
    RatioInterval.Sequence.overlap_add
      (h.congr (inE N (Nat.le_refl N)) (node_pieceLength a b n))
      (RatioInterval.Sequence.overlap_neg
        (h.congr (inE Nat.zero (Nat.zero_le N)) (node_zero a ℓ)))
  have still : Nested (fun _ => F.enclosure a b n) := fun _ _ _ => inside_refl _
  RatioInterval.Sequence.overlap_trans_of_convergent still (cN.add c0.neg) (cb.add ca.neg).nested
    (RatioInterval.Sequence.overlap_trans_of_convergent still cS (cN.add c0.neg).nested mesh ends)
    shiftEnds

/-- Let `G` assign a convergent interval sequence to every rational point of `[a, b]` and be a
primitive of `F` there. Then every enclosure of the integral of `F` from `a` to `b` overlaps
`G(b) - G(a)`, whatever the three levels are. -/
theorem overlap_primitive_levels (F : StreamExtension D) {G : FiniteRatio → Nat → RatioInterval}
    {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (c : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (G x)) (h : F.Primitive G ⟨a, b⟩)
    (n k m : Nat) : RatioInterval.Overlap (F.enclosure a b n) ((G b k).add (G a m).neg) :=
  let M := Nat.max k m
  overlap_mono (overlap_primitive_mesh F G hab hD c h n M) (inside_refl _)
    (RatioInterval.inside_add
      ((c b (right_inside hab)).nested k M (Nat.le_max_left k m))
      (RatioInterval.inside_neg_iff.mpr
        ((c a (left_inside hab)).nested m M (Nat.le_max_right k m))))

/-- Let `G` assign a convergent interval sequence to every rational point of `E`, an interval inside
`D`. Then `G` is a primitive of `F` on `E` exactly when for all rational `x ≤ y` in `E` the integral
of `F` from `x` to `y` overlaps `G(y) - G(x)`. -/
theorem primitive_iff (F : StreamExtension D) {G : FiniteRatio → Nat → RatioInterval}
    {E : RatioInterval} (hE : Inside E D)
    (c : ∀ x, Inside (point x) E → Convergent (G x)) :
    Iff (F.Primitive G E) (∀ x y, Le x y → Inside ⟨x, y⟩ E →
      RatioInterval.Sequence.Overlap (F.enclosure x y)
        (RatioInterval.Sequence.add (G y) (RatioInterval.Sequence.neg (G x)))) :=
  Iff.intro
    (fun h _ _ l g n => F.overlap_primitive_levels l (inside_trans g hE)
      (fun z hz => c z (inside_trans hz g)) (h.restrict g) n n n)
    (fun h _ _ l g n => overlap_mono (RatioInterval.overlap_symm (h _ _ l g n)) (inside_refl _)
      (F.enclosure_inside_whole l (inside_trans g hE) n))

/-- Let `G` assign to every rational point of `[a, b]` an ordered nested sequence of intervals of
width at most `2 ^ -k`, and let `G` be a primitive of `F` on `[a, b]`. Then the integral of `F` from
`a` to `b` overlaps `G(b) - G(a)`, read one level later as the difference of two streams, and that
difference is again a stream of width at most `2 ^ -k`. -/
theorem integral_primitive (F : StreamExtension D) {G : FiniteRatio → Nat → RatioInterval}
    {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D)
    (c : ∀ x, Inside (point x) ⟨a, b⟩ → IsDyadic (G x)) (h : F.Primitive G ⟨a, b⟩) :
    let difference := RatioInterval.Sequence.add (sample (shift Nat.one) (G b))
      (sample (shift Nat.one) (RatioInterval.Sequence.neg (G a)))
    And (IsDyadic difference) (RatioInterval.Sequence.Overlap (F.integral a b) difference) :=
  And.intro (RatioInterval.Sequence.isDyadic_add
      (c b (right_inside hab))
      (RatioInterval.Sequence.isDyadic_neg (c a (left_inside hab))))
    (fun _ => F.overlap_primitive_levels hab hD (fun x hx => (c x hx).convergent) h _ _ _)

/-- If the stream extension `G` is a primitive of `F` on `[a, b]`, the integral of `F` from `a` to
`b` overlaps the difference of the values of `G` at `b` and `a`, read one level later, and that
difference is a stream of width at most `2 ^ -k`. -/
theorem integral_primitive_stream (F G : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (h : F.Primitive G.value ⟨a, b⟩) :
    let difference := RatioInterval.Sequence.add (sample (shift Nat.one) (G.stream b))
      (sample (shift Nat.one) (RatioInterval.Sequence.neg (G.stream a)))
    And (IsDyadic difference) (RatioInterval.Sequence.Overlap (F.integral a b) difference) :=
  And.intro (RatioInterval.Sequence.isDyadic_add
      (G.isDyadic_stream (inside_trans (right_inside hab) hD))
      (RatioInterval.Sequence.isDyadic_neg
        (G.isDyadic_stream (inside_trans (left_inside hab) hD))))
    (fun _ => F.overlap_primitive_levels hab hD
      (fun _ hx => G.convergent_value (inside_trans hx hD)) h _ _ _)

end StreamExtension

end Omega.Integral
