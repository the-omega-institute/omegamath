/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Extension
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent

/-!
Omega original.

Values of a stream extension. The value at a rational point, and more generally at an argument that
is itself given by an ordered nested sequence of intervals, is an ordered nested sequence with an
explicit modulus. Overlapping arguments have overlapping values, and a stream extension is
determined, up to overlap, by its values at the rational points.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (Convergent IsDyadic Modulus Nested const sample sampleLevel)

variable {D : RatioInterval}

/-- Later maps send smaller intervals to smaller values. -/
theorem inside_map (F : StreamExtension D) {I J : RatioInterval} {n m : Nat} (l : Nat.le n m)
    (o : Ordered I) (h : Inside I J) (g : Inside J D) :
    Inside ((F.map m).toFun I) ((F.map n).toFun J) :=
  inside_trans
    (RatioInterval.Sequence.nested_of_step (I := fun n => (F.map n).toFun I)
      (fun n => F.nested n I o (inside_trans h g)) n m l)
    ((F.map n).inside I J o h g)

/-! ### Values at interval sequences -/

/-- The value at the argument given by the intervals `x 0, x 1, ...`: the map number `n` at the
interval number `n`. -/
def along (F : StreamExtension D) (x : Nat → RatioInterval) : Nat → RatioInterval :=
  fun n => (F.map n).toFun (x n)

/-- The value at the sequence `[x, x], [x, x], ...` is the value at the rational number `x`. -/
theorem along_const (F : StreamExtension D) (x : FiniteRatio) :
    Eq (F.along (const x)) (F.value x) := rfl

/-- The value at a sequence of ordered intervals inside `D` has its endpoints in order. -/
theorem ordered_along (F : StreamExtension D) {x : Nat → RatioInterval}
    (o : RatioInterval.Sequence.Ordered x) (h : ∀ n, Inside (x n) D) :
    RatioInterval.Sequence.Ordered (F.along x) :=
  fun n => (F.map n).ordered (x n) (o n) (h n)

/-- The value at an ordered nested sequence inside `D` is nested. -/
theorem nested_along (F : StreamExtension D) {x : Nat → RatioInterval}
    (o : RatioInterval.Sequence.Ordered x) (n : Nested x) (h : ∀ n, Inside (x n) D) :
    Nested (F.along x) :=
  fun k m l => F.inside_map l (o m) (n k m l) (h k)

/-- If the argument has the modulus `μ`, the value has the modulus that sends `ε` to the greater of
`stage ε` and `μ (precision ε)`. -/
theorem modulus_along (F : StreamExtension D) {x : Nat → RatioInterval} {μ : FiniteRatio → Nat}
    (o : RatioInterval.Sequence.Ordered x) (h : ∀ n, Inside (x n) D) (hx : Modulus μ x) :
    Modulus (fun ε => Nat.max (F.stage ε) (μ (F.precision ε))) (F.along x) :=
  fun ε hε k hk => FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (RatioInterval.Sequence.abs_width_of_ordered
      (F.ordered_along o h k)))
    (F.narrow ε (x k) k hε (o k) (h k)
      (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
        (hx (F.precision ε) (F.precision_pos ε hε) k
          (Nat.le_trans (Nat.le_max_right _ _) hk)))
      (Nat.le_trans (Nat.le_max_left _ _) hk))

/-- The value at a convergent sequence inside `D` is convergent. -/
theorem convergent_along (F : StreamExtension D) {x : Nat → RatioInterval} (c : Convergent x)
    (h : ∀ n, Inside (x n) D) : Convergent (F.along x) :=
  Convergent.mk (F.ordered_along c.ordered h) (F.nested_along c.ordered c.nested h) (fun ε hε =>
    (c.shrinks (F.precision ε) (F.precision_pos ε hε)).elim (fun m hm =>
      let N := Nat.max (F.stage ε) m
      Exists.intro N (F.narrow ε (x N) N hε (c.ordered N) (h N)
        (FiniteRatio.le_trans (RatioInterval.Sequence.width_le_of_inside
          (c.nested m N (Nat.le_max_right _ _))) hm) (Nat.le_max_left _ _))))

/-- If the values of `F` and `G` overlap at every rational point of `D`, their values at
overlapping arguments overlap. A stream extension is therefore determined, up to overlap, by its
values at rational points. -/
theorem overlap_along (F G : StreamExtension D) {x y : Nat → RatioInterval}
    (h : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
    (ox : RatioInterval.Sequence.Ordered x) (oy : RatioInterval.Sequence.Ordered y)
    (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) D)
    (e : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap (F.along x) (G.along y) :=
  fun n => (RatioInterval.Sequence.common_inside (ox n) (oy n) (e n)).elim (fun p hp =>
    have o : Ordered (point p) := FiniteRatio.le_refl p
    RatioInterval.Sequence.overlap_mono (h p (inside_trans hp.left (hx n)) n)
      ((F.map n).inside (point p) (x n) o hp.left (hx n))
      ((G.map n).inside (point p) (y n) o hp.right (hy n)))

/-- The levels at which the values at an argument with widths at most `2 ^ -k` have widths at most
`2 ^ -k` themselves. For the error `ε` this is the greater of `stage ε` and the least `n` with
`2 ^ -n ≤ precision ε`; level `k` is the greatest of `j` and the numbers for `2 ^ -j`, `j ≤ k`. -/
def evalLevel (F : StreamExtension D) : Nat → Nat :=
  sampleLevel (fun ε => Nat.max (F.stage ε) (FiniteRatio.dyadicLevel (F.precision ε)))

/-- The value at the argument `x`, read at levels at which its width is at most `2 ^ -k` if `x` is
at the dyadic rate. -/
def eval (F : StreamExtension D) (x : Nat → RatioInterval) : Nat → RatioInterval :=
  sample F.evalLevel (F.along x)

/-- The value at an ordered nested sequence inside `D` with widths at most `2 ^ -k` is again an
ordered nested sequence with widths at most `2 ^ -k`. -/
theorem isDyadic_eval (F : StreamExtension D) {x : Nat → RatioInterval} (c : IsDyadic x)
    (h : ∀ n, Inside (x n) D) : IsDyadic (F.eval x) :=
  RatioInterval.Sequence.isDyadic_sample_of_modulus (F.ordered_along c.ordered h)
    (F.nested_along c.ordered c.nested h)
    (F.modulus_along c.ordered h (RatioInterval.Sequence.modulus_dyadicLevel c.rate))

/-- Stream extensions whose values overlap at the rational points of `D` have overlapping values at
overlapping arguments. -/
theorem overlap_eval (F G : StreamExtension D) {x y : Nat → RatioInterval}
    (h : ∀ p, Inside (point p) D → RatioInterval.Sequence.Overlap (F.value p) (G.value p))
    (cx : IsDyadic x) (cy : IsDyadic y) (hx : ∀ n, Inside (x n) D) (hy : ∀ n, Inside (y n) D)
    (e : RatioInterval.Sequence.Overlap x y) :
    RatioInterval.Sequence.Overlap (F.eval x) (G.eval y) :=
  RatioInterval.Sequence.overlap_sample (F.nested_along cx.ordered cx.nested hx)
    (G.nested_along cy.ordered cy.nested hy)
    (F.overlap_along G h cx.ordered cy.ordered hx hy e) _ _

/-! ### Values at rational points -/

private theorem inside_const {x : FiniteRatio} (h : Inside (point x) D) (n : Nat) :
    Inside (const x n) D := h

/-- The value at a rational point of `D` has its endpoints in order. -/
theorem ordered_value (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    RatioInterval.Sequence.Ordered (F.value x) :=
  F.ordered_along (fun _ => FiniteRatio.le_refl x) (inside_const h)

/-- The value at a rational point of `D` is nested. -/
theorem nested_value (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    Nested (F.value x) :=
  F.nested_along (RatioInterval.Sequence.isDyadic_const x).ordered
    (RatioInterval.Sequence.isDyadic_const x).nested (inside_const h)

/-- The value at every rational point of `D` has the modulus `stage`. -/
theorem modulus_value (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    Modulus F.stage (F.value x) :=
  fun ε hε k hk => FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (RatioInterval.Sequence.abs_width_of_ordered
      (F.ordered_value h k)))
    (F.narrow ε (point x) k hε (FiniteRatio.le_refl x) h
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self x))
        (FiniteRatio.le_of_lt (F.precision_pos ε hε))) hk)

/-- The value at a rational point of `D` is convergent. -/
theorem convergent_value (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    Convergent (F.value x) :=
  RatioInterval.Sequence.convergent_of_modulus (F.ordered_value h) (F.nested_value h)
    (F.modulus_value h)

/-- The value at the rational number `x`, read at the levels computed from `stage`. The levels do
not depend on `x`. -/
def stream (F : StreamExtension D) (x : FiniteRatio) : Nat → RatioInterval :=
  sample (sampleLevel F.stage) (F.value x)

/-- At every rational point of `D` the value of a stream extension is an ordered nested sequence of
intervals of width at most `2 ^ -k`. -/
theorem isDyadic_stream (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    IsDyadic (F.stream x) :=
  RatioInterval.Sequence.isDyadic_sample_of_modulus (F.ordered_value h) (F.nested_value h)
    (F.modulus_value h)

/-- The value at the constant sequence `[x, x]` overlaps the value at the rational number `x`. -/
theorem overlap_eval_const (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    RatioInterval.Sequence.Overlap (F.eval (const x)) (F.stream x) :=
  RatioInterval.Sequence.overlap_sample (F.nested_value h) (F.nested_value h)
    (RatioInterval.Sequence.overlap_self_iff.mpr (F.ordered_value h)) _ _

/-- Equal ratios have equal values at every level. -/
theorem value_congr (F : StreamExtension D) {x y : FiniteRatio} (h : Inside (point x) D)
    (e : Equivalent x y) : RatioInterval.Sequence.Same (F.value x) (F.value y) :=
  fun n => (F.map n).congr (FiniteRatio.le_refl x) h (And.intro e e)

/-! ### Continuity -/

/-- Uniform continuity with the explicit rate. If two rational points lie in one interval inside `D`
of width at most `precision ε`, every pair of endpoints of their values from `stage ε` on differs
by at most `ε`. -/
theorem value_sub_value_le (F : StreamExtension D) {ε x y : FiniteRatio} {I : RatioInterval}
    (hε : Lt zero ε) (hI : Inside I D) (w : Le I.width (F.precision ε))
    (hx : Inside (point x) I) (hy : Inside (point y) I) {n m : Nat}
    (hn : Nat.le (F.stage ε) n) (hm : Nat.le (F.stage ε) m) :
    Le ((F.value x n).upper.sub (F.value y m).lower) ε :=
  have o : Ordered I := FiniteRatio.le_trans hx.left hx.right
  FiniteRatio.le_trans
    (FiniteRatio.add_le_add (F.inside_map hn (RatioInterval.ordered_point x) hx hI).right
      (FiniteRatio.neg_le_neg (F.inside_map hm (RatioInterval.ordered_point y) hy hI).left))
    (F.narrow ε I (F.stage ε) hε o hI w (Nat.le_refl _))

/-- If `|x - y| ≤ precision ε`, the values at the rational points `x` and `y` of `D` differ by at
most `ε`: from `stage ε` on, no upper endpoint of one exceeds a lower endpoint of the other by more
than `ε`. -/
theorem value_close (F : StreamExtension D) {ε x y : FiniteRatio} (hε : Lt zero ε)
    (hx : Inside (point x) D) (hy : Inside (point y) D) (d : Le (x.sub y).abs (F.precision ε))
    {n m : Nat} (hn : Nat.le (F.stage ε) n) (hm : Nat.le (F.stage ε) m) :
    And (Le ((F.value x n).upper.sub (F.value y m).lower) ε)
      (Le ((F.value y m).upper.sub (F.value x n).lower) ε) :=
  (FiniteRatio.le_total x y).elim
    (fun l =>
      let I : RatioInterval := ⟨x, y⟩
      have hI : Inside I D := And.intro hx.left hy.right
      have w : Le I.width (F.precision ε) := FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm y x)) d)
      have px : Inside (point x) I := And.intro (FiniteRatio.le_refl x) l
      have py : Inside (point y) I := And.intro l (FiniteRatio.le_refl y)
      And.intro (F.value_sub_value_le hε hI w px py hn hm)
        (F.value_sub_value_le hε hI w py px hm hn))
    (fun l =>
      let I : RatioInterval := ⟨y, x⟩
      have hI : Inside I D := And.intro hy.left hx.right
      have w : Le I.width (F.precision ε) :=
        FiniteRatio.le_trans (FiniteRatio.le_abs_self _) d
      have py : Inside (point y) I := And.intro (FiniteRatio.le_refl y) l
      have px : Inside (point x) I := And.intro l (FiniteRatio.le_refl x)
      And.intro (F.value_sub_value_le hε hI w px py hn hm)
        (F.value_sub_value_le hε hI w py px hm hn))

end Omega.Integral.StreamExtension
