/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Operations
public import OmegaMath.Calculus.Integral.Stream.Primitive
public import OmegaMath.Calculus.Integral.Additive
public import OmegaMath.Calculus.Integral.Linear

/-!
Omega original.

Order, linearity and additivity of integrals of stream extensions. One function is at most another
at the rational points of `[a, b]` exactly when this holds for the integrals over all rational
subintervals, so two stream extensions have overlapping integrals there exactly when their values
overlap at the rational points. The two functions may live on different domains. The integral is
linear, additive at a rational cut, and lies between the length times a lower and an upper bound of
the values.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral.StreamExtension

open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point inside_trans inside_refl inside_of_same)
open RatioInterval.Sequence (IsDyadic Nested const sample shift overlap_mono)
open RatioInterval.Sequence (left_inside right_inside)

variable {D E : RatioInterval}

/-! ### Order -/

/-- Monotonicity of the integral. If at every rational point `x` of `[a, b]` and every level the
lower endpoint of `F(x)` is at most the upper endpoint of `G(x)`, the lower endpoint of every
enclosure of the integral of `F` from `a` to `b` is at most the upper endpoint of every enclosure of
that of `G`. -/
theorem lower_le_upper_enclosure (F : StreamExtension D) (G : StreamExtension E)
    {a b : FiniteRatio} (hab : Le a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E)
    (h : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (F.value x n).lower (G.value x n).upper)
    (n m : Nat) : Le (F.enclosure a b n).lower (G.enclosure a b m).upper :=
  let N := Nat.max n m
  FiniteRatio.le_trans (F.nested_enclosure hab hD n N (Nat.le_max_left n m)).left
    (FiniteRatio.le_trans
      (Integral.lower_le_upper_enclosure ((F.restrict hD).map N) ((G.restrict hE).map N) hab
        (inside_refl _) (fun x l u => h x (And.intro l u) N) N N)
      (G.nested_enclosure hab hE m N (Nat.le_max_right n m)).right)

/-- Every rational point of `[a, b]` with `a < b` lies in a subinterval `[u, v]` with `u < v` of
length at most a given `δ > 0`. -/
theorem exists_short_interval {a b x δ : FiniteRatio} (hab : Lt a b)
    (hx : Inside (point x) ⟨a, b⟩) (hδ : Lt zero δ) :
    Exists (fun u => Exists (fun v => And (And (Lt u v) (Le (v.sub u) δ))
      (And (Inside ⟨u, v⟩ ⟨a, b⟩) (Inside (point x) ⟨u, v⟩)))) :=
  (FiniteRatio.lt_or_le x b).elim
    (fun l =>
      let v := FiniteRatio.min b (x.add δ)
      have pos : Lt x v := FiniteRatio.min_elim (Lt x) l (FiniteRatio.lt_add_of_pos hδ x)
      Exists.intro x (Exists.intro v (And.intro (And.intro pos
          (FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.min_le_right _ _)))
        (And.intro (And.intro hx.left (FiniteRatio.min_le_left _ _))
          (And.intro (FiniteRatio.le_refl x) pos.left)))))
    (fun l =>
      let u := FiniteRatio.max a (x.sub δ)
      have pos : Lt u x := FiniteRatio.max_elim (fun t => Lt t x)
        (FiniteRatio.lt_of_lt_of_le hab l) (FiniteRatio.sub_lt_of_pos hδ x)
      have close : Le x (u.add δ) := FiniteRatio.le_trans
        (FiniteRatio.ge_of_equivalent (FiniteRatio.sub_add_cancel x δ))
        (FiniteRatio.add_le_add_right (FiniteRatio.le_max_right a (x.sub δ)) δ)
      Exists.intro u (Exists.intro x (And.intro (And.intro pos
          (FiniteRatio.sub_le_iff_le_add.mpr close))
        (And.intro (And.intro (FiniteRatio.le_max_left _ _) hx.right)
          (And.intro pos.left (FiniteRatio.le_refl x))))))

/-- If the integrals of `F` and `G` over all rational subintervals of `[a, b]` are in order and
`a < b`, the values of `F` and `G` at every rational point of `[a, b]` are in order. -/
private theorem value_order_of_enclosure (F : StreamExtension D) (G : StreamExtension E)
    {a b : FiniteRatio} (hab : Lt a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E)
    (h : ∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ → ∀ n,
      Le (F.enclosure u v n).lower (G.enclosure u v n).upper)
    {x : FiniteRatio} (hx : Inside (point x) ⟨a, b⟩) (n : Nat) :
    Le (F.value x n).lower (G.value x n).upper :=
  FiniteRatio.le_of_forall_dyadic (K := one) (fun k =>
    let ε := dyadic k.succ
    have hε : Lt zero ε := FiniteRatio.dyadic_pos k.succ
    have pF := F.precision_pos ε hε
    have pG := G.precision_pos ε hε
    (exists_short_interval hab hx (FiniteRatio.min_elim (Lt zero) pF pG)).elim (fun u hu =>
      hu.elim (fun v w =>
        let I : RatioInterval := ⟨u, v⟩
        let m := Nat.max n (Nat.max (F.stage ε) (G.stage ε))
        have l : Le u v := w.left.left.left
        have iD : Inside I D := inside_trans w.right.left hD
        have iE : Inside I E := inside_trans w.right.left hE
        let J := (F.map m).toFun I
        let K := (G.map m).toFun I
        have oJ : Ordered J := (F.map m).ordered I l iD
        have oK : Ordered K := (G.map m).ordered I l iE
        have sF : Nat.le (F.stage ε) m :=
          Nat.le_trans (Nat.le_max_left _ (G.stage ε)) (Nat.le_max_right n _)
        have sG : Nat.le (G.stage ε) m :=
          Nat.le_trans (Nat.le_max_right (F.stage ε) _) (Nat.le_max_right n _)
        have wJ : Le J.upper (J.lower.add ε) := FiniteRatio.sub_le_iff_le_add.mp
          (F.narrow ε I m hε l iD
            (FiniteRatio.le_trans w.left.right (FiniteRatio.min_le_left _ _)) sF)
        have wK : Le K.upper (K.lower.add ε) := FiniteRatio.sub_le_iff_le_add.mp
          (G.narrow ε I m hε l iE
            (FiniteRatio.le_trans w.left.right (FiniteRatio.min_le_right _ _)) sG)
        have hxD : Inside (point x) D := inside_trans hx hD
        have hxE : Inside (point x) E := inside_trans hx hE
        have n_le : Nat.le n m := Nat.le_max_left n _
        have fromF : Le (F.value x n).lower J.upper :=
          FiniteRatio.le_trans (F.nested_value hxD n m n_le).left
            (FiniteRatio.le_trans (F.ordered_value hxD m)
              ((F.map m).inside (point x) I (FiniteRatio.le_refl x) w.right.right iD).right)
        have toG : Le K.lower (G.value x n).upper :=
          FiniteRatio.le_trans
            ((G.map m).inside (point x) I (FiniteRatio.le_refl x) w.right.right iE).left
            (FiniteRatio.le_trans (G.ordered_value hxE m) (G.nested_value hxE n m n_le).right)
        have len : Lt zero (v.sub u) := FiniteRatio.sub_pos_iff.mpr w.left.left
        have through : Le J.lower K.upper := FiniteRatio.le_of_mul_le_mul_left len
          (FiniteRatio.le_trans
            (FiniteRatio.ge_of_equivalent (RatioInterval.point_mul_of_nonneg len.left oJ).left)
            (FiniteRatio.le_trans (F.enclosure_inside_whole l iD m).left
              (FiniteRatio.le_trans (h u v l w.right.left m)
                (FiniteRatio.le_trans (G.enclosure_inside_whole l iE m).right
                  (FiniteRatio.le_of_equivalent
                    (RatioInterval.point_mul_of_nonneg len.left oK).right)))))
        FiniteRatio.le_trans fromF (FiniteRatio.le_trans wJ
          (FiniteRatio.le_trans (FiniteRatio.add_le_add_right
              (FiniteRatio.le_trans through (FiniteRatio.le_trans wK
                (FiniteRatio.add_le_add_right toG ε))) ε)
            (FiniteRatio.le_of_equivalent (equivalent_trans (rationalRingLaws.add_assoc _ ε ε)
              (FiniteRatio.add_congr (equivalent_refl _) (equivalent_trans
                (FiniteRatio.dyadic_add_self k)
                (equivalent_symm (FiniteRatio.one_mul _)))))))))))

/-- For `a < b` the values of `F` are at most those of `G` at the rational points of `[a, b]`
exactly when the integral of `F` over every rational subinterval of `[a, b]` is at most that of `G`.
Here one sequence is at most another if at every level the lower endpoint of the first is at most
the upper endpoint of the second. -/
theorem value_le_iff_enclosure_le (F : StreamExtension D) (G : StreamExtension E)
    {a b : FiniteRatio} (hab : Lt a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E) :
    Iff (∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (F.value x n).lower (G.value x n).upper)
      (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ → ∀ n,
        Le (F.enclosure u v n).lower (G.enclosure u v n).upper) :=
  Iff.intro
    (fun h _ _ l i n => F.lower_le_upper_enclosure G l (inside_trans i hD) (inside_trans i hE)
      (fun x hx => h x (inside_trans hx i)) n n)
    (fun h _ hx n => F.value_order_of_enclosure G hab hD hE h hx n)

/-! ### Dependence on the values -/

/-- If the values of `F` and `G` overlap at every rational point of `[a, b]`, the enclosures of
their integrals from `a` to `b` overlap at all pairs of levels. -/
theorem overlap_enclosure (F : StreamExtension D) (G : StreamExtension E) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E)
    (h : ∀ x, Inside (point x) ⟨a, b⟩ → RatioInterval.Sequence.Overlap (F.value x) (G.value x))
    (n m : Nat) : RatioInterval.Overlap (F.enclosure a b n) (G.enclosure a b m) :=
  And.intro (F.lower_le_upper_enclosure G hab hD hE (fun x hx k => (h x hx k).left) n m)
    (G.lower_le_upper_enclosure F hab hE hD (fun x hx k => (h x hx k).right) m n)

/-- The integral depends only on the values at rational points: if these overlap on `[a, b]`, the
integrals from `a` to `b` overlap at every level. -/
theorem integral_unique (F : StreamExtension D) (G : StreamExtension E) {a b : FiniteRatio}
    (hab : Le a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E)
    (h : ∀ x, Inside (point x) ⟨a, b⟩ →
      RatioInterval.Sequence.Overlap (F.value x) (G.value x)) :
    RatioInterval.Sequence.Overlap (F.integral a b) (G.integral a b) :=
  fun _ => F.overlap_enclosure G hab hD hE h _ _

/-- For `a < b` the values of `F` and `G` overlap at the rational points of `[a, b]` exactly when
their integrals over all rational subintervals of `[a, b]` overlap. -/
theorem overlap_value_iff (F : StreamExtension D) (G : StreamExtension E) {a b : FiniteRatio}
    (hab : Lt a b) (hD : Inside ⟨a, b⟩ D) (hE : Inside ⟨a, b⟩ E) :
    Iff (∀ x, Inside (point x) ⟨a, b⟩ →
        RatioInterval.Sequence.Overlap (F.value x) (G.value x))
      (∀ u v, Le u v → Inside ⟨u, v⟩ ⟨a, b⟩ →
        RatioInterval.Sequence.Overlap (F.enclosure u v) (G.enclosure u v)) :=
  Iff.intro
    (fun h _ _ l i n => F.overlap_enclosure G l (inside_trans i hD) (inside_trans i hE)
      (fun x hx => h x (inside_trans hx i)) n n)
    (fun h x hx n => And.intro
      ((F.value_le_iff_enclosure_le G hab hD hE).mpr (fun u v l i k => (h u v l i k).left) x hx n)
      ((G.value_le_iff_enclosure_le F hab hE hD).mpr (fun u v l i k => (h u v l i k).right)
        x hx n))

/-! ### Bounds -/

private theorem enclosure_const (c a b : FiniteRatio) (hab : Le a b) (n : Nat) :
    Inside ((constant ⟨a, b⟩ c).enclosure a b n) (point ((b.sub a).mul c)) :=
  inside_trans ((constant ⟨a, b⟩ c).enclosure_inside_whole hab (inside_refl _) n)
    (inside_of_same (RatioInterval.point_mul_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr hab)
      (RatioInterval.ordered_point c)))

/-- If no upper endpoint of a value of `F` on `[a, b]` is below `m`, no upper endpoint of an
enclosure of the integral from `a` to `b` is below `(b - a) m`. -/
theorem length_mul_le_integral (F : StreamExtension D) {a b m : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le m (F.value x n).upper) (n : Nat) :
    Le ((b.sub a).mul m) (F.enclosure a b n).upper :=
  FiniteRatio.le_trans (enclosure_const m a b hab n).left
    ((constant ⟨a, b⟩ m).lower_le_upper_enclosure F hab (inside_refl _) hD h n n)

/-- If no lower endpoint of a value of `F` on `[a, b]` is above `M`, no lower endpoint of an
enclosure of the integral from `a` to `b` is above `(b - a) M`. -/
theorem integral_le_length_mul (F : StreamExtension D) {a b M : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D)
    (h : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (F.value x n).lower M) (n : Nat) :
    Le (F.enclosure a b n).lower ((b.sub a).mul M) :=
  FiniteRatio.le_trans (F.lower_le_upper_enclosure (constant ⟨a, b⟩ M) hab hD (inside_refl _) h n n)
    (enclosure_const M a b hab n).right

/-- If the values of `F` at the rational points of `[a, b]` lie between `m` and `M`, the integral
from `a` to `b` overlaps the interval from `(b - a) m` to `(b - a) M` at every level. -/
theorem integral_bounds (F : StreamExtension D) {a b m M : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (h : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n,
      RatioInterval.Overlap (F.value x n) ⟨m, M⟩) (k : Nat) :
    RatioInterval.Overlap (F.integral a b k) ⟨(b.sub a).mul m, (b.sub a).mul M⟩ :=
  And.intro (F.integral_le_length_mul hab hD (fun x hx n => (h x hx n).left) _)
    (F.length_mul_le_integral hab hD (fun x hx n => (h x hx n).right) _)

/-! ### Linearity -/

/-- At every level the enclosure of the integral of a sum equals the sum of the enclosures. -/
theorem enclosure_add (F G : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : RatioInterval.Sequence.Same ((F.add G).enclosure a b)
      (RatioInterval.Sequence.add (F.enclosure a b) (G.enclosure a b)) :=
  fun n => Integral.enclosure_add (F.map n) (G.map n) hab hD n

/-- At every level the enclosure of the integral of the multiple by `c`, of either sign, equals the
multiple of the enclosure. -/
theorem enclosure_smul (c : FiniteRatio) (F : StreamExtension D) (a b : FiniteRatio) :
    RatioInterval.Sequence.Same ((F.smul c).enclosure a b)
      (RatioInterval.Sequence.mul (const c) (F.enclosure a b)) :=
  fun n => Integral.enclosure_smul c (F.map n) a b n

/-- At every level the enclosure of the integral of the negative equals the negative of the
enclosure. -/
theorem enclosure_neg (F : StreamExtension D) (a b : FiniteRatio) :
    RatioInterval.Sequence.Same (F.neg.enclosure a b)
      (RatioInterval.Sequence.neg (F.enclosure a b)) :=
  fun _ => RatioInterval.sum_rel (fun I J => Same I J.neg)
    (And.intro (equivalent_symm FiniteRatio.neg_zero) (equivalent_symm FiniteRatio.neg_zero))
    (fun _ _ _ _ h g => And.intro
      (equivalent_trans (FiniteRatio.add_congr h.left g.left)
        (equivalent_symm (rationalRingLaws.neg_add _ _)))
      (equivalent_trans (FiniteRatio.add_congr h.right g.right)
        (equivalent_symm (rationalRingLaws.neg_add _ _)))) _
    (fun _ _ => RatioInterval.same_trans (RatioInterval.mul_comm _ _)
      (RatioInterval.same_trans (RatioInterval.neg_mul _ _)
        (RatioInterval.neg_congr (RatioInterval.mul_comm _ _))))

/-- The integral of a sum overlaps the sum of the integrals, read one level later as the sum of two
streams, and that sum is again a stream of width at most `2 ^ -k`. -/
theorem integral_add (F G : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (F.integral a b))
      (sample (shift Nat.one) (G.integral a b))
    And (IsDyadic total) (RatioInterval.Sequence.Overlap ((F.add G).integral a b) total) :=
  have nF := F.nested_enclosure hab hD
  have nG := G.nested_enclosure hab hD
  have e : RatioInterval.Sequence.Overlap ((F.add G).enclosure a b)
      (RatioInterval.Sequence.add (F.enclosure a b) (G.enclosure a b)) :=
    RatioInterval.Sequence.overlap_congr (fun _ => RatioInterval.same_refl _)
      (F.enclosure_add G hab hD) (RatioInterval.Sequence.overlap_self_iff.mpr
        ((F.add G).ordered_enclosure a b))
  have all : ∀ n i j : Nat, RatioInterval.Overlap ((F.add G).enclosure a b n)
      ((F.enclosure a b i).add (G.enclosure a b j)) := fun n i j =>
    let M := Nat.max n (Nat.max i j)
    overlap_mono (e M)
      ((F.add G).nested_enclosure hab hD n M (Nat.le_max_left _ _))
      (RatioInterval.inside_add
        (nF i M (Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_right n _)))
        (nG j M (Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right n _))))
  And.intro (RatioInterval.Sequence.isDyadic_add (F.isDyadic_integral hab hD)
    (G.isDyadic_integral hab hD)) (fun _ => all _ _ _)

/-- The integral of the multiple of a stream extension by a rational number `c` overlaps the
multiple of its integral by `c`, at every level. -/
theorem integral_smul (c : FiniteRatio) (F : StreamExtension D) {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) : RatioInterval.Sequence.Overlap ((F.smul c).integral a b)
      (RatioInterval.Sequence.mul (const c) (F.integral a b)) :=
  (F.smul c).overlap_integral hab hD
    (J := RatioInterval.Sequence.mul (const c) (F.enclosure a b))
    (fun _ m l => RatioInterval.mul_inside (RatioInterval.ordered_point c)
      (F.ordered_enclosure a b m) (inside_refl _) (F.nested_enclosure hab hD _ m l))
    (RatioInterval.Sequence.overlap_congr (fun _ => RatioInterval.same_refl _)
      (F.enclosure_smul c a b) (RatioInterval.Sequence.overlap_self_iff.mpr
        ((F.smul c).ordered_enclosure a b)))
    (RatioInterval.Sequence.sampleLevel (F.level a b))

/-- The integral of the negative equals the negative of the integral at every level. -/
theorem integral_neg (F : StreamExtension D) (a b : FiniteRatio) :
    RatioInterval.Sequence.Same (F.neg.integral a b)
      (RatioInterval.Sequence.neg (F.integral a b)) :=
  fun _ => F.enclosure_neg a b _

/-! ### Additivity at a cut -/

/-- For rational `a ≤ c ≤ b` every enclosure of the integral from `a` to `b` overlaps the sum of
every enclosure of the integral from `a` to `c` and every enclosure of that from `c` to `b`. -/
theorem overlap_enclosure_cut (F : StreamExtension D) {a c b : FiniteRatio} (hac : Le a c)
    (hcb : Le c b) (hD : Inside ⟨a, b⟩ D) (n i j : Nat) : RatioInterval.Overlap
      (F.enclosure a b n) ((F.enclosure a c i).add (F.enclosure c b j)) :=
  let M := Nat.max n (Nat.max i j)
  have leftD : Inside ⟨a, c⟩ D := And.intro hD.left (FiniteRatio.le_trans hcb hD.right)
  have rightD : Inside ⟨c, b⟩ D := And.intro (FiniteRatio.le_trans hD.left hac) hD.right
  overlap_mono (Integral.overlap_enclosure_cut (F.map M) hac hcb hD M M M)
    (F.nested_enclosure (FiniteRatio.le_trans hac hcb) hD n M (Nat.le_max_left _ _))
    (RatioInterval.inside_add
      (F.nested_enclosure hac leftD i M
        (Nat.le_trans (Nat.le_max_left i j) (Nat.le_max_right n _)))
      (F.nested_enclosure hcb rightD j M
        (Nat.le_trans (Nat.le_max_right i j) (Nat.le_max_right n _))))

/-- Additivity of the integral at a rational cut point `a ≤ c ≤ b`: the integral from `a` to `b`
overlaps the sum of the integrals from `a` to `c` and from `c` to `b`, read one level later as the
sum of two streams, and that sum is again a stream of width at most `2 ^ -k`. -/
theorem integral_cut (F : StreamExtension D) {a c b : FiniteRatio} (hac : Le a c) (hcb : Le c b)
    (hD : Inside ⟨a, b⟩ D) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (F.integral a c))
      (sample (shift Nat.one) (F.integral c b))
    And (IsDyadic total) (RatioInterval.Sequence.Overlap (F.integral a b) total) :=
  And.intro (RatioInterval.Sequence.isDyadic_add
      (F.isDyadic_integral hac (And.intro hD.left (FiniteRatio.le_trans hcb hD.right)))
      (F.isDyadic_integral hcb (And.intro (FiniteRatio.le_trans hD.left hac) hD.right)))
    (fun _ => F.overlap_enclosure_cut hac hcb hD _ _ _)

end Omega.Integral.StreamExtension
