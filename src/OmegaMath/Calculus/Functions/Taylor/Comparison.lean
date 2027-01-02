/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Ball
public import OmegaMath.Calculus.Functions.PrimitiveRules
public import OmegaMath.Calculus.Integral.Stream.Linear
public import OmegaMath.Calculus.Integral.Stream.Rational

/-!
Omega original.

Comparison of functions through their derivatives. An inequality between two derivatives holds on an
interval exactly when it holds between the increments of the two functions; in particular a function
is nondecreasing exactly when its derivative is nonnegative. If the derivative of `U` is `q w`,
where `w` is the derivative of `W` and has constant sign, and all values of `q` lie in `J`, then the
increment of `U` lies in `J` times the increment of `W`.

An order `I ≤ J` between two interval sequences is stated at every level: the lower endpoint of
`I n` is at most the upper endpoint of `J n`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (equivalent_symm)

/-- The product of `I` with a point of `J` lies in the product of `J` and `I`. -/
theorem point_mul_inside_mul {c : FiniteRatio} {J : RatioInterval} (h : Mem c J)
    (I : RatioInterval) : Inside ((point c).mul I) (J.mul I) :=
  mul_inside_of_hull
    (fun _ m => mem_congr (equivalent_symm (mem_point_iff.mp m)) h)
    (fun _ m => m)

end Omega.RatioInterval

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero equivalent_refl equivalent_symm)
open RatioInterval (Inside Ordered Overlap Mem Same point inside_trans inside_refl same_symm
  same_trans)
open RatioInterval.Sequence (Convergent Nested left_inside right_inside)

namespace StreamExtension

variable {D D' K : RatioInterval}

/-- Differences of convergent sequences are convergent. -/
theorem convergent_sub {U : FiniteRatio → Nat → RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (c : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (U x)) :
    Convergent (RatioInterval.Sequence.add (U b) (RatioInterval.Sequence.neg (U a))) :=
  (c b (right_inside hab)).add (c a (left_inside hab)).neg

/-- If `U` is a primitive of `F`, then `c U` is a primitive of `c F`. -/
theorem Primitive.smul {F : StreamExtension D} {U : FiniteRatio → Nat → RatioInterval}
    (c : FiniteRatio) (o : ∀ x, Inside (point x) K → RatioInterval.Sequence.Ordered (U x))
    (h : F.Primitive U K) :
    (F.smul c).Primitive (fun x n => (point c).mul (U x n)) K :=
  fun x y l g n =>
    have ox := o x (inside_trans (left_inside l) g) n
    have oy := o y (inside_trans (right_inside l) g) n
    RatioInterval.overlap_congr
      (same_trans (RatioInterval.point_mul_add c oy
          ((RatioInterval.ordered_neg_iff _).mpr ox))
        (RatioInterval.add_congr (RatioInterval.same_refl _) (RatioInterval.mul_neg _ _)))
      (same_trans (same_symm (RatioInterval.mul_assoc _ _ _))
        (same_trans (RatioInterval.mul_congr (RatioInterval.mul_comm _ _)
          (RatioInterval.same_refl _)) (RatioInterval.mul_assoc _ _ _)))
      (RatioInterval.overlap_mul ((RatioInterval.overlap_self_iff _).mpr
        (RatioInterval.ordered_point c)) (h x y l g n))

/-- Let `F` and `G` be derivatives of `U` and `V` on `[a, b]`. If `F ≤ G` at the rational points of
`[a, b]`, then `U(b) - U(a) ≤ V(b) - V(a)`. -/
theorem Primitive.difference_le {F : StreamExtension D} {G : StreamExtension D'}
    {U V : FiniteRatio → Nat → RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (hD' : Inside ⟨a, b⟩ D')
    (cU : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (U x))
    (cV : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (V x)) (h : F.Primitive U ⟨a, b⟩)
    (g : G.Primitive V ⟨a, b⟩)
    (l : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (F.value x n).lower (G.value x n).upper)
    (n : Nat) :
    Le ((U b n).add (U a n).neg).lower ((V b n).add (V a n).neg).upper :=
  have nU := (convergent_sub hab cU).nested
  have nV := (convergent_sub hab cV).nested
  RatioInterval.Sequence.order_trans_of_convergent nU (G.convergent_enclosure hab hD') nV
    (RatioInterval.Sequence.order_trans_of_convergent nU (F.convergent_enclosure hab hD)
      (G.nested_enclosure hab hD') (fun m => (F.overlap_primitive_levels hab hD cU h m m m).right)
      (fun m => lower_le_upper_enclosure F G hab hD hD' l m m))
    (fun m => (G.overlap_primitive_levels hab hD' cV g m m m).left) n

/-- Let `F` and `G` be derivatives of `U` and `V` on an interval `K` of positive length. Then
`F ≤ G` at the rational points of `K` exactly when `U(y) - U(x) ≤ V(y) - V(x)` for all rational
`x ≤ y` in `K`. -/
theorem primitive_le_iff {F : StreamExtension D} {G : StreamExtension D'}
    {U V : FiniteRatio → Nat → RatioInterval} (positive : Lt K.lower K.upper)
    (hD : Inside K D) (hD' : Inside K D')
    (cU : ∀ x, Inside (point x) K → Convergent (U x))
    (cV : ∀ x, Inside (point x) K → Convergent (V x)) (h : F.Primitive U K)
    (g : G.Primitive V K) :
    Iff (∀ x, Inside (point x) K → ∀ n, Le (F.value x n).lower (G.value x n).upper)
      (∀ x y, Le x y → Inside ⟨x, y⟩ K → ∀ n,
        Le ((U y n).add (U x n).neg).lower ((V y n).add (V x n).neg).upper) :=
  Iff.intro
    (fun l _ _ hxy i => (h.restrict i).difference_le hxy (inside_trans i hD) (inside_trans i hD')
      (fun z hz => cU z (inside_trans hz i)) (fun z hz => cV z (inside_trans hz i))
      (g.restrict i) (fun z hz => l z (inside_trans hz i)))
    (fun l => (value_le_iff_enclosure_le F G positive hD hD').mpr (fun x y hxy i =>
      have cU' := fun z hz => cU z (inside_trans hz i)
      have cV' := fun z hz => cV z (inside_trans hz i)
      have iF := inside_trans i hD
      have iG := inside_trans i hD'
      RatioInterval.Sequence.order_trans_of_convergent (F.nested_enclosure hxy iF)
        (convergent_sub hxy cV') (G.nested_enclosure hxy iG)
        (RatioInterval.Sequence.order_trans_of_convergent (F.nested_enclosure hxy iF)
          (convergent_sub hxy cU') (convergent_sub hxy cV').nested
          (fun m => (F.overlap_primitive_levels hxy iF cU' (h.restrict i) m m m).left)
          (l x y hxy i))
        (fun m => (G.overlap_primitive_levels hxy iG cV' (g.restrict i) m m m).right)))

/-- A function is nondecreasing on an interval `K` of positive length exactly when its derivative is
nonnegative at the rational points of `K`. -/
theorem primitive_nonneg_iff {F : StreamExtension D} {U : FiniteRatio → Nat → RatioInterval}
    (positive : Lt K.lower K.upper) (hD : Inside K D)
    (cU : ∀ x, Inside (point x) K → Convergent (U x)) (h : F.Primitive U K) :
    Iff (∀ x, Inside (point x) K → ∀ n, Le zero (F.value x n).upper)
      (∀ x y, Le x y → Inside ⟨x, y⟩ K → ∀ n, Le zero ((U y n).add (U x n).neg).upper) :=
  have flat : (constant D zero).Primitive (fun _ => RatioInterval.Sequence.const zero) K :=
    fun x y _ _ _ => RatioInterval.overlap_congr
      (same_symm (RatioInterval.Sequence.sub_zero_same (point zero)))
      (same_trans (RatioInterval.Sequence.point_congr (equivalent_symm
        (FiniteRatio.mul_zero (y.sub x)))) (same_symm (point_mul_point _ _)))
      ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_point zero))
  have e : Equivalent (zero.add zero.neg) zero := FiniteRatio.sub_self zero
  Iff.trans (primitive_le_iff positive hD hD
      (fun _ _ => RatioInterval.Sequence.convergent_const zero) cU flat h)
    (Iff.intro
      (fun l x y hxy i n => FiniteRatio.le_congr e (equivalent_refl _) (l x y hxy i n))
      (fun l x y hxy i n => FiniteRatio.le_congr (equivalent_symm e) (equivalent_refl _)
        (l x y hxy i n)))

/-- The function has constant sign on `[a, b]`: it is nonnegative at all rational points, or
nonpositive at all rational points. -/
def ConstantSign (w : StreamExtension D) (a b : FiniteRatio) : Prop :=
  Or (∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le zero (w.value x n).upper)
    (∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Le (w.value x n).lower zero)

private theorem mul_order {I I' w : RatioInterval} {p r s : FiniteRatio} (hr : Mem r I)
    (hs : Mem s I') (hp : Mem p w) (l : Le (r.mul p) (s.mul p)) :
    Le (I.mul w).lower (I'.mul w).upper :=
  FiniteRatio.le_trans ((RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul I w)).mp
      (RatioInterval.mem_mul hr hp)).left
    (FiniteRatio.le_trans l ((RatioInterval.mem_iff_of_ordered
      (RatioInterval.ordered_mul I' w)).mp (RatioInterval.mem_mul hs hp)).right)

/-- The mean value theorem with a weight. Let `w` be the derivative of `W` on `[a, b]` and let it
have constant sign there, and let `q w` be the derivative of `U`. If the interval `J` contains the
values of `q` at the rational points of `[a, b]`, then `U(b) - U(a)` lies in
`J (W(b) - W(a))`. -/
theorem Primitive.difference_overlap_mul {q w : StreamExtension D}
    {U W : FiniteRatio → Nat → RatioInterval} {a b : FiniteRatio} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (cU : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (U x))
    (cW : ∀ x, Inside (point x) ⟨a, b⟩ → Convergent (W x))
    (h : (q.mul w).Primitive U ⟨a, b⟩) (g : w.Primitive W ⟨a, b⟩) (s : w.ConstantSign a b)
    {J : RatioInterval} (m : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n, Overlap (q.value x n) J)
    (n : Nat) :
    Overlap ((U b n).add (U a n).neg) (J.mul ((W b n).add (W a n).neg)) :=
  have ia := left_inside hab
  have ib := right_inside hab
  have oW := fun x hx => (cW x hx).ordered
  have cw (c : FiniteRatio) : ∀ x, Inside (point x) ⟨a, b⟩ →
      Convergent (fun n => (point c).mul (W x n)) :=
    fun x hx => (RatioInterval.Sequence.convergent_const c).mul (cW x hx)
  have within {c : FiniteRatio} (hc : Mem c J) :
      Inside (((point c).mul (W b n)).add ((point c).mul (W a n)).neg)
        (J.mul ((W b n).add (W a n).neg)) :=
    inside_trans (RatioInterval.inside_of_same (same_symm
        (same_trans (RatioInterval.point_mul_add c (oW b ib n)
            ((RatioInterval.ordered_neg_iff _).mpr (oW a ia n)))
          (RatioInterval.add_congr (RatioInterval.same_refl _) (RatioInterval.mul_neg _ _)))))
      (RatioInterval.point_mul_inside_mul hc _)
  have above {c : FiniteRatio} (hc : Mem c J) (l : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n,
      Le ((q.value x n).mul (w.value x n)).lower ((point c).mul (w.value x n)).upper) :
      Le ((U b n).add (U a n).neg).lower (J.mul ((W b n).add (W a n).neg)).upper :=
    FiniteRatio.le_trans (Primitive.difference_le (G := w.smul c) hab hD hD cU (cw c) h
      (g.smul c oW) l n) (within hc).right
  have below {c : FiniteRatio} (hc : Mem c J) (l : ∀ x, Inside (point x) ⟨a, b⟩ → ∀ n,
      Le ((point c).mul (w.value x n)).lower ((q.value x n).mul (w.value x n)).upper) :
      Le (J.mul ((W b n).add (W a n).neg)).lower ((U b n).add (U a n).neg).upper :=
    FiniteRatio.le_trans (within hc).left (Primitive.difference_le (F := w.smul c) hab hD hD
      (cw c) cU (g.smul c oW) h l n)
  have low : Mem J.lower J := RatioInterval.mem_lower J
  have high : Mem J.upper J := RatioInterval.mem_upper J
  s.elim
    (fun p => And.intro
      (above high (fun x hx n => mul_order (RatioInterval.mem_lower _) (RatioInterval.mem_point _)
        (RatioInterval.mem_upper _)
        (FiniteRatio.mul_le_mul_of_nonneg_right (p x hx n) (m x hx n).left)))
      (below low (fun x hx n => mul_order (RatioInterval.mem_point _) (RatioInterval.mem_upper _)
        (RatioInterval.mem_upper _)
        (FiniteRatio.mul_le_mul_of_nonneg_right (p x hx n) (m x hx n).right))))
    (fun p => And.intro
      (above low (fun x hx n => mul_order (RatioInterval.mem_upper _) (RatioInterval.mem_point _)
        (RatioInterval.mem_lower _)
        (FiniteRatio.mul_le_mul_of_nonpos_right (p x hx n) (m x hx n).right)))
      (below high (fun x hx n => mul_order (RatioInterval.mem_point _) (RatioInterval.mem_lower _)
        (RatioInterval.mem_lower _)
        (FiniteRatio.mul_le_mul_of_nonpos_right (p x hx n) (m x hx n).left))))

end StreamExtension

end Omega.Integral
