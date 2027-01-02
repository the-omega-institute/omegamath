/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Taylor.Divided

/-!
Omega original.

The Taylor formula for stream functions. Let `G 0, …, G n` be the divided derivatives of `G 0` on
`K`, and let `x` and `x + h` lie in `K`, where `h` may be negative. The error of the Taylor
polynomial with terms below order `n` is the integral of `G n (y) n (x + h - y) ^ (n - 1)` from `x`
to `x + h`, and it lies in `h ^ n J` for every interval `J` that contains the values of `G n`
between `x` and `x + h`.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence

open FiniteRatio (equivalent_refl)

/-- A sequence with the same endpoints as a convergent sequence is convergent. -/
theorem convergent_congr {I J : Nat → RatioInterval} (e : Same I J)
    (c : Convergent I) : Convergent J where
  ordered n := FiniteRatio.le_congr (e n).left (e n).right (c.ordered n)
  nested k m l := RatioInterval.inside_congr (e m) (e k) (c.nested k m l)
  shrinks ε hε := (c.shrinks ε hε).elim (fun m hm => Exists.intro m (FiniteRatio.le_congr
    (FiniteRatio.add_congr (e m).right (FiniteRatio.neg_congr (e m).left)) (equivalent_refl ε) hm))

end Omega.RatioInterval.Sequence

namespace Omega.Integral

open Omega.Polynomial (Variables prove e0 e1 e2)
open FiniteRatio (Le Lt Equivalent zero one natDiv equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Overlap Mem Same point inside_trans inside_refl same_symm
  same_trans same_refl)
open RatioInterval.Sequence (Convergent Nested left_inside right_inside)
open RatioPolynomial (ratios ratiosLaws intervalPow)

namespace StreamExtension

variable {D K : RatioInterval}

/-- The error of the Taylor polynomial with terms below order `n` at `x` for the step `h`: the value
`G 0 (x + h)` minus the sum of `G k (x) h ^ k` over `k < n`, at every level. -/
def taylorError (G : Nat → StreamExtension D) (n : Nat) (x h : FiniteRatio) : Nat → RatioInterval :=
  fun m => ((G Nat.zero).value (x.add h) m).add (taylorSum G n m (point x) (point h)).neg

private theorem pow_zero_step {q : FiniteRatio} (h : Equivalent q zero) (n : Nat) :
    Equivalent (ratios.pow q n.succ) zero :=
  equivalent_trans (FiniteRatio.mul_congr h (equivalent_refl _)) (FiniteRatio.zero_mul _)

private theorem mem_centred_self (G : Nat → StreamExtension D) {b : FiniteRatio}
    (hb : Inside (point b) D) (n m : Nat) :
    Mem ((G Nat.zero).value b m).lower ((centred G b n.succ).value b m) :=
  Nat.rec (motive := fun n => Mem ((G Nat.zero).value b m).lower
      ((centred G b n.succ).value b m))
    (RatioInterval.mem_congr (equivalent_trans (ratiosLaws.zero_add _) (ratiosLaws.mul_one _))
      (mem_value_add (F := constant D zero) (G := (G Nat.zero).mul (constant D one)) hb
        (RatioInterval.mem_point zero)
        (RatioInterval.mem_mul (RatioInterval.mem_lower _) (RatioInterval.mem_point one))))
    (fun k ih => RatioInterval.mem_congr (equivalent_trans
        (FiniteRatio.add_congr (equivalent_refl _) (equivalent_trans (FiniteRatio.mul_congr
          (equivalent_refl ((G k.succ).value b m).lower)
          (pow_zero_step (FiniteRatio.sub_self b) k)) (FiniteRatio.mul_zero _)))
        (ratiosLaws.add_zero _))
      (mem_value_add (F := centred G b k.succ) (G := (G k.succ).mul (power D b k.succ)) hb ih
        (RatioInterval.mem_mul (RatioInterval.mem_lower _) (RatioInterval.mem_of_same
          (same_symm (value_power b b k.succ m)) (RatioInterval.mem_point _))))) n

private theorem value_centred_step (G : Nat → StreamExtension D) (n m : Nat) (x h : FiniteRatio) :
    Same ((centred G (x.add h) n).value x m) (taylorSum G n m (point x) (point h)) :=
  have e : Equivalent ((x.add h).sub x) h :=
    prove rationalRing rationalRingLaws (.cons x (.cons h (Variables.nil rationalRing)))
      (.sub (.add e0 e1) e0) e1 rfl
  Eq.subst (motive := fun J => Same J (taylorSum G n m (point x) (point h)))
    (toFun_centred G (x.add h) n m (point x)).symm
    (taylorSum_congr G n m (point x) (RatioInterval.Sequence.point_congr e))

/-- The error of the Taylor polynomial with terms below an order `n > 0` is the increment of the
Taylor polynomial read at `x + h` when its centre moves from `x` to `x + h`. -/
theorem overlap_taylorError_centred (G : Nat → StreamExtension D) (n : Nat) {x h : FiniteRatio}
    (hx : Inside (point x) D) (hh : Inside (point (x.add h)) D) :
    RatioInterval.Sequence.Overlap (taylorError G n.succ x h)
      (RatioInterval.Sequence.add ((centred G (x.add h) n.succ).value (x.add h))
        (RatioInterval.Sequence.neg ((centred G (x.add h) n.succ).value x))) :=
  fun m => RatioInterval.overlap_add
    (RatioInterval.overlap_of_mem ((G Nat.zero).ordered_value hh m)
      ((centred G (x.add h) n.succ).ordered_value hh m) (RatioInterval.mem_lower _)
      (mem_centred_self G hh n m))
    (RatioInterval.overlap_neg_iff.mpr (RatioInterval.overlap_congr
      (value_centred_step G n.succ m x h) (same_refl _)
      ((RatioInterval.overlap_self_iff _).mpr
        ((centred G (x.add h) n.succ).ordered_value hx m))))

/-- The error of a Taylor polynomial is an ordered nested sequence of intervals with arbitrarily
small widths. -/
theorem convergent_taylorError (G : Nat → StreamExtension D) (n : Nat) {x h : FiniteRatio}
    (hx : Inside (point x) D) (hh : Inside (point (x.add h)) D) :
    Convergent (taylorError G n x h) :=
  RatioInterval.Sequence.convergent_congr (fun m => RatioInterval.add_congr (same_refl _)
      (RatioInterval.neg_congr (value_centred_step G n m x h)))
    (((G Nat.zero).convergent_value hh).add
      ((centred G (x.add h) n).convergent_value hx).neg)

/-- An interval that contains the value of a stream extension at a rational point has its endpoints
in order. -/
theorem ordered_of_overlap (F : StreamExtension D) {x : FiniteRatio} (hx : Inside (point x) D)
    {J : RatioInterval} (h : ∀ n, Overlap (F.value x n) J) : Ordered J :=
  RatioInterval.Sequence.order_trans_of_convergent
    (I := RatioInterval.Sequence.const J.lower) (K := RatioInterval.Sequence.const J.upper)
    (RatioInterval.Sequence.convergent_const J.lower).nested (F.convergent_value hx)
    (RatioInterval.Sequence.convergent_const J.upper).nested (fun n => (h n).right)
    (fun n => (h n).left) Nat.zero

/-! ### The sign of the weight -/

private theorem pow_nonneg {q : FiniteRatio} (h : Le zero q) (n : Nat) :
    Le zero (ratios.pow q n) :=
  Nat.rec (motive := fun n => Le zero (ratios.pow q n))
    (FiniteRatio.le_of_lt FiniteRatio.zero_lt_one)
    (fun _ ih => FiniteRatio.mul_nonneg h ih) n

private theorem pow_sign (n : Nat) :
    Or (∀ q, Le q zero → Le zero (ratios.pow q n)) (∀ q, Le q zero → Le (ratios.pow q n) zero) :=
  Nat.rec (motive := fun n => Or (∀ q, Le q zero → Le zero (ratios.pow q n))
      (∀ q, Le q zero → Le (ratios.pow q n) zero))
    (Or.inl (fun _ _ => FiniteRatio.le_of_lt FiniteRatio.zero_lt_one))
    (fun _ ih => ih.symm.imp
      (fun h q hq => FiniteRatio.le_congr (FiniteRatio.mul_zero q) (equivalent_refl _)
        (FiniteRatio.mul_le_mul_of_nonpos_left hq (h q hq)))
      (fun h q hq => FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.mul_zero q)
        (FiniteRatio.mul_le_mul_of_nonpos_left hq (h q hq)))) n

/-- The function `y ↦ n (b - y) ^ (n - 1)` has constant sign on `[x, y]` if `b` does not lie
strictly between `x` and `y`. -/
theorem constantSign_weight (b : FiniteRatio) (n : Nat) {x y : FiniteRatio}
    (h : Or (Le y b) (Le b x)) : (weight D b n).ConstantSign x y :=
  have zle : Le zero zero := FiniteRatio.le_refl zero
  have scale {k : Nat} {r : FiniteRatio} (hr : Le zero r) :
      Le zero ((natDiv k.succ Nat.one).mul r) :=
    FiniteRatio.mul_nonneg (FiniteRatio.natDiv_nonneg _ _) hr
  have scale' {k : Nat} {r : FiniteRatio} (hr : Le r zero) :
      Le ((natDiv k.succ Nat.one).mul r) zero :=
    FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.mul_zero (natDiv k.succ Nat.one))
      (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.natDiv_nonneg _ _) hr)
  have rate : Or (∀ z, Inside (point z) ⟨x, y⟩ → Le zero (powerRate (b.sub z) n))
      (∀ z, Inside (point z) ⟨x, y⟩ → Le (powerRate (b.sub z) n) zero) :=
    Nat.casesOn (motive := fun n => Or
        (∀ z, Inside (point z) ⟨x, y⟩ → Le zero (powerRate (b.sub z) n))
        (∀ z, Inside (point z) ⟨x, y⟩ → Le (powerRate (b.sub z) n) zero)) n
      (Or.inl (fun _ _ => zle))
      (fun k => h.elim
        (fun l => Or.inl (fun _ hz => scale (pow_nonneg
          (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_trans hz.right l)) k)))
        (fun l =>
          have below {z : FiniteRatio} (hz : Inside (point z) ⟨x, y⟩) : Le (b.sub z) zero :=
            FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.sub_self z)
              (FiniteRatio.add_le_add (FiniteRatio.le_trans l hz.left) (FiniteRatio.le_refl _))
          (pow_sign k).imp (fun s _ hz => scale (s _ (below hz)))
            (fun s _ hz => scale' (s _ (below hz)))))
  rate.imp
    (fun r z hz m => FiniteRatio.le_congr (equivalent_refl _)
      (equivalent_symm (value_weight b z n m).right) (r z hz))
    (fun r z hz m => FiniteRatio.le_congr (equivalent_symm (value_weight b z n m).left)
      (equivalent_refl _) (r z hz))

/-! ### The formula -/

private theorem power_ends (n m : Nat) (x h : FiniteRatio) :
    And (Same ((power D (x.add h) n.succ).value (x.add h) m) (point zero))
      (Same ((power D (x.add h) n.succ).value x m) (point (ratios.pow h n.succ))) :=
  have e : Equivalent ((x.add h).sub x) h :=
    prove rationalRing rationalRingLaws (.cons x (.cons h (Variables.nil rationalRing)))
      (.sub (.add e0 e1) e0) e1 rfl
  And.intro
    (same_trans (value_power _ _ n.succ m) (RatioInterval.Sequence.point_congr
      (pow_zero_step (FiniteRatio.sub_self (x.add h)) n)))
    (same_trans (value_power _ _ n.succ m) (RatioInterval.Sequence.point_congr
      (ratiosLaws.pow_congr e n.succ)))

private theorem centred_overlap {G : Nat → StreamExtension D} {n : Nat} (hK : Inside K D)
    (c : DividedDerivatives G n.succ K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((G n.succ).value y i) J) (m : Nat) :
    Overlap (((centred G (x.add h) n.succ).value (x.add h) m).add
        ((centred G (x.add h) n.succ).value x m).neg)
      ((point (ratios.pow h n.succ)).mul J) :=
  let b := x.add h
  let S := centred G b n.succ
  let P := power D b n.succ
  let r := ratios.pow h n.succ
  have prim := primitive_centred hK c b
  have cS : ∀ z, Inside (point z) K → Convergent (S.value z) :=
    fun _ hz => S.convergent_value (inside_trans hz hK)
  have cP : ∀ z, Inside (point z) K → Convergent (RatioInterval.Sequence.neg (P.value z)) :=
    fun _ hz => (P.convergent_value (inside_trans hz hK)).neg
  have pw := (primitive_neg_power (D := D) b n.succ).restrict hK
  have ends := power_ends (D := D) n m x h
  (FiniteRatio.le_total x b).elim
    (fun l =>
      have i : Inside ⟨x, b⟩ K := And.intro hx.left hh.right
      have up (p q : FiniteRatio) (hp : Equivalent p zero) (hq : Equivalent q r) :
          Equivalent (p.neg.add q.neg.neg) r :=
        equivalent_trans (FiniteRatio.add_congr (FiniteRatio.neg_congr hp) (equivalent_refl _))
          (equivalent_trans (prove rationalRing rationalRingLaws
            (.cons q (Variables.nil rationalRing)) (.add (.neg .zero) (.neg (.neg e0))) e0 rfl) hq)
      RatioInterval.overlap_congr (same_refl _)
        (same_trans (RatioInterval.mul_congr (same_refl _)
          (And.intro (up _ _ ends.left.right ends.right.left)
            (up _ _ ends.left.left ends.right.right))) (RatioInterval.mul_comm _ _))
        (Primitive.difference_overlap_mul (W := fun y => RatioInterval.Sequence.neg (P.value y)) l
          (inside_trans i hK) (fun z hz => cS z (inside_trans hz i))
          (fun z hz => cP z (inside_trans hz i)) (prim.restrict i) (pw.restrict i)
          (constantSign_weight b n.succ (Or.inl (FiniteRatio.le_refl b)))
          (fun y hy => g y (RatioInterval.mem_iff.mpr (Or.inl hy))) m))
    (fun l =>
      have i : Inside ⟨b, x⟩ K := And.intro hh.left hx.right
      have down (p q : FiniteRatio) (hp : Equivalent p zero) (hq : Equivalent q r) :
          Equivalent (q.neg.add p.neg.neg).neg r :=
        equivalent_trans (FiniteRatio.neg_congr (FiniteRatio.add_congr (equivalent_refl _)
            (FiniteRatio.neg_congr (FiniteRatio.neg_congr hp))))
          (equivalent_trans (prove rationalRing rationalRingLaws
            (.cons q (Variables.nil rationalRing))
            (.neg (.add (.neg e0) (.neg (.neg .zero)))) e0 rfl) hq)
      have flip : Same ((S.value x m).add (S.value b m).neg).neg
          ((S.value b m).add (S.value x m).neg) :=
        same_trans (RatioInterval.neg_add _ _) (same_trans (RatioInterval.add_comm _ _)
          (RatioInterval.add_congr (RatioInterval.neg_neg _) (same_refl _)))
      have inner : Same ((P.value x m).neg.add (P.value b m).neg.neg).neg (point r) :=
        And.intro (down _ _ ends.left.right ends.right.left)
          (down _ _ ends.left.left ends.right.right)
      RatioInterval.overlap_congr flip
        (same_trans (same_symm (RatioInterval.mul_neg _ _)) (same_trans (RatioInterval.mul_congr
          (same_refl _) inner) (RatioInterval.mul_comm _ _)))
        (RatioInterval.overlap_neg_iff.mpr
          (Primitive.difference_overlap_mul (W := fun y => RatioInterval.Sequence.neg (P.value y)) l
            (inside_trans i hK) (fun z hz => cS z (inside_trans hz i))
            (fun z hz => cP z (inside_trans hz i)) (prim.restrict i) (pw.restrict i)
            (constantSign_weight b n.succ (Or.inr (FiniteRatio.le_refl b)))
            (fun y hy => g y (RatioInterval.mem_iff.mpr (Or.inr hy))) m)))

/-- The Taylor formula with interval remainder. Let `G 0, …, G n` be the divided derivatives of
`G 0` on `K`, and let `x` and `x + h` lie in `K`, where `h` may be negative. If the interval `J`
contains the values of `G n` at the rational points between `x` and `x + h`, then the error of the
Taylor polynomial with terms below order `n` lies in `h ^ n J`. -/
theorem overlap_taylorError {G : Nat → StreamExtension D} (n : Nat) (hK : Inside K D)
    (c : DividedDerivatives G n K) {x h : FiniteRatio} (hx : Inside (point x) K)
    (hh : Inside (point (x.add h)) K) {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((G n).value y i) J) (m : Nat) :
    Overlap (taylorError G n x h m) ((point (ratios.pow h n)).mul J) :=
  Nat.casesOn (motive := fun n => DividedDerivatives G n K →
      (∀ y, Mem y ⟨x, x.add h⟩ → ∀ i, Overlap ((G n).value y i) J) →
        Overlap (taylorError G n x h m) ((point (ratios.pow h n)).mul J)) n
    (fun _ g =>
      have g' := g (x.add h) (RatioInterval.mem_upper _)
      RatioInterval.overlap_congr (same_symm (RatioInterval.Sequence.sub_zero_same _))
        (same_symm ((RatioInterval.one_mul_iff J).mpr
          (ordered_of_overlap (G Nat.zero) (inside_trans hh hK) g'))) (g' m))
    (fun n c g =>
      have ix := inside_trans hx hK
      have ih := inside_trans hh hK
      RatioInterval.Sequence.overlap_trans_of_convergent (I := taylorError G n.succ x h)
        (J := RatioInterval.Sequence.add ((centred G (x.add h) n.succ).value (x.add h))
          (RatioInterval.Sequence.neg ((centred G (x.add h) n.succ).value x)))
        (K := fun _ => (point (ratios.pow h n.succ)).mul J)
        (convergent_taylorError G n.succ ix ih).nested
        (((centred G (x.add h) n.succ).convergent_value ih).add
          ((centred G (x.add h) n.succ).convergent_value ix).neg)
        (fun _ _ _ => inside_refl _) (overlap_taylorError_centred G n ix ih)
        (centred_overlap hK c hx hh g) m) c g

end StreamExtension

end Omega.Integral
