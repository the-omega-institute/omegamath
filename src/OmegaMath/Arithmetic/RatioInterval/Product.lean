/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sum
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

The laws of the product of intervals of exact ratios: overlap, commutativity, associativity,
negatives, units and monotonicity. A product with a sum lies in the sum of the products, and the two
agree for all ordered summands exactly when the common factor is a point.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-- If two pairs of intervals overlap, so do their products. -/
theorem overlap_mul {I I' J J' : RatioInterval} (h : Overlap I I') (k : Overlap J J') :
    Overlap (mul I J) (mul I' J') :=
  Exists.elim (common_point h) (fun _ hx => Exists.elim (common_point k) (fun _ hy =>
    have p := mul_between hx.left hy.left
    have q := mul_between hx.right hy.right
    And.intro (FiniteRatio.le_trans p.left q.right) (FiniteRatio.le_trans q.left p.right)))

private theorem mul_comm_inside (I J : RatioInterval) : Inside (mul I J) (mul J I) :=
  And.intro
    (le_mul_lower (fun x y hx hy =>
      FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.mul_comm y x) (mul_between hy hx).left))
    (mul_upper_le (fun x y hx hy =>
      FiniteRatio.le_congr (FiniteRatio.mul_comm y x) (equivalent_refl _)
        (mul_between hy hx).right))

/-- The product of intervals is commutative. -/
theorem mul_comm (I J : RatioInterval) : Same (mul I J) (mul J I) :=
  same_of_inside (mul_comm_inside I J) (mul_comm_inside J I)

private theorem neg_mul_inside (I J : RatioInterval) :
    Inside (mul (neg I) J) (neg (mul I J)) :=
  have e (x y : FiniteRatio) : Equivalent (x.neg.mul y).neg (x.mul y) :=
    equivalent_trans (FiniteRatio.neg_congr (FiniteRatio.neg_mul x y)) (FiniteRatio.neg_neg _)
  And.intro
    (le_mul_lower (fun x y hx hy => FiniteRatio.le_congr (equivalent_refl _) (e x y)
      (FiniteRatio.neg_le_neg (mul_between (mem_of_neg hx) hy).right)))
    (mul_upper_le (fun x y hx hy => FiniteRatio.le_congr (e x y) (equivalent_refl _)
      (FiniteRatio.neg_le_neg (mul_between (mem_of_neg hx) hy).left)))

private theorem inside_neg_mul (I J : RatioInterval) :
    Inside (neg (mul I J)) (mul (neg I) J) :=
  have low : Le (mul I J).upper (mul (neg I) J).lower.neg :=
    mul_upper_le (fun x y hx hy =>
      FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.neg_neg _))
        (FiniteRatio.neg_mul x y) (mul_between (mem_neg_iff.mpr hx) hy).left))
  have high : Le (mul (neg I) J).upper.neg (mul I J).lower :=
    le_mul_lower (fun x y hx hy =>
      FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (FiniteRatio.neg_mul x y)
        (equivalent_symm (FiniteRatio.neg_neg _)) (mul_between (mem_neg_iff.mpr hx) hy).right))
  And.intro
    (FiniteRatio.le_congr (FiniteRatio.neg_neg _) (equivalent_refl _) (FiniteRatio.neg_le_neg low))
    (FiniteRatio.le_congr (equivalent_refl _) (FiniteRatio.neg_neg _) (FiniteRatio.neg_le_neg high))

/-- A negative can be taken out of a product of intervals. -/
theorem neg_mul (I J : RatioInterval) : Same (mul (neg I) J) (neg (mul I J)) :=
  same_of_inside (neg_mul_inside I J) (inside_neg_mul I J)

/-- The product of the interval `[0, 0]` with any interval is `[0, 0]`. -/
theorem zero_mul (I : RatioInterval) : Same (mul (point zero) I) (point zero) :=
  have l := FiniteRatio.zero_mul I.lower
  have u := FiniteRatio.zero_mul I.upper
  And.intro
    (mul_lower_elim (I := point zero) (J := I) (fun q => Equivalent q zero) l u l u)
    (mul_upper_elim (I := point zero) (J := I) (fun q => Equivalent q zero) l u l u)

/-- Multiplication by `[1, 1]` fixes an interval exactly when its endpoints are in order. -/
theorem one_mul_iff (I : RatioInterval) : Iff (Same (mul (point one) I) I) (Ordered I) :=
  Iff.intro
    (fun h => ordered_congr h (ordered_mul (point one) I))
    (fun h =>
      have el := FiniteRatio.one_mul I.lower
      have eu := FiniteRatio.one_mul I.upper
      have ll := FiniteRatio.ge_of_equivalent el
      have lu := FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm eu) h
      have ul := FiniteRatio.le_congr (equivalent_symm el) (equivalent_refl _) h
      have uu := FiniteRatio.le_of_equivalent eu
      same_of_inside
        (And.intro (mul_lower_elim (I := point one) (J := I) (Le I.lower) ll lu ll lu)
          (mul_upper_elim (I := point one) (J := I) (fun q => Le q I.upper) ul uu ul uu))
        (And.intro
          (FiniteRatio.le_congr (equivalent_refl _) el
            (mul_lower_le_corners (point one) I).left.left)
          (FiniteRatio.le_congr eu (equivalent_refl _)
            (corners_le_mul_upper (point one) I).left.right)))

/-- If the points of `I` and `J` are points of `I'` and `J'`, then `I · J` lies in `I' · J'`. -/
theorem mul_inside_of_hull {I I' J J' : RatioInterval} (h : ∀ x, Mem x I → Mem x I')
    (k : ∀ y, Mem y J → Mem y J') : Inside (mul I J) (mul I' J') :=
  And.intro (le_mul_lower (fun x y hx hy => (mul_between (h x hx) (k y hy)).left))
    (mul_upper_le (fun x y hx hy => (mul_between (h x hx) (k y hy)).right))

/-- The product is monotone: ordered factors lying in larger intervals have a product lying in
the product of the larger intervals. -/
theorem mul_inside {I I' J J' : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    (h : Inside I I') (k : Inside J J') : Inside (mul I J) (mul I' J') :=
  mul_inside_of_hull (fun _ => mem_of_inside oI h) (fun _ => mem_of_inside oJ k)

/-- The product depends only on the values of the endpoints, not on their representatives. -/
theorem mul_congr {I I' J J' : RatioInterval} (h : Same I I') (k : Same J J') :
    Same (mul I J) (mul I' J') :=
  same_of_inside (mul_inside_of_hull (fun _ => mem_of_same h) (fun _ => mem_of_same k))
    (mul_inside_of_hull (fun _ => mem_of_same (same_symm h)) (fun _ => mem_of_same (same_symm k)))

/-- `I · (J + K)` lies in `I · J + I · K`. -/
theorem mul_add_inside (I J K : RatioInterval) :
    Inside (mul I (add J K)) (add (mul I J) (mul I K)) :=
  have corner {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J) (hz : Mem z K) :
      And (Le (add (mul I J) (mul I K)).lower (x.mul (y.add z)))
        (Le (x.mul (y.add z)) (add (mul I J) (mul I K)).upper) :=
    have e : Equivalent ((x.mul y).add (x.mul z)) (x.mul (y.add z)) :=
      equivalent_symm (rationalRingLaws.mul_add x y z)
    have p := mul_between hx hy
    have q := mul_between hx hz
    And.intro (FiniteRatio.le_congr (equivalent_refl _) e (FiniteRatio.add_le_add p.left q.left))
      (FiniteRatio.le_congr e (equivalent_refl _) (FiniteRatio.add_le_add p.right q.right))
  have ll := corner (mem_lower I) (mem_lower J) (mem_lower K)
  have lu := corner (mem_lower I) (mem_upper J) (mem_upper K)
  have ul := corner (mem_upper I) (mem_lower J) (mem_lower K)
  have uu := corner (mem_upper I) (mem_upper J) (mem_upper K)
  And.intro
    (mul_lower_elim (I := I) (J := add J K) (Le (add (mul I J) (mul I K)).lower)
      ll.left lu.left ul.left uu.left)
    (mul_upper_elim (I := I) (J := add J K) (fun q => Le q (add (mul I J) (mul I K)).upper)
      ll.right lu.right ul.right uu.right)

/-- `I · (J + K)` and `I · J + I · K` overlap. -/
theorem overlap_mul_add (I J K : RatioInterval) :
    Overlap (mul I (add J K)) (add (mul I J) (mul I K)) :=
  have h := mul_add_inside I J K
  have o := ordered_mul I (add J K)
  And.intro (FiniteRatio.le_trans o h.right) (FiniteRatio.le_trans h.left o)

private theorem point_mul_of_nonneg {I J : RatioInterval} (p : Equivalent I.lower I.upper)
    (oJ : Ordered J) (s : Le zero I.lower) :
    And (Le (I.lower.mul J.lower) (mul I J).lower) (Le (mul I J).upper (I.lower.mul J.upper)) :=
  have r {y : FiniteRatio} : Equivalent (I.lower.mul y) (I.upper.mul y) :=
    FiniteRatio.mul_congr p (equivalent_refl y)
  have g := FiniteRatio.mul_le_mul_of_nonneg_left s oJ
  have l := FiniteRatio.le_refl (I.lower.mul J.lower)
  have u := FiniteRatio.le_refl (I.lower.mul J.upper)
  And.intro
    (mul_lower_elim (I := I) (J := J) (Le (I.lower.mul J.lower)) l g
      (FiniteRatio.le_of_equivalent r) (FiniteRatio.le_congr (equivalent_refl _) r g))
    (mul_upper_elim (I := I) (J := J) (fun q => Le q (I.lower.mul J.upper))
      g u (FiniteRatio.le_congr r (equivalent_refl _) g) (FiniteRatio.ge_of_equivalent r))

private theorem point_mul_of_nonpos {I J : RatioInterval} (p : Equivalent I.lower I.upper)
    (oJ : Ordered J) (s : Le I.lower zero) :
    And (Le (I.lower.mul J.upper) (mul I J).lower) (Le (mul I J).upper (I.lower.mul J.lower)) :=
  have r {y : FiniteRatio} : Equivalent (I.lower.mul y) (I.upper.mul y) :=
    FiniteRatio.mul_congr p (equivalent_refl y)
  have g := FiniteRatio.mul_le_mul_of_nonpos_left s oJ
  have l := FiniteRatio.le_refl (I.lower.mul J.lower)
  have u := FiniteRatio.le_refl (I.lower.mul J.upper)
  And.intro
    (mul_lower_elim (I := I) (J := J) (Le (I.lower.mul J.upper)) g u
      (FiniteRatio.le_congr (equivalent_refl _) r g) (FiniteRatio.le_of_equivalent r))
    (mul_upper_elim (I := I) (J := J) (fun q => Le q (I.lower.mul J.lower))
      l g (FiniteRatio.ge_of_equivalent r) (FiniteRatio.le_congr r (equivalent_refl _) g))

private theorem point_of_mul_add {I : RatioInterval}
    (h : Same (mul I (add (point one) (point one.neg)))
      (add (mul I (point one)) (mul I (point one.neg)))) : Equivalent I.lower I.upper :=
  have nonneg : Le zero (mul I (add (point one) (point one.neg))).lower :=
    have e (x : FiniteRatio) : Le zero (x.mul (one.add one.neg)) :=
      FiniteRatio.ge_of_equivalent (equivalent_trans
        (FiniteRatio.mul_congr (equivalent_refl x) (FiniteRatio.sub_self one))
        (FiniteRatio.mul_zero x))
    mul_lower_elim (I := I) (J := add (point one) (point one.neg)) (Le zero)
      (e I.lower) (e I.lower) (e I.upper) (e I.upper)
  have gap {x y : FiniteRatio} (hx : Mem x I) (hy : Mem y I) : Le y x :=
    have ex : Equivalent (x.mul one) x := rationalRingLaws.mul_one x
    have ey : Equivalent (y.mul one.neg) y.neg :=
      equivalent_trans (FiniteRatio.mul_neg y one)
        (FiniteRatio.neg_congr (rationalRingLaws.mul_one y))
    have s := FiniteRatio.add_le_add (mul_between hx (mem_lower (point one))).left
      (mul_between hy (mem_lower (point one.neg))).left
    FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.add_congr ex ey)
      (FiniteRatio.le_trans (FiniteRatio.le_congr (equivalent_refl _) h.left nonneg) s))
  FiniteRatio.le_antisymm (gap (mem_upper I) (mem_lower I)) (gap (mem_lower I) (mem_upper I))

/-- An interval distributes over all sums of ordered intervals exactly when it is a point. -/
theorem mul_add_same_iff (I : RatioInterval) :
    Iff (∀ J K, Ordered J → Ordered K → Same (mul I (add J K)) (add (mul I J) (mul I K)))
      (Equivalent I.lower I.upper) :=
  Iff.intro
    (fun h => point_of_mul_add (h (point one) (point one.neg)
      (FiniteRatio.le_refl one) (FiniteRatio.le_refl one.neg)))
    (fun p J K oJ oK =>
      have d (z w : FiniteRatio) :
          Equivalent (I.lower.mul (z.add w)) ((I.lower.mul z).add (I.lower.mul w)) :=
        rationalRingLaws.mul_add I.lower z w
      have low := mul_between (mem_lower I) (mem_lower (add J K))
      have high := mul_between (mem_lower I) (mem_upper (add J K))
      same_of_inside (mul_add_inside I J K) (Or.elim (FiniteRatio.le_total zero I.lower)
        (fun s =>
          have j := point_mul_of_nonneg p oJ s
          have k := point_mul_of_nonneg p oK s
          And.intro
            (FiniteRatio.le_trans
              (FiniteRatio.le_congr (equivalent_refl _) (d J.lower K.lower) low.left)
              (FiniteRatio.add_le_add j.left k.left))
            (FiniteRatio.le_trans (FiniteRatio.add_le_add j.right k.right)
              (FiniteRatio.le_congr (d J.upper K.upper) (equivalent_refl _) high.right)))
        (fun s =>
          have j := point_mul_of_nonpos p oJ s
          have k := point_mul_of_nonpos p oK s
          And.intro
            (FiniteRatio.le_trans
              (FiniteRatio.le_congr (equivalent_refl _) (d J.upper K.upper) high.left)
              (FiniteRatio.add_le_add j.left k.left))
            (FiniteRatio.le_trans (FiniteRatio.add_le_add j.right k.right)
              (FiniteRatio.le_congr (d J.lower K.lower) (equivalent_refl _) low.right)))))

private theorem assoc_inside (I J K : RatioInterval) :
    Inside (mul (mul I J) K) (mul I (mul J K)) :=
  let P := fun r p => And (Le (mul I (mul J K)).lower (FiniteRatio.mul p r))
    (Le (FiniteRatio.mul p r) (mul I (mul J K)).upper)
  have corner {x y r : FiniteRatio} (hr : Mem r K) (hx : Mem x I) (hy : Mem y J) :
      P r (x.mul y) :=
    have e : Equivalent (x.mul (y.mul r)) ((x.mul y).mul r) :=
      equivalent_symm (rationalRingLaws.mul_assoc x y r)
    have h := mul_between hx (mem_mul hy hr)
    And.intro (FiniteRatio.le_congr (equivalent_refl _) e h.left)
      (FiniteRatio.le_congr e (equivalent_refl _) h.right)
  have lower {r : FiniteRatio} (hr : Mem r K) : P r (mul I J).lower :=
    mul_lower_elim (I := I) (J := J) (P r)
      (corner hr (mem_lower I) (mem_lower J)) (corner hr (mem_lower I) (mem_upper J))
      (corner hr (mem_upper I) (mem_lower J)) (corner hr (mem_upper I) (mem_upper J))
  have upper {r : FiniteRatio} (hr : Mem r K) : P r (mul I J).upper :=
    mul_upper_elim (I := I) (J := J) (P r)
      (corner hr (mem_lower I) (mem_lower J)) (corner hr (mem_lower I) (mem_upper J))
      (corner hr (mem_upper I) (mem_lower J)) (corner hr (mem_upper I) (mem_upper J))
  have ll := lower (mem_lower K)
  have lu := lower (mem_upper K)
  have ul := upper (mem_lower K)
  have uu := upper (mem_upper K)
  And.intro
    (mul_lower_elim (I := mul I J) (J := K) (Le (mul I (mul J K)).lower)
      ll.left lu.left ul.left uu.left)
    (mul_upper_elim (I := mul I J) (J := K) (fun q => Le q (mul I (mul J K)).upper)
      ll.right lu.right ul.right uu.right)

private theorem mul_reverse (I J K : RatioInterval) :
    Same (mul (mul K J) I) (mul I (mul J K)) :=
  same_trans (mul_comm (mul K J) I) (mul_congr (same_refl I) (mul_comm K J))

/-- The product of intervals is associative. -/
theorem mul_assoc (I J K : RatioInterval) : Same (mul (mul I J) K) (mul I (mul J K)) :=
  same_of_inside (assoc_inside I J K)
    (inside_congr (mul_reverse I J K) (same_symm (mul_reverse K J I)) (assoc_inside K J I))

end Omega.RatioInterval
