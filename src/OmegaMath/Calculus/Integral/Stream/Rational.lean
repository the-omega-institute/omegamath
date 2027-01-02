/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Operations
public import OmegaMath.Arithmetic.Euclidean.RationalSquare

/-!
Omega original.

Comparison of the two notions of extension. A stream extension has the values of an interval
extension exactly when there is a function `f` that gives, for every rational point `x` of the
domain, a rational number `f x` equal to the value at `x` (`StreamExtension.exists_extension_iff`).
To know for each point separately that the value is rational would not be enough here, because the
library has no choice principle that turns this into a function. From `f` one interval map is built
out of the sequence of maps: an interval of positive width `w` uses a map whose number grows as `w`
shrinks, and an interval of width zero gets the value of `f`.

A single irrational value at a rational point already excludes interval extensions
(`StreamExtension.not_extension_of_irrational`). On an interval of positive length no stream
extension whose square is the argument has the values of an interval extension
(`StreamExtension.square_root_not_extension`). Such a stream extension exists on every interval of
nonnegative numbers, the square root defined in `OmegaMath.Calculus.Functions.SquareRoot`, so stream
extensions describe strictly more functions than interval extensions
(`Omega.SquareRoot.sqrt_not_extension`).
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one dyadic dyadicLevel dyadicLevel_anti le_dyadicLevel)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered Same point inside_trans inside_refl inside_of_same)
open RatioInterval.Sequence (Convergent const point_congr left_inside right_inside)

variable {D : RatioInterval}

/-- Two rational numbers that lie in all intervals of a convergent sequence are equal. -/
theorem eq_of_inside_convergent {I : Nat → RatioInterval} (c : Convergent I) {p q : FiniteRatio}
    (hp : ∀ n, Inside (point p) (I n)) (hq : ∀ n, Inside (point q) (I n)) : Equivalent p q :=
  have o := RatioInterval.Sequence.overlap_trans_of_convergent
    (RatioInterval.Sequence.convergent_const p).nested c
    (RatioInterval.Sequence.convergent_const q).nested
    (fun n => And.intro (hp n).right (hp n).left) hq Nat.zero
  FiniteRatio.le_antisymm o.left o.right

/-- The product of the intervals `[a, a]` and `[b, b]` is `[a b, a b]`. -/
theorem point_mul_point (a b : FiniteRatio) : Same ((point a).mul (point b)) (point (a.mul b)) :=
  have value {p q : FiniteRatio} (hp : RatioInterval.Mem p (point a))
      (hq : RatioInterval.Mem q (point b)) : Equivalent (p.mul q) (a.mul b) :=
    FiniteRatio.mul_congr (RatioInterval.mem_point_iff.mp hp) (RatioInterval.mem_point_iff.mp hq)
  have o := RatioInterval.ordered_mul (point a) (point b)
  have low := RatioInterval.le_mul_lower (I := point a) (J := point b)
    (fun _ _ hp hq => FiniteRatio.ge_of_equivalent (value hp hq))
  have high := RatioInterval.mul_upper_le (I := point a) (J := point b)
    (fun _ _ hp hq => FiniteRatio.le_of_equivalent (value hp hq))
  And.intro (FiniteRatio.le_antisymm (FiniteRatio.le_trans o high) low)
    (FiniteRatio.le_antisymm high (FiniteRatio.le_trans low o))

namespace StreamExtension

/-! ### One map from a sequence of maps -/

/-- The interval map built from the maps of `F` and from a function `f` on rational numbers. An
interval of width `w > 0` uses the map number `dyadicLevel w`, the least `n` with `2 ^ -n ≤ w`, and
an interval of width zero gets the single value of `f`. -/
def collapsed (F : StreamExtension D) (f : FiniteRatio → FiniteRatio) (I : RatioInterval) :
    RatioInterval :=
  Int.rec (motive := fun _ => RatioInterval) (fun _ => point (f I.lower))
    (fun _ => (F.map (dyadicLevel I.width)).toFun I) I.width.neg.num

/-- Which of the two rules the map uses is decided by the width. -/
theorem collapsed_cases (F : StreamExtension D) (f : FiniteRatio → FiniteRatio)
    (I : RatioInterval) :
    Or (And (Le I.width zero) (Eq (F.collapsed f I) (point (f I.lower))))
      (And (Lt zero I.width)
        (Eq (F.collapsed f I) ((F.map (dyadicLevel I.width)).toFun I))) :=
  let A := point (f I.lower)
  let B := (F.map (dyadicLevel I.width)).toFun I
  have sign : Iff (Le I.width zero) (Int.NonNeg I.width.neg.num) :=
    Iff.intro (fun h => FiniteRatio.zero_le_iff_num_nonneg.mp (FiniteRatio.neg_nonneg h))
      (fun h => FiniteRatio.le_congr (FiniteRatio.neg_neg _) FiniteRatio.neg_zero
        (FiniteRatio.neg_le_neg (FiniteRatio.zero_le_iff_num_nonneg.mpr h)))
  Int.rec (motive := fun t => Iff (Le I.width zero) (Int.NonNeg t) →
      Or (And (Le I.width zero)
          (Eq (Int.rec (motive := fun _ => RatioInterval) (fun _ => A) (fun _ => B) t) A))
        (And (Lt zero I.width)
          (Eq (Int.rec (motive := fun _ => RatioInterval) (fun _ => A) (fun _ => B) t) B)))
    (fun n h => Or.inl (And.intro (h.mpr (Int.NonNeg.mk n)) rfl))
    (fun n h => Or.inr (And.intro (FiniteRatio.lt_iff_not_le.mpr
      (fun g => Int.not_nonneg_negSucc n (h.mp g))) rfl))
    I.width.neg.num sign

/-- If `f x` is the value of `F` at every rational point `x` of `D`, the sequence of maps collapses
to one interval extension. Its rate at `ε` is the lesser of `precision ε` and `2 ^ -stage ε`. -/
def toExtension (F : StreamExtension D) (f : FiniteRatio → FiniteRatio)
    (h : ∀ x, Inside (point x) D → ∀ n, Inside (point (f x)) (F.value x n)) : Extension D where
  map := {
    toFun := F.collapsed f
    ordered := fun I o g => (F.collapsed_cases f I).elim
      (fun c => Eq.subst (motive := Ordered) c.right.symm (RatioInterval.ordered_point _))
      (fun c => Eq.subst (motive := Ordered) c.right.symm ((F.map _).ordered I o g))
    inside := fun I J o hIJ hJ =>
      have narrower : Le I.width J.width := RatioInterval.Sequence.width_le_of_inside hIJ
      have hI : Inside I D := inside_trans hIJ hJ
      have left : Inside (point I.lower) I := left_inside o
      have hx : Inside (point I.lower) D := inside_trans left hI
      (F.collapsed_cases f I).elim
        (fun c => Eq.subst (motive := fun K => Inside K (F.collapsed f J)) c.right.symm
          ((F.collapsed_cases f J).elim
            (fun d => Eq.subst (motive := Inside (point (f I.lower))) d.right.symm
              (have back : Le I.lower J.lower := FiniteRatio.le_trans (left_inside o).right
                  (FiniteRatio.le_trans hIJ.right (FiniteRatio.le_congr (equivalent_refl _)
                    (rationalRingLaws.add_zero _) (FiniteRatio.sub_le_iff_le_add.mp d.left)))
                have same : Equivalent J.lower I.lower := FiniteRatio.le_antisymm hIJ.left back
                have hy : Inside (point J.lower) D :=
                  inside_trans (inside_of_same (point_congr same)) hx
                inside_of_same (point_congr (eq_of_inside_convergent (F.convergent_value hx)
                  (h I.lower hx) (fun n => inside_trans (h J.lower hy n)
                    (inside_of_same (F.value_congr hy same n)))))))
            (fun d => Eq.subst (motive := Inside (point (f I.lower))) d.right.symm
              (inside_trans (h I.lower hx _) ((F.map _).inside _ _
                (RatioInterval.ordered_point _) (inside_trans left hIJ) hJ)))))
        (fun c => Eq.subst (motive := fun K => Inside K (F.collapsed f J)) c.right.symm
          ((F.collapsed_cases f J).elim
            (fun d => False.elim (FiniteRatio.lt_iff_not_le.mp c.left
              (FiniteRatio.le_trans narrower d.left)))
            (fun d => Eq.subst (motive := Inside ((F.map _).toFun I)) d.right.symm
              (F.inside_map (dyadicLevel_anti c.left narrower) o hIJ hJ)))) }
  precision ε := FiniteRatio.min (F.precision ε) (dyadic (F.stage ε))
  precision_pos ε hε := FiniteRatio.min_elim (Lt zero) (F.precision_pos ε hε)
    (FiniteRatio.dyadic_pos _)
  narrow ε I hε o g w := (F.collapsed_cases f I).elim
    (fun c => Eq.subst (motive := fun K => Le (RatioInterval.width K) ε) c.right.symm
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self _))
        (FiniteRatio.le_of_lt hε)))
    (fun c => Eq.subst (motive := fun K => Le (RatioInterval.width K) ε) c.right.symm
      (F.narrow ε I _ hε o g (FiniteRatio.le_trans w (FiniteRatio.min_le_left _ _))
        (le_dyadicLevel c.left (FiniteRatio.le_trans w (FiniteRatio.min_le_right _ _)))))

/-- At a rational point the collapsed extension has the single value `f x`. -/
theorem toExtension_point (F : StreamExtension D) (f : FiniteRatio → FiniteRatio)
    (h : ∀ x, Inside (point x) D → ∀ n, Inside (point (f x)) (F.value x n)) (x : FiniteRatio) :
    Eq ((F.toExtension f h).map.toFun (point x)) (point (f x)) :=
  (F.collapsed_cases f (point x)).elim (fun c => c.right)
    (fun c => False.elim (FiniteRatio.lt_iff_not_le.mp c.left
      (FiniteRatio.le_of_equivalent (FiniteRatio.sub_self x))))

/-- A stream extension has the values of some interval extension at the rational points of `D`
exactly when there is a function `f` such that `f x` is the value at `x` for every rational point
`x` of `D`. -/
theorem exists_extension_iff (F : StreamExtension D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap (F.value x) ((ofExtension G).value x)))
      (Exists (fun f : FiniteRatio → FiniteRatio => ∀ x, Inside (point x) D →
        ∀ n, Inside (point (f x)) (F.value x n))) :=
  Iff.intro
    (fun h => h.elim (fun G hG => Exists.intro
      (fun x => (G.map.toFun (point x)).lower) (fun x hx n =>
        RatioInterval.overlap_congr (RatioInterval.same_refl _) (G.same_point hx) (hG x hx n))))
    (fun h => h.elim (fun f hf => Exists.intro (F.toExtension f hf) (fun x hx n =>
      Eq.subst (motive := RatioInterval.Overlap (F.value x n)) (F.toExtension_point f hf x).symm
        (hf x hx n))))

/-- One irrational value is enough to exclude interval extensions: if the value of a stream
extension at a rational point `x` of `D` overlaps no rational number, no interval extension on `D`
has this value at `x`. -/
theorem not_extension_of_irrational (F : StreamExtension D) {x : FiniteRatio}
    (hx : Inside (point x) D)
    (irr : ∀ r : FiniteRatio, Not (RatioInterval.Sequence.Overlap (F.value x) (const r)))
    (G : Extension D) :
    Not (RatioInterval.Sequence.Overlap (F.value x) ((ofExtension G).value x)) := fun o =>
  irr (G.map.toFun (point x)).lower (fun n =>
    RatioInterval.overlap_congr (RatioInterval.same_refl _) (G.same_point hx) (o n))

end StreamExtension

/-! ### No interval extension of the square root -/

/-- Every interval of positive length contains a rational point `x` in its interior at which no
interval extension has a value whose square is `x`. -/
theorem exists_point_without_root (h : Lt D.lower D.upper) :
    Exists (fun x => And (And (Lt D.lower x) (Lt x D.upper)) (∀ F : Extension D,
      Not (RatioInterval.Overlap ((F.map.toFun (point x)).mul (F.map.toFun (point x)))
        (point x)))) :=
  (Arithmetic.exists_not_rational_square h).elim (fun x hx =>
    Exists.intro x (And.intro hx.left (fun F o =>
      have inD : Inside (point x) D :=
        And.intro (FiniteRatio.le_of_lt hx.left.left) (FiniteRatio.le_of_lt hx.left.right)
      let r := (F.map.toFun (point x)).lower
      have value := F.same_point inD
      have square : Same ((F.map.toFun (point x)).mul (F.map.toFun (point x)))
          (point (r.mul r)) :=
        RatioInterval.same_trans (RatioInterval.mul_congr value value)
          (point_mul_point r r)
      have meet := RatioInterval.overlap_congr square (RatioInterval.same_refl _) o
      hx.right r (FiniteRatio.le_antisymm meet.left meet.right))))

/-- On an interval of positive length no interval extension is a square root: for every interval
extension the square of the value misses the argument at some rational point. -/
theorem Extension.not_square_root (h : Lt D.lower D.upper) (F : Extension D) :
    Not (∀ x, Inside (point x) D → RatioInterval.Overlap
      ((F.map.toFun (point x)).mul (F.map.toFun (point x))) (point x)) := fun root =>
  (exists_point_without_root h).elim (fun x hx => hx.right F (root x (And.intro
    (FiniteRatio.le_of_lt hx.left.left) (FiniteRatio.le_of_lt hx.left.right))))

/-- A stream extension on an interval of positive length whose square overlaps the argument at the
rational points does not have the values of any interval extension. The square root therefore
separates the two notions. -/
theorem StreamExtension.square_root_not_extension (h : Lt D.lower D.upper)
    (S : StreamExtension D)
    (root : ∀ x, Inside (point x) D → ∀ n, RatioInterval.Overlap ((S.mul S).value x n) (point x)) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap (S.value x) ((ofExtension G).value x))) := fun e =>
  (S.exists_extension_iff.mp e).elim (fun f hf =>
    (Arithmetic.exists_not_rational_square h).elim (fun x hx =>
      have inD : Inside (point x) D :=
        And.intro (FiniteRatio.le_of_lt hx.left.left) (FiniteRatio.le_of_lt hx.left.right)
      hx.right (f x) (eq_of_inside_convergent ((S.mul S).convergent_value inD)
        (fun n => inside_trans
          (inside_of_same (RatioInterval.same_symm (point_mul_point _ _)))
          (RatioInterval.mul_inside (RatioInterval.ordered_point _)
            (RatioInterval.ordered_point _) (hf x inD n) (hf x inD n))) (root x inD))))

end Omega.Integral
