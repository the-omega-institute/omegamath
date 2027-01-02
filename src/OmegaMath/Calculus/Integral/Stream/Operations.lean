/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Value

/-!
Omega original.

Operations on stream extensions: negatives, sums, rational multiples, products, constants given by
interval sequences, restriction to a smaller interval, composition, the identity and the reflection
`t ↦ c - t`. The value of the result at a rational point is, map by map, the same operation on the
values. The rates are computed from the rates of the parts. The difference of two values of one
stream extension is an interval sequence with widths at most `2 ^ -k`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (IsDyadic abs_width_of_ordered)

variable {D : RatioInterval}

namespace IntervalMap

/-- The negative of a monotone interval map. -/
def neg (F : IntervalMap D) : IntervalMap D where
  toFun I := (F.toFun I).neg
  ordered I o h := (RatioInterval.ordered_neg_iff _).mpr (F.ordered I o h)
  inside I J o h g := RatioInterval.inside_neg_iff.mpr (F.inside I J o h g)

/-- The product of two monotone interval maps. -/
def mul (F G : IntervalMap D) : IntervalMap D where
  toFun I := (F.toFun I).mul (G.toFun I)
  ordered _ _ _ := RatioInterval.ordered_mul _ _
  inside I J o h g := RatioInterval.mul_inside (F.ordered I o (inside_trans h g))
    (G.ordered I o (inside_trans h g)) (F.inside I J o h g) (G.inside I J o h g)

/-- A monotone interval map on a smaller interval. -/
def restrict (F : IntervalMap D) {E : RatioInterval} (h : Inside E D) : IntervalMap E where
  toFun := F.toFun
  ordered I o i := F.ordered I o (inside_trans i h)
  inside I J o i j := F.inside I J o i (inside_trans j h)

/-- The composition of two monotone interval maps, where the first has its values inside the domain
of the second. -/
def comp {E : RatioInterval} (G : IntervalMap E) (F : IntervalMap D)
    (h : ∀ I, Ordered I → Inside I D → Inside (F.toFun I) E) : IntervalMap D where
  toFun I := G.toFun (F.toFun I)
  ordered I o i := G.ordered _ (F.ordered I o i) (h I o i)
  inside I J o i j := G.inside _ _ (F.ordered I o (inside_trans i j)) (F.inside I J o i j)
    (h J (FiniteRatio.le_trans i.left (FiniteRatio.le_trans o i.right)) j)

end IntervalMap

namespace StreamExtension

/-- A multiple by `c` is at most `|c|` times as wide. -/
theorem width_point_mul_le (c : FiniteRatio) {J : RatioInterval} (o : Ordered J) :
    Le ((point c).mul J).width (c.abs.mul J.width) :=
  have size : Le (point c).magnitude c.abs :=
    FiniteRatio.max_le (FiniteRatio.le_refl _) (FiniteRatio.le_refl _)
  FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans
    (RatioInterval.abs_width_mul_le (point c) J)
    (FiniteRatio.le_congr (equivalent_symm (RatioPolynomial.ratiosLaws.add_of_right_zero _
        (RatioPolynomial.ratiosLaws.mul_of_right_zero _ (FiniteRatio.abs_sub_self c))))
      (equivalent_refl _)
      (FiniteRatio.mul_le_mul size (FiniteRatio.le_of_equivalent (abs_width_of_ordered o))
        (FiniteRatio.abs_nonneg _) (FiniteRatio.abs_nonneg c))))

/-- The negative of a stream extension, with the same rate. -/
def neg (F : StreamExtension D) : StreamExtension D where
  map n := (F.map n).neg
  nested n I o h := RatioInterval.inside_neg_iff.mpr (F.nested n I o h)
  precision := F.precision
  precision_pos := F.precision_pos
  stage := F.stage
  narrow ε I n hε o h l s := FiniteRatio.le_trans
    (FiniteRatio.le_of_equivalent (RatioInterval.width_neg _)) (F.narrow ε I n hε o h l s)

/-- The sum of two stream extensions. Both rates are read at `ε / 2`. -/
def add (F G : StreamExtension D) : StreamExtension D where
  map n := (F.map n).add (G.map n)
  nested n I o h := RatioInterval.inside_add (F.nested n I o h) (G.nested n I o h)
  precision ε := FiniteRatio.min (F.precision ε.half) (G.precision ε.half)
  precision_pos ε hε := FiniteRatio.min_elim (Lt zero)
    (F.precision_pos ε.half (FiniteRatio.half_pos hε))
    (G.precision_pos ε.half (FiniteRatio.half_pos hε))
  stage ε := Nat.max (F.stage ε.half) (G.stage ε.half)
  narrow ε I n hε o h l s :=
    have hh := FiniteRatio.half_pos hε
    FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_add _ _))
      (FiniteRatio.half_add_half ε)
      (FiniteRatio.add_le_add
        (F.narrow ε.half I n hh o h (FiniteRatio.le_trans l (FiniteRatio.min_le_left _ _))
          (Nat.le_trans (Nat.le_max_left _ _) s))
        (G.narrow ε.half I n hh o h (FiniteRatio.le_trans l (FiniteRatio.min_le_right _ _))
          (Nat.le_trans (Nat.le_max_right _ _) s)))

/-- The constant stream extension whose value everywhere is the number given by the interval
sequence `c`. Its stage for the error `ε` is the least `n` with `2 ^ -n ≤ ε`. -/
def ofStream (D : RatioInterval) (c : Nat → RatioInterval) (h : IsDyadic c) :
    StreamExtension D where
  map n := {
    toFun := fun _ => c n
    ordered := fun _ _ _ => h.ordered n
    inside := fun _ _ _ _ _ => inside_refl _ }
  nested n _ _ _ := h.nested n n.succ (Nat.le_succ n)
  precision _ := one
  precision_pos _ _ := FiniteRatio.zero_lt_one
  stage := FiniteRatio.dyadicLevel
  narrow ε _ n hε _ _ _ s := FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
    (RatioInterval.Sequence.modulus_dyadicLevel h.rate ε hε n s)

/-- The constant stream extension with the rational value `c`. -/
def constant (D : RatioInterval) (c : FiniteRatio) : StreamExtension D :=
  ofStream D (RatioInterval.Sequence.const c) (RatioInterval.Sequence.isDyadic_const c)

/-- On an interval inside `D` every map of a stream extension has a value inside the value of the
first map at `D`. -/
theorem inside_whole (F : StreamExtension D) {I : RatioInterval} (o : Ordered I)
    (h : Inside I D) (n : Nat) :
    Inside ((F.map n).toFun I) ((F.map Nat.zero).toFun D) :=
  F.inside_map (Nat.zero_le n) o h (inside_refl D)

/-- A bound for the absolute values of a stream extension on `D`: the magnitude of the value of the
first map at the whole interval. -/
def bound (F : StreamExtension D) : FiniteRatio := ((F.map Nat.zero).toFun D).magnitude

/-- The bound is nonnegative. -/
theorem bound_nonneg (F : StreamExtension D) : Le zero F.bound :=
  RatioInterval.magnitude_nonneg _

/-- Every value on an interval inside `D` has magnitude at most the computed bound. -/
theorem magnitude_le_bound (F : StreamExtension D) {I : RatioInterval} (o : Ordered I)
    (h : Inside I D) (n : Nat) : Le ((F.map n).toFun I).magnitude F.bound :=
  RatioInterval.magnitude_le_of_inside ((F.map n).ordered I o h) (F.inside_whole o h n)

/-- The product of two stream extensions. With bounds `A` and `B` for the absolute values of the two
factors, the first rate is read at `ε / (2 (B + 1))` and the second at `ε / (2 (A + 1))`. -/
def mul (F G : StreamExtension D) : StreamExtension D where
  map n := (F.map n).mul (G.map n)
  nested n I o h := RatioInterval.mul_inside ((F.map n.succ).ordered I o h)
    ((G.map n.succ).ordered I o h) (F.nested n I o h) (G.nested n I o h)
  precision ε := FiniteRatio.min (F.precision (ε.half.mul (G.bound.add one).inv))
    (G.precision (ε.half.mul (F.bound.add one).inv))
  precision_pos _ hε := FiniteRatio.min_elim (Lt zero)
    (F.precision_pos _ (Extension.share_pos G.bound_nonneg (FiniteRatio.half_pos hε)))
    (G.precision_pos _ (Extension.share_pos F.bound_nonneg (FiniteRatio.half_pos hε)))
  stage ε := Nat.max (F.stage (ε.half.mul (G.bound.add one).inv))
    (G.stage (ε.half.mul (F.bound.add one).inv))
  narrow ε I n hε o h l s :=
    let J := (F.map n).toFun I
    let K := (G.map n).toFun I
    have hh := FiniteRatio.half_pos hε
    have wJ : Le J.width.abs (ε.half.mul (G.bound.add one).inv) := FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (abs_width_of_ordered ((F.map n).ordered I o h)))
      (F.narrow _ I n (Extension.share_pos G.bound_nonneg hh) o h
        (FiniteRatio.le_trans l (FiniteRatio.min_le_left _ _))
        (Nat.le_trans (Nat.le_max_left _ _) s))
    have wK : Le K.width.abs (ε.half.mul (F.bound.add one).inv) := FiniteRatio.le_trans
      (FiniteRatio.le_of_equivalent (abs_width_of_ordered ((G.map n).ordered I o h)))
      (G.narrow _ I n (Extension.share_pos F.bound_nonneg hh) o h
        (FiniteRatio.le_trans l (FiniteRatio.min_le_right _ _))
        (Nat.le_trans (Nat.le_max_right _ _) s))
    FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      (FiniteRatio.le_trans (RatioInterval.abs_width_mul_le J K)
        (FiniteRatio.le_trans
          (FiniteRatio.add_le_add
            (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right
                (FiniteRatio.abs_nonneg _) (F.magnitude_le_bound o h n))
              (Extension.mul_share_le F.bound_nonneg hh wK))
            (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right
                (FiniteRatio.abs_nonneg _) (G.magnitude_le_bound o h n))
              (Extension.mul_share_le G.bound_nonneg hh wJ)))
          (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε))))

/-- The multiple of a stream extension by a rational number `c` of either sign, with the rate at
`ε / (|c| + 1)`. -/
def smul (c : FiniteRatio) (F : StreamExtension D) : StreamExtension D where
  map n := (F.map n).smul c
  nested n I o h := RatioInterval.mul_inside (FiniteRatio.le_refl c) ((F.map n.succ).ordered I o h)
    (inside_refl _) (F.nested n I o h)
  precision ε := F.precision (ε.mul (c.abs.add one).inv)
  precision_pos _ hε := F.precision_pos _ (Extension.share_pos (FiniteRatio.abs_nonneg c) hε)
  stage ε := F.stage (ε.mul (c.abs.add one).inv)
  narrow ε I n hε o h l s :=
    have w : Le ((F.map n).toFun I).width (ε.mul (c.abs.add one).inv) :=
      F.narrow _ I n (Extension.share_pos (FiniteRatio.abs_nonneg c) hε) o h l s
    FiniteRatio.le_trans (width_point_mul_le c ((F.map n).ordered I o h))
      (Extension.mul_share_le (FiniteRatio.abs_nonneg c) hε w)

/-- The difference of two stream extensions. -/
def sub (F G : StreamExtension D) : StreamExtension D := F.add G.neg

/-- A stream extension on a smaller interval, with the same maps and the same rate. -/
def restrict (F : StreamExtension D) {E : RatioInterval} (h : Inside E D) : StreamExtension E where
  map n := (F.map n).restrict h
  nested n I o i := F.nested n I o (inside_trans i h)
  precision := F.precision
  precision_pos := F.precision_pos
  stage := F.stage
  narrow ε I n hε o i l s := F.narrow ε I n hε o (inside_trans i h) l s

/-- The identity function as a stream extension. -/
def identity (D : RatioInterval) : StreamExtension D where
  map _ := {
    toFun := fun I => I
    ordered := fun _ o _ => o
    inside := fun _ _ _ h _ => h }
  nested _ I _ _ := RatioInterval.inside_refl I
  precision ε := ε
  precision_pos _ h := h
  stage _ := Nat.zero
  narrow _ _ _ _ _ _ l _ := l

/-- The map `t ↦ c - t` as a stream extension. -/
def reflection (c : FiniteRatio) (D : RatioInterval) : StreamExtension D where
  map _ := {
    toFun := fun I => (point c).add I.neg
    ordered := fun I o _ => RatioInterval.ordered_add (RatioInterval.ordered_point c)
      ((RatioInterval.ordered_neg_iff I).mpr o)
    inside := fun _ _ _ h _ => RatioInterval.inside_add (inside_refl _)
      (RatioInterval.inside_neg_iff.mpr h) }
  nested _ _ _ _ := inside_refl _
  precision ε := ε
  precision_pos _ h := h
  stage _ := Nat.zero
  narrow _ I _ _ _ _ l _ := FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
    (equivalent_trans (RatioInterval.width_add (point c) I.neg)
      (equivalent_trans (FiniteRatio.add_congr (FiniteRatio.sub_self c)
          (RatioInterval.width_neg I))
        (rationalRingLaws.zero_add I.width)))) l

/-- The composition of stream extensions `F` on `D` and `G` on `E`, if the first map of `F` sends
`D` into `E`. The rate of `G` at `ε` is the value width asked of `F`. -/
def comp {E : RatioInterval} (G : StreamExtension E) (F : StreamExtension D)
    (h : Inside ((F.map Nat.zero).toFun D) E) : StreamExtension D where
  map n := (G.map n).comp (F.map n) (fun _ o i => inside_trans (F.inside_whole o i n) h)
  nested n I o i := G.inside_map (Nat.le_succ n) ((F.map n.succ).ordered I o i) (F.nested n I o i)
    (inside_trans (F.inside_whole o i n) h)
  precision ε := F.precision (G.precision ε)
  precision_pos ε hε := F.precision_pos _ (G.precision_pos ε hε)
  stage ε := Nat.max (G.stage ε) (F.stage (G.precision ε))
  narrow ε I n hε o i l s := G.narrow ε _ n hε ((F.map n).ordered I o i)
    (inside_trans (F.inside_whole o i n) h)
    (F.narrow _ I n (G.precision_pos ε hε) o i l (Nat.le_trans (Nat.le_max_right _ _) s))
    (Nat.le_trans (Nat.le_max_left _ _) s)

/-- The value of a composition at a rational point is the value of the outer extension at the
sequence of values of the inner one. -/
theorem value_comp {E : RatioInterval} (G : StreamExtension E) (F : StreamExtension D)
    (h : Inside ((F.map Nat.zero).toFun D) E) (x : FiniteRatio) :
    Eq ((G.comp F h).value x) (G.along (F.value x)) := rfl

/-- The composition `t ↦ F(c - t)` of a stream extension `F` on `D` with a reflection, on an
interval `E` with `c - E` inside `D`. -/
def reflect {E : RatioInterval} (F : StreamExtension D) (c : FiniteRatio)
    (h : Inside ((point c).add E.neg) D) : StreamExtension E := F.comp (reflection c E) h

/-- At a rational point the value of a sum, a product, a negative and a multiple is, map by map, the
sum, the product, the negative and the multiple of the values. -/
theorem value_operations (F G : StreamExtension D) (c x : FiniteRatio) :
    And (And (Eq ((F.add G).value x) (RatioInterval.Sequence.add (F.value x) (G.value x)))
        (Eq ((F.mul G).value x) (RatioInterval.Sequence.mul (F.value x) (G.value x))))
      (And (Eq (F.neg.value x) (RatioInterval.Sequence.neg (F.value x)))
        (Eq ((F.smul c).value x)
          (RatioInterval.Sequence.mul (RatioInterval.Sequence.const c) (F.value x)))) :=
  And.intro (And.intro rfl rfl) (And.intro rfl rfl)

/-- The difference `G(y) - G(x)` of two values of a stream extension, both read one level later so
that its width at level `k` is at most `2 ^ -k`. -/
def difference (G : StreamExtension D) (y x : FiniteRatio) : Nat → RatioInterval :=
  RatioInterval.Sequence.add
    (RatioInterval.Sequence.sample (RatioInterval.Sequence.shift Nat.one) (G.stream y))
    (RatioInterval.Sequence.sample (RatioInterval.Sequence.shift Nat.one)
      (RatioInterval.Sequence.neg (G.stream x)))

/-- The difference of two values of a stream extension is a stream of width at most `2 ^ -k`. -/
theorem isDyadic_difference (G : StreamExtension D) {x y : FiniteRatio}
    (hy : Inside (point y) D) (hx : Inside (point x) D) :
    RatioInterval.Sequence.IsDyadic (G.difference y x) :=
  RatioInterval.Sequence.isDyadic_add (G.isDyadic_stream hy)
    (RatioInterval.Sequence.isDyadic_neg (G.isDyadic_stream hx))

end StreamExtension

end Omega.Integral
