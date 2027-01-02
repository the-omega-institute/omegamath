/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RatioInterval.Ball
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Convergent
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Ring
public import OmegaMath.Calculus.GridScheme.Flow.Quotient
public import OmegaMath.Calculus.Integral.Extension

/-!
Omega original.

Rational approximations of real numbers with bounds of the error. A real number `x`, given by its
sequence of intervals, is within `e` of the rational number `c` if every interval meets
`[c - e, c + e]`. Sums, products and equal numbers have the expected bounds, two approximations of
one number are near each other, and the relation passes to the limit of the errors. In this way
statements about rational samples transfer to samples that are real numbers.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Sequence.RealNumber

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open FiniteRatio (add_congr)
open FiniteRatio (le_refl le_trans le_congr add_le_add le_of_equivalent ge_of_equivalent)
open FiniteRatio (mul_nonneg mul_le_mul_of_nonneg_left mul_le_mul_of_nonneg_right)
open GridScheme (le_of_certificate eqv_of_certificate abs_le le_of_abs_le neg_le_of_abs_le)
open GridScheme (abs_le_congr abs_add_le abs_sub_le abs_neg_le abs_mul_le_mul)

variable {x y : RealNumber} {c d e f : FiniteRatio}

/-! ### The relation -/

/-- Every interval of `x` meets `[c - e, c + e]`. This says that the distance of `x` from the
rational number `c` is at most `e`. -/
def Near (x : RealNumber) (c e : FiniteRatio) : Prop :=
  ∀ k, RatioInterval.Overlap (x.val k) ⟨(c.sub e), (c.add e)⟩

/-- The width of the interval at the level `k` is at most `2 ^ -k`. -/
theorem width_le (x : RealNumber) (k : Nat) : Le (x.val k).width (dyadic k) :=
  le_trans (FiniteRatio.le_abs_self _) (x.property.rate k)

/-- The error of an approximation is nonnegative. -/
theorem Near.nonneg (h : Near x c e) : Le zero e :=
  have twice : Le zero (e.add e) := FiniteRatio.le_of_forall_dyadic (K := one) (fun k =>
    let I := x.val k
    (le_of_certificate (add_le_add (h k).left (add_le_add (h k).right (width_le x k))) (prove
        rationalRing rationalRingLaws (.cons c (.cons e (.cons I.upper (.cons (dyadic k) (.cons
        I.lower (Variables.nil rationalRing)))))) (.add .zero (.add (.add e0 e1) (.add e2 e3)))
        (.add (.add (.add e1 e1) (.mul .one e3)) (.add e4 (.add (.sub e0 e1) (.sub e2 e4)))) rfl)))
  (le_of_certificate (add_le_add (mul_le_mul_of_nonneg_left GridScheme.oneHalf_pos.left twice)
      (le_of_equivalent (FiniteRatio.mul_congr GridScheme.oneHalf_add (equivalent_refl e)))) (prove
      rationalRing rationalRingLaws (.cons GridScheme.oneHalf (.cons e (Variables.nil
      rationalRing))) (.add .zero (.add (.mul e0 (.add e1 e1)) (.mul .one e1))) (.add e1
      (.add (.mul e0 .zero) (.mul (.add e0 e0) e1))) rfl))

/-- Every interval contains a rational number at a distance of at most `e` from `c`. -/
theorem Near.point (h : Near x c e) (k : Nat) :
    Exists (fun p => And (Inside (point p) (x.val k)) (Le (p.sub c).abs e)) :=
  have he := h.nonneg
  have ordered : RatioInterval.Ordered ⟨(c.sub e), (c.add e)⟩ :=
    le_of_certificate (add_le_add he he) (prove rationalRing rationalRingLaws (.cons c (.cons e
        (Variables.nil rationalRing))) (.add (.sub e0 e1) (.add e1 e1)) (.add (.add e0 e1)
        (.add .zero .zero)) rfl)
  (common_inside (x.property.ordered k) ordered (h k)).elim (fun p hp => Exists.intro p (And.intro
      hp.left (abs_le
    (le_of_certificate hp.right.right (prove rationalRing rationalRingLaws (.cons p (.cons c (.cons
        e (Variables.nil rationalRing)))) (.add (.sub e0 e1) (.add e1 e2)) (.add e2 e0) rfl))
    (le_of_certificate hp.right.left (prove rationalRing rationalRingLaws (.cons p (.cons c (.cons e
        (Variables.nil rationalRing)))) (.add (.neg (.sub e0 e1)) e0) (.add e2 (.sub e1 e2))
        rfl)))))

/-- If every interval contains a rational number at a distance of at most `e` from `c`, then `x` is
within `e` of `c`. -/
theorem near_of_points (h : ∀ k, Exists (fun p =>
    And (Inside (RatioInterval.point p) (x.val k)) (Le (p.sub c).abs e))) : Near x c e :=
  fun k => (h k).elim (fun p hp =>
    And.intro
      (le_trans hp.left.left (le_of_certificate (le_of_abs_le hp.right) (prove rationalRing
          rationalRingLaws (.cons p (.cons e (.cons c (Variables.nil rationalRing)))) (.add e0 e1)
          (.add (.add e2 e1) (.sub e0 e2)) rfl)))
      (le_trans (le_of_certificate (neg_le_of_abs_le hp.right) (prove rationalRing rationalRingLaws
          (.cons c (.cons e (.cons p (Variables.nil rationalRing)))) (.add (.sub e0 e1) e1) (.add e2
          (.neg (.sub e2 e0))) rfl)) hp.left.right))

/-- The lower endpoint at the level `m` is within `2 ^ -m`. -/
theorem near_approximation (x : RealNumber) (m : Nat) : Near x (x.approximation m) (dyadic m) :=
  have meets := overlap_self_iff.mpr x.property.ordered
  fun k =>
    let I := x.val m
    have o := overlap_levels x.property.nested x.property.nested meets k m
    And.intro
      (le_trans o.left (le_of_certificate (width_le x m) (prove rationalRing rationalRingLaws (.cons
          I.upper (.cons (dyadic m) (.cons I.lower (Variables.nil rationalRing)))) (.add e0 e1)
          (.add (.add e2 e1) (.sub e0 e2)) rfl)))
      (le_trans (le_of_certificate (FiniteRatio.dyadic_pos m).left (prove rationalRing
          rationalRingLaws (.cons I.lower (.cons (dyadic m) (Variables.nil rationalRing)))
          (.add (.sub e0 e1) e1) (.add e0 .zero) rfl)) o.right)

/-- A rational number is within zero of itself. -/
theorem near_ofRatio (c : FiniteRatio) : Near (ofRatio c) c zero :=
  fun _ => And.intro (le_of_equivalent (prove rationalRing rationalRingLaws (.cons c (Variables.nil
      rationalRing)) e0 (.add e0 .zero) rfl)) (le_of_equivalent (prove rationalRing rationalRingLaws
      (.cons c (Variables.nil rationalRing)) (.sub e0 .zero) e0 rfl))

/-! ### Equal numbers and larger errors -/

/-- Equal real numbers have the same approximations. -/
theorem Near.congr (h : Near x c e) (g : Equal x y) : Near y c e :=
  have back := overlap_symm g
  fun k => And.intro
    (order_trans_of_convergent (K := const (c.add e)) y.property.nested x.property.convergent
      (convergent_const _).nested (fun n => (back n).left) (fun n => (h n).left) k)
    (order_trans_of_convergent (I := const (c.sub e)) (convergent_const _).nested
        x.property.convergent
      y.property.nested (fun n => (h n).right) (fun n => (back n).right) k)

/-- Equal centres and equal errors give the same relation. -/
theorem Near.same (h : Near x c e) (a : Equivalent c d) (b : Equivalent e f) : Near x d f :=
  fun k => And.intro
    (le_trans (h k).left (le_of_certificate (add_le_add (le_of_equivalent a) (le_of_equivalent b))
        (prove rationalRing rationalRingLaws (.cons c (.cons e (.cons d (.cons f (Variables.nil
        rationalRing))))) (.add (.add e0 e1) (.add e2 e3)) (.add (.add e2 e3) (.add e0 e1)) rfl)))
    (le_trans (le_of_certificate (add_le_add (ge_of_equivalent a) (le_of_equivalent b)) (prove
        rationalRing rationalRingLaws (.cons d (.cons f (.cons c (.cons e (Variables.nil
        rationalRing))))) (.add (.sub e0 e1) (.add e2 e1)) (.add (.sub e2 e3) (.add e0 e3)) rfl))
        (h k).right)

/-- An approximation moved by at most `f` has an error that is larger by at most `f`. -/
theorem Near.move (h : Near x c e) (g : Le (c.sub d).abs f) : Near x d (e.add f) :=
  fun k => And.intro
    (le_trans (h k).left (le_of_certificate (le_of_abs_le g) (prove rationalRing rationalRingLaws
        (.cons c (.cons e (.cons f (.cons d (Variables.nil rationalRing))))) (.add (.add e0 e1) e2)
        (.add (.add e3 (.add e1 e2)) (.sub e0 e3)) rfl)))
    (le_trans (le_of_certificate (neg_le_of_abs_le g) (prove rationalRing rationalRingLaws (.cons d
        (.cons e (.cons f (.cons c (Variables.nil rationalRing))))) (.add (.sub e0 (.add e1 e2)) e2)
        (.add (.sub e3 e1) (.neg (.sub e3 e0))) rfl)) (h k).right)

/-- An approximation within `e` is an approximation within every larger number. -/
theorem Near.weaken (h : Near x c e) (g : Le e f) : Near x c f :=
  fun k => And.intro
    (le_trans (h k).left (le_of_certificate g (prove rationalRing rationalRingLaws (.cons c (.cons e
        (.cons f (Variables.nil rationalRing)))) (.add (.add e0 e1) e2) (.add (.add e0 e2) e1)
        rfl)))
    (le_trans (le_of_certificate g (prove rationalRing rationalRingLaws (.cons c (.cons f (.cons e
        (Variables.nil rationalRing)))) (.add (.sub e0 e1) e1) (.add (.sub e0 e2) e2) rfl))
        (h k).right)

/-- Two rational numbers within `e` and `f` of one real number differ by at most `e + f`. -/
theorem Near.distance (h : Near x c e) (g : Near x d f) : Le (c.sub d).abs (e.add f) :=
  have one_side {c d e f : FiniteRatio} (h : Near x c e) (g : Near x d f) :
      Le (c.sub d) (e.add f) := FiniteRatio.le_of_forall_dyadic (K := one) (fun k =>
    let I := x.val k
    (le_of_certificate (add_le_add (h k).right (add_le_add (g k).left (width_le x k))) (prove
        rationalRing rationalRingLaws (.cons c (.cons d (.cons I.upper (.cons f (.cons (dyadic k)
        (.cons e (.cons I.lower (Variables.nil rationalRing)))))))) (.add (.sub e0 e1) (.add e2
        (.add (.add e1 e3) e4))) (.add (.add (.add e5 e3) (.mul .one e4)) (.add (.sub e0 e5)
        (.add e6 (.sub e2 e6)))) rfl)))
  abs_le (one_side h g) (le_of_certificate (one_side g h) (prove rationalRing rationalRingLaws
      (.cons c (.cons d (.cons f (.cons e (Variables.nil rationalRing))))) (.add (.neg (.sub e0 e1))
      (.add e2 e3)) (.add (.add e3 e2) (.sub e1 e0)) rfl))

/-- A rational number is within `e` of `c` exactly when the distance is at most `e`. -/
theorem near_ofRatio_iff : Iff (Near (ofRatio c) d e) (Le (c.sub d).abs e) :=
  Iff.intro
    (fun h => le_trans ((near_ofRatio c).distance h) (le_of_equivalent (prove rationalRing
        rationalRingLaws (.cons e (Variables.nil rationalRing)) (.add .zero e0) e0 rfl)))
    (fun h => ((near_ofRatio c).move h).same (equivalent_refl d) (prove rationalRing
        rationalRingLaws (.cons e (Variables.nil rationalRing)) (.add .zero e0) e0 rfl))

/-! ### Operations -/

/-- The errors of a sum add up. -/
theorem Near.add (h : Near x c e) (g : Near y d f) : Near (add x y) (c.add d) (e.add f) :=
  fun k =>
    let I := x.val k.succ
    let J := y.val k.succ
    And.intro
      (le_of_certificate (add_le_add (h k.succ).left (g k.succ).left) (prove rationalRing
          rationalRingLaws (.cons I.lower (.cons J.lower (.cons c (.cons e (.cons d (.cons f
          (Variables.nil rationalRing))))))) (.add (.add e0 e1) (.add (.add e2 e3) (.add e4 e5)))
          (.add (.add (.add e2 e4) (.add e3 e5)) (.add e0 e1)) rfl))
      (le_of_certificate (add_le_add (h k.succ).right (g k.succ).right) (prove rationalRing
          rationalRingLaws (.cons c (.cons d (.cons e (.cons f (.cons I.upper (.cons J.upper
          (Variables.nil rationalRing))))))) (.add (.sub (.add e0 e1) (.add e2 e3)) (.add e4 e5))
          (.add (.add e4 e5) (.add (.sub e0 e2) (.sub e1 e3))) rfl))

/-- A negative has the error of the number. -/
theorem Near.neg (h : Near x c e) : Near (neg x) c.neg e :=
  fun k =>
    let I := x.val k
    And.intro
      (le_of_certificate (h k).right (prove rationalRing rationalRingLaws (.cons I.upper (.cons c
          (.cons e (Variables.nil rationalRing)))) (.add (.neg e0) e0) (.add (.add (.neg e1) e2)
          (.sub e1 e2)) rfl))
      (le_of_certificate (h k).left (prove rationalRing rationalRingLaws (.cons c (.cons e (.cons
          I.lower (Variables.nil rationalRing)))) (.add (.sub (.neg e0) e1) (.add e0 e1))
          (.add (.neg e2) e2) rfl))

/-- The errors of a difference add up. -/
theorem Near.sub (h : Near x c e) (g : Near y d f) : Near (ring.sub x y) (c.sub d) (e.add f) :=
  h.add g.neg

/-- The product of `x = c ± e` and `y = d ± f` is within `|c| f + |d| e + e f` of `c d`. -/
theorem Near.mul (h : Near x c e) (g : Near y d f) :
    Near (mul x y) (c.mul d) (((c.abs.mul f).add (d.abs.mul e)).add (e.mul f)) :=
  near_of_points (fun _ => (h.point _).elim (fun p hp => (g.point _).elim (fun q hq =>
    Exists.intro (p.mul q) (And.intro
      ((mem_iff_of_ordered (ordered_mul _ _)).mp (mem_mul (mem_iff.mpr (Or.inl hp.left))
        (mem_iff.mpr (Or.inl hq.left))))
      (abs_le_congr (prove rationalRing rationalRingLaws (.cons c (.cons q (.cons d (.cons p
          (Variables.nil rationalRing))))) (.add (.add (.mul e0 (.sub e1 e2)) (.mul e2 (.sub e3
          e0))) (.mul (.sub e3 e0) (.sub e1 e2))) (.sub (.mul e3 e1) (.mul e0 e2)) rfl)
        (abs_add_le (abs_add_le (abs_mul_le_mul (le_refl c.abs) hq.right)
          (abs_mul_le_mul (le_refl d.abs) hp.right)) (abs_mul_le_mul hp.right hq.right)))))))

/-- A rational factor with an absolute value of at most `f` multiplies the error by at most `f`. -/
theorem Near.scale (h : Near x c e) (hd : Le (d).abs f) :
    Near (ring.mul x (ofRatio d)) (c.mul d) (e.mul f) :=
  (h.mul (near_ofRatio d)).weaken (le_of_certificate (mul_le_mul_of_nonneg_left h.nonneg hd) (prove
      rationalRing rationalRingLaws (.cons c.abs (.cons d.abs (.cons e (.cons f (Variables.nil
      rationalRing))))) (.add (.add (.add (.mul e0 .zero) (.mul e1 e2)) (.mul e2 .zero)) (.mul e2
      e3)) (.add (.mul e2 e3) (.mul e2 e1)) rfl))

/-! ### Limits -/

/-- From some index on the numbers `K 2 ^ -m` are smaller than a positive number. -/
theorem exists_level {K δ : FiniteRatio} (hK : Le zero K) (hδ : Lt zero δ) :
    Exists (fun M => ∀ m, Nat.le M m → Le (K.mul (dyadic m)) δ) :=
  Exists.intro (FiniteRatio.dyadicLevel (δ.mul (K.add one).inv)) (fun _ l =>
    Integral.Extension.mul_share_le hK hδ (le_trans (FiniteRatio.dyadic_le_iff.mpr l)
      (FiniteRatio.dyadic_dyadicLevel_le (Integral.Extension.share_pos hK hδ))))

/-- If `x` is within `e + K 2 ^ -m` of `c` for all `m` from some index on, it is within `e`. -/
theorem near_of_dyadic {K : FiniteRatio} (M : Nat) (hK : Le zero K)
    (h : ∀ m, Nat.le M m → Near x c (e.add (K.mul (dyadic m)))) : Near x c e :=
  have all (m : Nat) : Near x c (e.add (K.mul (dyadic m))) :=
    (h (Nat.max M m) (Nat.le_max_left M m)).weaken (add_le_add (le_refl e)
      (mul_le_mul_of_nonneg_left hK (FiniteRatio.dyadic_le_iff.mpr (Nat.le_max_right M m))))
  fun k =>
    let I := x.val k
    And.intro
      (FiniteRatio.le_of_forall_dyadic (K := K) (fun m => le_of_certificate (all m k).left (prove
          rationalRing rationalRingLaws (.cons I.lower (.cons c (.cons e (.cons K (.cons (dyadic m)
          (Variables.nil rationalRing)))))) (.add e0 (.add e1 (.add e2 (.mul e3 e4))))
          (.add (.add (.add e1 e2) (.mul e3 e4)) e0) rfl)))
      (FiniteRatio.le_of_forall_dyadic (K := K) (fun m => le_of_certificate (all m k).right (prove
          rationalRing rationalRingLaws (.cons c (.cons e (.cons I.upper (.cons K (.cons (dyadic m)
          (Variables.nil rationalRing)))))) (.add (.sub e0 e1) e2) (.add (.add e2 (.mul e3 e4))
          (.sub e0 (.add e1 (.mul e3 e4)))) rfl)))

/-- The number `x` is within `e` of `c` exactly when the lower endpoint at every level `m` is at 
most `e + 2 ^ -m` away from `c`. -/
theorem near_iff_approximation :
    Iff (Near x c e) (∀ m, Le ((x.approximation m).sub c).abs (e.add (dyadic m))) :=
  Iff.intro
    (fun h m => le_trans ((near_approximation x m).distance h)
      (le_of_equivalent (prove rationalRing rationalRingLaws (.cons (dyadic m) (.cons e
          (Variables.nil rationalRing))) (.add e0 e1) (.add e1 e0) rfl)))
    (fun h => near_of_dyadic (K := (one.add one)) Nat.zero (add_le_add FiniteRatio.zero_le_one
        FiniteRatio.zero_le_one) (fun m _ => ((near_approximation x m).move (h m)).same
          (equivalent_refl c) (prove rationalRing rationalRingLaws (.cons (dyadic m) (.cons e
              (Variables.nil rationalRing))) (.add e0 (.add e1 e0)) (.add e1 (.mul (.add .one .one)
              e0)) rfl)))

/-- From some index on, numbers that approximate `x` are at most `e + 2 ^ -m` away from `c`. -/
theorem Near.approximates {s : Nat → FiniteRatio} (h : Near x c e) (g : Approximates s x.val)
    (m : Nat) : Exists (fun N => ∀ n, Nat.le N n → Le ((s n).sub c).abs (e.add (dyadic m))) :=
  (g m).elim (fun N hN => Exists.intro N (fun n l =>
    let I := x.val m
    abs_le
      (le_of_certificate (add_le_add (hN n l).right (add_le_add (h m).left (width_le x m))) (prove
          rationalRing rationalRingLaws (.cons (s n) (.cons c (.cons I.upper (.cons e (.cons (dyadic
          m) (.cons I.lower (Variables.nil rationalRing))))))) (.add (.sub e0 e1) (.add e2
          (.add (.add e1 e3) e4))) (.add (.add e3 e4) (.add e0 (.add e5 (.sub e2 e5)))) rfl))
      (le_of_certificate (add_le_add (hN n l).left (add_le_add (h m).right (width_le x m))) (prove
          rationalRing rationalRingLaws (.cons (s n) (.cons c (.cons I.upper (.cons (dyadic m)
          (.cons e (.cons I.lower (Variables.nil rationalRing))))))) (.add (.neg (.sub e0 e1))
          (.add e0 (.add e2 e3))) (.add (.add e4 e3) (.add e5 (.add (.sub e1 e4) (.sub e2 e5))))
          rfl))))

end Omega.RatioInterval.Sequence.RealNumber
