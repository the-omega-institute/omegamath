/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Domain
public import OmegaMath.Calculus.Functions.Taylor.Expression
public import OmegaMath.Calculus.GridScheme.Exact.Values
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

Taylor bounds from computed intervals of symbolic derivatives. An expression has a real number as
value at every rational point of an interval on which it passes its check, and this number depends
neither on the interval nor on the level of refinement. If the computed enclosure of the derivative
of order four on an interval has the magnitude `M`, then for two points `x` and `x + h` of the
interval the value at `x + h` differs from the cubic Taylor polynomial at `x` by at most
`M h⁴ / 24`. Conversely every bound of a derivative that holds on the interval is found by the
computation up to an arbitrary positive error.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary.Library

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open RatioInterval (Inside Ordered Mem point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber (Near Equal ring ringLaws ofRatio)
open Integral (StreamExtension)
open GridScheme (TaylorNear)

variable {L : Library} {k : Nat} {D : RatioInterval} {e : Expression L.Symbol}
variable {x h M N : FiniteRatio} {r s : RealNumber}

/-! ### The value of an expression at a point -/

/-- The real number `r` is the value of the expression at `x`: on every interval that contains `x`
and at every level of refinement at which the expression passes its check, the computed value at `x`
is `r`. -/
def IsValue (L : Library) (e : Expression L.Symbol) (x : FiniteRatio) (r : RealNumber) : Prop :=
  ∀ (k : Nat) (D : RatioInterval) (h : Inside (point x) D), Ordered D →
    Eq (L.check k D e) Bool.true → Equal ((L.value k D e).real h) r

/-- The value computed on one interval at one level is the value of the expression. -/
theorem isValue_real (o : Ordered D) (check : Eq (L.check k D e) Bool.true)
    (h : Inside (point x) D) : L.IsValue e x ((L.value k D e).real h) :=
  fun _ _ h' o' check' => StreamExtension.real_congr h' h
    (agree_value o' o h' h e check' check x (inside_refl (point x)))

/-- Equal numbers are values of the same expression at equal points. -/
theorem IsValue.congr {y : FiniteRatio} (v : L.IsValue e x r) (p : Equivalent x y) (g : Equal r s) :
    L.IsValue e y s := fun k D h o check =>
  have hx : Inside (point x) D := And.intro
    (FiniteRatio.le_trans h.left (FiniteRatio.ge_of_equivalent p))
    (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent p) h.right)
  ringLaws.trans (ringLaws.symm (StreamExtension.real_congr hx h (fun n =>
    RatioInterval.overlap_congr (RatioInterval.same_refl _)
      ((L.value k D e).value_congr hx p n) (RatioInterval.Sequence.overlap_self_iff.mpr
        ((L.value k D e).ordered_value hx) n)))) (ringLaws.trans (v k D hx o check) g)

/-! ### Computed bounds of derivatives -/

/-- The expression passes its check on `D` at the level `k`, and the computed enclosure of its
derivative of order `n` on `D` lies in `[-M, M]`. The three conditions are decided by computation.
-/
structure Computed (L : Library) (k : Nat) (D : RatioInterval) (e : Expression L.Symbol) (n : Nat)
    (M : FiniteRatio) : Prop where
  /-- The endpoints of the interval are in order. -/
  ordered : Ordered D
  /-- The check of the expression passes. -/
  check : Eq (L.check k D e) Bool.true
  /-- The computed enclosure of the derivative. -/
  bound : Le (L.enclosure k D (L.iterated e n)).magnitude M

/-- The computed truth value of these conditions. -/
def computed (L : Library) (k : Nat) (D : RatioInterval) (e : Expression L.Symbol) (n : Nat)
    (M : FiniteRatio) : Bool :=
  Bool.and (FiniteRatio.ble D.lower D.upper) (Bool.and (L.check k D e)
    (FiniteRatio.ble (L.enclosure k D (L.iterated e n)).magnitude M))

/-- The conditions hold exactly when the computed truth value is `true`. -/
theorem computed_iff {n : Nat} :
    Iff (Eq (L.computed k D e n M) Bool.true) (L.Computed k D e n M) :=
  Iff.intro
    (fun h =>
      have p := Bool.and_parts h
      have q := Bool.and_parts p.right
      Computed.mk (FiniteRatio.ble_iff.mp p.left) q.left (FiniteRatio.ble_iff.mp q.right))
    (fun h => Bool.and_join (FiniteRatio.ble_iff.mpr h.ordered)
      (Bool.and_join h.check (FiniteRatio.ble_iff.mpr h.bound)))

/-- A larger number is a bound as well. -/
theorem Computed.weaken {n : Nat} (c : L.Computed k D e n M) (l : Le M N) :
    L.Computed k D e n N := Computed.mk c.ordered c.check (FiniteRatio.le_trans c.bound l)

private theorem Computed.overlap {n : Nat} (c : L.Computed k D e n M) (hx : Inside (point x) D)
    (i : Nat) : RatioInterval.Overlap ((L.value k D (L.iterated e n)).value x i)
      (RatioInterval.ball M) :=
  RatioInterval.Sequence.overlap_mono
    ((L.value k D (L.iterated e n)).staysIn_range k c.ordered x hx i) (inside_refl _)
    (RatioInterval.inside_ball c.bound)

/-- The value of the derivative at a point of the interval is within the computed bound of zero. -/
theorem Computed.near {n : Nat} (c : L.Computed k D e n M) (hx : Inside (point x) D)
    (v : L.IsValue (L.iterated e n) x r) : Near r zero M :=
  (((L.value k D (L.iterated e n)).near_zero_iff hx).mpr (c.overlap hx)).congr
    (v k D hx c.ordered (check_iterated c.check n))

private theorem inside_between {y z : FiniteRatio} (o : Ordered D) (hx : Inside (point x) D)
    (hy : Inside (point y) D) (hz : Mem z ⟨x, y⟩) : Inside (point z) D :=
  (RatioInterval.mem_iff_of_ordered o).mp (RatioInterval.mem_of_between
    ((RatioInterval.mem_iff_of_ordered o).mpr hx) ((RatioInterval.mem_iff_of_ordered o).mpr hy) hz)

/-! ### Taylor bounds -/

/-- **Taylor formula of first order with a computed constant.** If the computed enclosure of the
second derivative on an interval that contains `x` and `x + h` lies in `[-M, M]`, then the value at
`x + h` differs from `r₀ + r₁ h` by at most `M h² / 2`, where `r₀` and `r₁` are the values of the
expression and of its derivative at `x`. -/
theorem Computed.near_line (c : L.Computed k D e 2 M) (hx : Inside (point x) D)
    (hh : Inside (point (x.add h)) D) {r₀ r₁ : RealNumber} (v₀ : L.IsValue e x r₀)
    (v₁ : L.IsValue (L.derivative e) x r₁) (next : L.IsValue e (x.add h) s) :
    Near (ring.sub s (ring.add r₀ (ring.mul r₁ (ofRatio h)))) zero (((natDiv 1 2).mul M).mul (h.mul
        h)) :=
  have check (n : Nat) := check_iterated c.check n
  have hM : Le zero M := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg _) c.bound
  ((successive_derivatives c.ordered e c.check 2).near_line hx hh hM
    (fun _ hy i => c.overlap (inside_between c.ordered hx hh hy) i)).congr
    (ringLaws.add_congr (next k D hh c.ordered c.check) (ringLaws.neg_congr
      (ringLaws.add_congr (v₀ k D hx c.ordered c.check)
        (ringLaws.mul_congr (v₁ k D hx c.ordered (check 1)) (ringLaws.refl (ofRatio h))))))

/-- **Taylor formula of third order with a computed constant.** If the computed enclosure of the
derivative of order four on an interval that contains `x` and `x + h` lies in `[-M, M]`, then the
value at `x + h` differs from `r 0 + r 1 h + r 2 h² / 2 + r 3 h³ / 6` by at most `M h⁴ / 24`, where
`r j` is the value of the derivative of order `j` at `x`. -/
theorem Computed.taylorNear (c : L.Computed k D e 4 M) (hx : Inside (point x) D)
    (hh : Inside (point (x.add h)) D) {r : Nat → RealNumber}
    (v : ∀ j, Nat.le j 3 → L.IsValue (L.iterated e j) x (r j))
    (next : L.IsValue e (x.add h) s) :
    TaylorNear h (((natDiv 1 24).mul M).mul (((h.mul h).mul h).mul h)) (r 0) (r 1)
      (ring.mul (r 2) (ofRatio (natDiv 1 2))) (ring.mul (r 3) (ofRatio (natDiv 1 6))) s :=
  have value (j : Nat) (hj : Nat.le j 3) := v j hj k D hx c.ordered (check_iterated c.check j)
  have hM : Le zero M := FiniteRatio.le_trans (RatioInterval.magnitude_nonneg _) c.bound
  ((successive_derivatives c.ordered e c.check 4).taylorNear hx hh hM
    (fun _ hy i => c.overlap (inside_between c.ordered hx hh hy) i)).congr (value 0 (Nat.zero_le 3))
    (value 1 (Nat.le_add_right 1 2)) (ringLaws.mul_congr (value 2 (Nat.le_succ 2)) (ringLaws.refl
        _))
    (ringLaws.mul_congr (value 3 (Nat.le_refl 3)) (ringLaws.refl _)) (next k D hh c.ordered c.check)
    (equivalent_refl _)

/-- **Every true bound is found by the computation.** If the expression passes its check on `D` at
some level and the values of its derivative of order `n` at the rational points of `D` are within
`M` of zero, then for every `ε > 0` the computed enclosure lies in `[-(M + ε), M + ε]` at some
level. -/
theorem exists_computed {n : Nat} (o : Ordered D) (check : Eq (L.check k D e) Bool.true)
    (b : ∀ x r, Inside (point x) D → L.IsValue (L.iterated e n) x r → Near r zero M)
    {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun m => L.Computed m D e n (M.add ε)) :=
  let F := L.value k D (L.iterated e n)
  have passes := check_iterated check n
  have stays : F.StaysIn D (RatioInterval.ball M) := fun x hx =>
    (F.near_zero_iff hx).mp (b x _ hx (isValue_real o passes hx))
  (enclosure_inside o passes stays hε).elim (fun N hN => (check_eventually o check).elim
    (fun N' hN' =>
      let m := Nat.max N N'
      have inside : Inside (L.enclosure m D (L.iterated e n)) (RatioInterval.ball (M.add ε)) :=
        inside_trans (hN m (Nat.le_max_left _ _)) (And.intro
          (FiniteRatio.le_of_equivalent (prove rationalRing rationalRingLaws (.cons M (.cons ε
              (Variables.nil rationalRing))) (.neg (.add e0 e1)) (.sub (.neg e0) e1) rfl))
              (FiniteRatio.le_refl _))
      have ordered := (L.value m D (L.iterated e n)).ordered_range m o
      Exists.intro m (Computed.mk o (hN' m (Nat.le_max_right _ _)) (FiniteRatio.max_le
        (FiniteRatio.abs_le_iff.mpr (And.intro inside.left
          (FiniteRatio.le_trans ordered inside.right)))
        (FiniteRatio.abs_le_iff.mpr (And.intro
          (FiniteRatio.le_trans inside.left ordered) inside.right))))))

end Omega.Elementary.Library
