/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Standard
public import OmegaMath.Calculus.GridScheme.Exact.CosineFlow
public import OmegaMath.Calculus.GridScheme.Exact.MovingPeakError
public import OmegaMath.Calculus.GridScheme.Exact.Plane

/-!
Omega original.

The standing wave `cos (b t) sin (a x)` for rational `a` and `b`, a solution of the equation
`v_tt = v_xx + (a² - b²) v`, as an expression of the derivative calculus. At every grid point of the
line the computed enclosures of the fourth derivatives reach the bounds `a⁴ + 1` and `b⁴ + 1` at
some level of refinement. So the values are samples with computed Taylor constants, and the scheme
has an error of at most a computed constant times `h²`.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one natDiv ofNat ofInt)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open RatioInterval (Inside Ordered point inside_trans inside_refl)
open RatioInterval.Sequence (RealNumber)
open RatioInterval.Sequence.RealNumber
open Integral (StreamExtension)
open Integral.StreamExtension
open GridScheme (cosReal sinReal)

/-! ### Oscillating functions -/

variable {D : RatioInterval}

/-- The function `G` and its derivatives `a F`, `-a² G`, `-a³ F` and `a⁴ G`, where `a F` is the
derivative of `G` and `-a G` that of `F`. -/
def oscillation (a : FiniteRatio) (G F : StreamExtension D) (j : Nat) : StreamExtension D :=
  let A := constant D a
  Nat.casesOn (motive := fun _ => StreamExtension D) j G (fun j =>
    Nat.casesOn (motive := fun _ => StreamExtension D) j (A.mul F) (fun j =>
      Nat.casesOn (motive := fun _ => StreamExtension D) j (A.mul (A.mul G).neg) (fun j =>
        Nat.casesOn (motive := fun _ => StreamExtension D) j (A.mul (A.mul (A.mul F)).neg)
          (fun _ => A.mul (A.mul (A.mul (A.mul G).neg)).neg))))

/-- These functions are successive derivatives. -/
theorem successive_oscillation {a : FiniteRatio} {G F : StreamExtension D}
    (first : ((constant D a).mul F).Primitive G.value D)
    (second : ((constant D a).mul G).neg.Primitive F.value D) :
    Successive (oscillation a G F) 4 D :=
  let A := constant D a
  have scale {f H : StreamExtension D} (h : f.Primitive H.value D) :
      (A.mul f).Primitive (A.mul H).value D :=
    ((primitive_constant D a).mul (inside_refl D) h).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons H (.cons A (.cons f (Variables.nil
          (functionRing D))))) (.add (.mul .zero e0) (.mul e1 e2)) (.mul e1 e2) rfl)
          ((functionRingLaws D).refl (A.mul H))
  let P (j : Nat) : Prop := (oscillation a G F j.succ).Primitive (oscillation a G F j).value D
  fun j => Nat.casesOn (motive := fun j => Nat.lt j 4 → P j) j (fun _ => first) (fun j =>
    Nat.casesOn (motive := fun j => Nat.lt j.succ 4 → P j.succ) j (fun _ => scale second) (fun j =>
      Nat.casesOn (motive := fun j => Nat.lt j.succ.succ 4 → P j.succ.succ) j
        (fun _ => scale (scale first).neg) (fun j =>
          Nat.casesOn (motive := fun j => Nat.lt j.succ.succ.succ 4 → P j.succ.succ.succ) j
            (fun _ => scale (scale (scale second)).neg)
            (fun j h => False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)))))))))

/-- Successive derivatives of functions that agree on an interval of positive length agree. -/
theorem agree_of_successive {F H : Nat → StreamExtension D} {n : Nat} (f : Successive F n D)
    (h : Successive H n D) (start : (F 0).Agree (H 0) D) (positive : Lt D.lower D.upper) (j : Nat) :
    Nat.le j n → (F j).Agree (H j) D :=
  have i := inside_refl D
  Nat.rec (motive := fun j => Nat.le j n → (F j).Agree (H j) D) (fun _ => start)
    (fun j ih l => (f j l).agree ((h j l).of_overlap i (fun _ hx => (H j).convergent_value hx)
        (fun _ hx => (F j).convergent_value hx)
        (fun x hx => RatioInterval.Sequence.overlap_symm (ih (Nat.le_of_succ_le l) x hx)))
      i i (fun _ hx => (F j).convergent_value hx) positive) j

/-! ### The expression -/

/-- The expression `cos (b t) sin (a x)`. -/
def standingWave (a b : FiniteRatio) : PlaneExpression standard.Symbol :=
  .mul (.apply StandardSymbol.cos (.mul (.const b) .time))
    (.apply StandardSymbol.sin (.mul (.const a) .place))

/-- The value of `cos (b t) sin (a x)`. -/
def standingWaveValue (a b t x : FiniteRatio) : RealNumber :=
  (ring.mul (cosReal (b.mul t)) (sinReal (a.mul x)))

/-- The number `V` and its derivatives `a U`, `-a² V` and `-a³ U`, where `a U` is the derivative of
`V` and `-a V` that of `U`. -/
def oscillationValue (a : FiniteRatio) (V U : RealNumber) (j : Nat) : RealNumber :=
  Nat.casesOn (motive := fun _ => RealNumber) j V (fun j =>
    Nat.casesOn (motive := fun _ => RealNumber) j (ring.mul (ofRatio a) U) (fun j =>
      Nat.casesOn (motive := fun _ => RealNumber) j (ring.mul (ofRatio a) (ring.neg (ring.mul
          (ofRatio a) V))) (fun j =>
        Nat.casesOn (motive := fun _ => RealNumber) j (ring.mul (ofRatio a) (ring.neg (ring.mul
            (ofRatio a) (ring.mul (ofRatio a) U))))
          (fun _ => (ring.mul (ofRatio a) (ring.neg (ring.mul (ofRatio a) (ring.mul (ofRatio a)
              (ring.neg (ring.mul (ofRatio a) V))))))))))

/-- The derivatives of `cos (b t) sin (a x)` in `x`. -/
def standingWavePlace (a b t x : FiniteRatio) : Nat → RealNumber :=
  oscillationValue a (standingWaveValue a b t x) (ring.mul (cosReal (b.mul t)) (cosReal (a.mul x)))

/-- The derivatives of `cos (b t) sin (a x)` in `t`. -/
def standingWaveTime (a b t x : FiniteRatio) : Nat → RealNumber :=
  oscillationValue b (standingWaveValue a b t x) (ring.mul (ring.neg (sinReal (b.mul t))) (sinReal
      (a.mul x)))

variable {k : Nat} {a b t x y c : FiniteRatio} {q : Expression standard.Symbol}

private theorem inside_range (o : Ordered D) (h : Inside (point x) D)
    (e : Equal ((standard.value k D q).real h) (ofRatio y)) :
    Inside (point y) ((standard.value k D q).range k) :=
  let Q := standard.value k D q
  have near : RatioInterval.Sequence.Overlap (ofRatio y).val (Q.value x) :=
    RatioInterval.Sequence.overlap_trans_of_convergent (ofRatio y).property.nested
      (Q.real h).property.convergent (Q.nested_value h) (ringLaws.symm e) (Q.overlap_real h)
  have meets := RatioInterval.Sequence.overlap_trans_of_convergent (K := fun _ => Q.range k)
    (ofRatio y).property.nested (Q.convergent_value h) (fun _ _ _ => inside_refl _) near
    (Q.staysIn_range k o x h) 0
  And.intro meets.right meets.left

private theorem real_cosine (o : Ordered D) (h : Inside (point x) D)
    (e : Equal ((standard.value k D q).real h) (ofRatio y)) :
    Equal ((standard.value k D (.apply StandardSymbol.cos q)).real h) (cosReal y) :=
  let Q := standard.value k D q
  have i := inside_range o h e
  ringLaws.trans (real_compose (PowerSeries.cos (Q.range k)) (Q.ordered_range k o)
      (q := Q.ordered_range k) h e)
    (ringLaws.trans (atReal_ofRatio _ (Q.ordered_range k o) i)
      (GridScheme.real_cos i (equivalent_refl y)))

private theorem real_sine (o : Ordered D) (h : Inside (point x) D)
    (e : Equal ((standard.value k D q).real h) (ofRatio y)) :
    Equal ((standard.value k D (.apply StandardSymbol.sin q)).real h) (sinReal y) :=
  let Q := standard.value k D q
  have i := inside_range o h e
  ringLaws.trans (real_compose (PowerSeries.sin (Q.range k)) (Q.ordered_range k o)
      (q := Q.ordered_range k) h e)
    (ringLaws.trans (atReal_ofRatio _ (Q.ordered_range k o) i)
      (GridScheme.real_sin i (equivalent_refl y)))

private theorem real_product (h : Inside (point x) D) {r : Expression standard.Symbol}
    (e : Equal ((standard.value k D r).real h) (ofRatio y)) :
    Equal ((standard.value k D (.mul (.const c) r)).real h) (ofRatio (c.mul y)) :=
  ringLaws.trans (real_mul h (real_constant c h) e) (ringLaws.symm (ofRatio_isHom.map_mul c y))

private theorem real_oscillation (h : Inside (point x) D) {G F : StreamExtension D}
    {V U : RealNumber} (g : Equal (G.real h) V) (f : Equal (F.real h) U) (j : Nat) :
    Equal ((oscillation a G F j).real h) (oscillationValue a V U j) :=
  have s {H : StreamExtension D} {r : RealNumber} (e : Equal (H.real h) r) :
      Equal (((constant D a).mul H).real h) (ring.mul (ofRatio a) r) := real_mul h (real_constant a
          h) e
  let P (j : Nat) : Prop := Equal ((oscillation a G F j).real h) (oscillationValue a V U j)
  Nat.casesOn (motive := P) j g (fun j => Nat.casesOn (motive := fun j => P j.succ) j (s f)
    (fun j => Nat.casesOn (motive := fun j => P j.succ.succ) j (s (real_neg h (s g)))
      (fun j => Nat.casesOn (motive := fun j => P j.succ.succ.succ) j (s (real_neg h (s (s f))))
        (fun _ => s (real_neg h (s (s (real_neg h (s g)))))))))

/-! ### The symbolic derivatives -/

/-- The value of the symbolic derivative of order `j ≤ 4` in `x`. -/
theorem standingWave_place (o : Ordered D) (positive : Lt D.lower D.upper) (h : Inside (point x) D)
    (j : Nat) (hj : Nat.le j 4) :
    Equal ((standard.value k D (standard.iterated ((standingWave a b).atTime t) j)).real h)
      (standingWavePlace a b t x j) :=
  let q : Expression standard.Symbol := .mul (.const b) (.const t)
  let p : Expression standard.Symbol := .mul (.const a) .var
  let c : Expression standard.Symbol := .apply StandardSymbol.cos q
  let u : Expression standard.Symbol := .mul c (.apply StandardSymbol.sin p)
  let w : Expression standard.Symbol := .mul c (.apply StandardSymbol.cos p)
  let A := constant D a
  let B := constant D b
  let T := constant D t
  let I := Integral.StreamExtension.identity D
  let Z := standard.value k D (.apply StandardSymbol.sin q)
  let C := standard.value k D c
  let S := standard.value k D (.apply StandardSymbol.sin p)
  let K := standard.value k D (.apply StandardSymbol.cos p)
  let G := standard.value k D u
  let F := standard.value k D w
  have first : (A.mul F).Primitive G.value D :=
    (Library.primitive_derivative (L := standard) (k := k) o u rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons Z (.cons T (.cons B (.cons S (.cons C
          (.cons K (.cons I (.cons A (Variables.nil (functionRing D))))))))))
          (.add (.mul (.mul (.neg e0) (.add (.mul .zero e1) (.mul e2 .zero))) e3) (.mul e4 (.mul e5
          (.add (.mul .zero e6) (.mul e7 .one))))) (.mul e7 (.mul e4 e5)) rfl)
      ((functionRingLaws D).refl G)
  have second : (A.mul G).neg.Primitive F.value D :=
    (Library.primitive_derivative (L := standard) (k := k) o w rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons Z (.cons T (.cons B (.cons K (.cons C
          (.cons S (.cons I (.cons A (Variables.nil (functionRing D))))))))))
          (.add (.mul (.mul (.neg e0) (.add (.mul .zero e1) (.mul e2 .zero))) e3) (.mul e4
          (.mul (.neg e5) (.add (.mul .zero e6) (.mul e7 .one))))) (.neg (.mul e7 (.mul e4 e5)))
          rfl)
      ((functionRingLaws D).refl F)
  have cosine : Equal (C.real h) (cosReal (b.mul t)) :=
    real_cosine o h (real_product h (real_constant t h))
  have inner := real_product (k := k) (c := a) h (r := .var) (real_identity h)
  have all := agree_of_successive
    (Library.successive_derivatives (L := standard) (k := k) o u rfl 4)
    (successive_oscillation first second) ((functionRingLaws D).refl G) positive j hj
  ringLaws.trans (real_congr h h (all x h)) (real_oscillation h
    (real_mul h cosine (real_sine o h inner)) (real_mul h cosine (real_cosine o h inner)) j)

/-- The value of the symbolic derivative of order `j ≤ 4` in `t`. -/
theorem standingWave_time (o : Ordered D) (positive : Lt D.lower D.upper) (h : Inside (point t) D)
    (j : Nat) (hj : Nat.le j 4) :
    Equal ((standard.value k D (standard.iterated ((standingWave a b).atPlace x) j)).real h)
      (standingWaveTime a b t x j) :=
  let q : Expression standard.Symbol := .mul (.const b) .var
  let p : Expression standard.Symbol := .mul (.const a) (.const x)
  let s : Expression standard.Symbol := .apply StandardSymbol.sin p
  let u : Expression standard.Symbol := .mul (.apply StandardSymbol.cos q) s
  let w : Expression standard.Symbol := .mul (.neg (.apply StandardSymbol.sin q)) s
  let A := constant D a
  let B := constant D b
  let X := constant D x
  let I := Integral.StreamExtension.identity D
  let Z := standard.value k D (.apply StandardSymbol.sin q)
  let C := standard.value k D (.apply StandardSymbol.cos q)
  let S := standard.value k D s
  let K := standard.value k D (.apply StandardSymbol.cos p)
  let G := standard.value k D u
  let F := standard.value k D w
  have first : (B.mul F).Primitive G.value D :=
    (Library.primitive_derivative (L := standard) (k := k) o u rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons Z (.cons I (.cons B (.cons S (.cons C
          (.cons K (.cons X (.cons A (Variables.nil (functionRing D))))))))))
          (.add (.mul (.mul (.neg e0) (.add (.mul .zero e1) (.mul e2 .one))) e3) (.mul e4 (.mul e5
          (.add (.mul .zero e6) (.mul e7 .zero))))) (.mul e2 (.mul (.neg e0) e3)) rfl)
      ((functionRingLaws D).refl G)
  have second : (B.mul G).neg.Primitive F.value D :=
    (Library.primitive_derivative (L := standard) (k := k) o w rfl).transfer
      (prove (functionRing D) (functionRingLaws D) (.cons C (.cons I (.cons B (.cons S (.cons Z
          (.cons K (.cons X (.cons A (Variables.nil (functionRing D))))))))))
          (.add (.mul (.neg (.mul e0 (.add (.mul .zero e1) (.mul e2 .one)))) e3) (.mul (.neg e4)
          (.mul e5 (.add (.mul .zero e6) (.mul e7 .zero))))) (.neg (.mul e2 (.mul e0 e3))) rfl)
      ((functionRingLaws D).refl F)
  have inner := real_product (k := k) (c := b) h (r := .var) (real_identity h)
  have sine : Equal (S.real h) (sinReal (a.mul x)) :=
    real_sine o h (real_product h (real_constant x h))
  have all := agree_of_successive
    (Library.successive_derivatives (L := standard) (k := k) o u rfl 4)
    (successive_oscillation first second) ((functionRingLaws D).refl G) positive j hj
  ringLaws.trans (real_congr h h (all t h)) (real_oscillation h
    (real_mul h (real_cosine o h inner) sine) (real_mul h (real_neg h (real_sine o h inner)) sine)
        j)

end Omega.Elementary
