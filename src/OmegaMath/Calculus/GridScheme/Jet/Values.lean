/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Jet2
public import OmegaMath.Calculus.GridScheme.Wave.Cone

/-!
Omega original.

Three neighbouring values of a grid and second-order jets. Over a commutative ring the jet
`a₀ + a₁ η + a₂ η²` has the values `a₀ - a₁ h + a₂ h²`, `a₀` and `a₀ + a₁ h + a₂ h²` at the
distances `-h`, `0` and `h`. The jets and the triples of values correspond one to one exactly when
`2 h` is invertible, and two jets with the same values are equal exactly when `2 h` is not a zero
divisor. Products of functions correspond to products in the ring `R[η] / (η³)` only up to a
multiple of `h²`.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop}

/-- The value `a₀ + a₁ t + a₂ t²` of a jet at the distance `t`. -/
def jetValue (r : CommRingOps A relation) (a : RingJet2 A) (t : A) : A :=
  (r.add (r.add a.j0 (r.mul a.j1 t)) (r.mul a.j2 (r.mul t t)))

/-- The jet `a` has the values `x`, `y`, `z` at the distances `-h`, `0`, `h`. -/
def HasValues (r : CommRingOps A relation) (h : A) (a : RingJet2 A) (x y z : A) : Prop :=
  And (r.eqv (jetValue r a (r.neg h)) x)
    (And (r.eqv (jetValue r a r.zero) y) (r.eqv (jetValue r a h) z))

/-- The jet of the values `x`, `y`, `z` with the coefficients `y`, `(z - x) g` and
`(z - 2 y + x) 2 g²`. If `g` is the inverse of `2 h`, these are the two difference quotients
`(z - x) / (2 h)` and `(z - 2 y + x) / (2 h²)`. -/
def threeJet (r : CommRingOps A relation) (g x y z : A) : RingJet2 A :=
  ⟨y, (r.mul (r.sub z x) g), (r.mul (r.add (r.sub z y) (r.sub x y)) (r.add (r.mul g g) (r.mul g
      g)))⟩

section Ring

variable {r : CommRingOps A relation} (law : r.Laws)
include law

/-- If `g` is the inverse of `2 h`, the jet of three values has these values. -/
theorem threeJet_hasValues {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (x y z : A) :
    HasValues r h (threeJet r g x y z) x y z :=
  have double (c : A) : r.eqv (r.mul c (r.mul (r.add h h) g)) (r.mul c r.one) := law.mul_congr
      (law.refl c) unit
  And.intro
    (eqv_of_sum law (law.add_congr (double (r.mul (r.add (r.sub z y) (r.sub x y)) (r.mul h g)))
        (double (r.sub x y))) (prove r law (.cons y (.cons z (.cons x (.cons g (.cons h
        (Variables.nil r)))))) (.add (.add (.add e0 (.mul (.mul (.sub e1 e2) e3) (.neg e4)))
        (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0)) (.add (.mul e3 e3) (.mul e3 e3)))
        (.mul (.neg e4) (.neg e4)))) (.add (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0)) (.mul e4
        e3)) .one) (.mul (.sub e2 e0) .one))) (.add e2 (.add (.mul (.mul (.add (.sub e1 e0) (.sub e2
        e0)) (.mul e4 e3)) (.mul (.add e4 e4) e3)) (.mul (.sub e2 e0) (.mul (.add e4 e4) e3))))
        rfl))
    (And.intro
      (prove r law (.cons y (.cons z (.cons x (.cons g (Variables.nil r))))) (.add (.add e0
          (.mul (.mul (.sub e1 e2) e3) .zero)) (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0))
          (.add (.mul e3 e3) (.mul e3 e3))) (.mul .zero .zero))) e0 rfl)
      (eqv_of_sum law (law.add_congr (double (r.mul (r.add (r.sub z y) (r.sub x y)) (r.mul h g)))
          (double (r.sub z y))) (prove r law (.cons y (.cons z (.cons x (.cons g (.cons h
          (Variables.nil r)))))) (.add (.add (.add e0 (.mul (.mul (.sub e1 e2) e3) e4))
          (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0)) (.add (.mul e3 e3) (.mul e3 e3))) (.mul e4
          e4))) (.add (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0)) (.mul e4 e3)) .one)
          (.mul (.sub e1 e0) .one))) (.add e1 (.add (.mul (.mul (.add (.sub e1 e0) (.sub e2 e0))
          (.mul e4 e3)) (.mul (.add e4 e4) e3)) (.mul (.sub e1 e0) (.mul (.add e4 e4) e3)))) rfl)))

/-- **Three values and a jet are the same data.** Let `g` be the inverse of `2 h`. A jet has the
values `x`, `y`, `z` at `-h`, `0`, `h` if and only if it is the jet of these values. -/
theorem hasValues_iff {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (a : RingJet2 A) (x y z :
    A) :
    Iff (HasValues r h a x y z) (RingJet2.Equivalent r a (threeJet r g x y z)) :=
  have double (c : A) : r.eqv (r.mul c (r.mul (r.add h h) g)) (r.mul c r.one) := law.mul_congr
      (law.refl c) unit
  Iff.intro
    (fun v =>
      have scale (c : A) {s t : A} (e : r.eqv s t) : r.eqv (r.mul s c) (r.mul t c) :=
        law.mul_congr e (law.refl c)
      And.intro
        (eqv_of_sum law v.right.left (prove r law (.cons a.j0 (.cons y (.cons a.j1 (.cons a.j2
            (Variables.nil r))))) (.add e0 e1) (.add e1 (.add (.add e0 (.mul e2 .zero)) (.mul e3
            (.mul .zero .zero)))) rfl))
        (And.intro
          (eqv_of_sum law (law.add_congr (scale g v.right.right) (law.add_congr (law.symm (scale g
              v.left)) (law.symm (double a.j1)))) (prove r law (.cons a.j1 (.cons z (.cons g (.cons
              a.j0 (.cons h (.cons a.j2 (.cons x (Variables.nil r)))))))) (.add e0 (.add (.mul e1
              e2) (.add (.mul (.add (.add e3 (.mul e0 (.neg e4))) (.mul e5 (.mul (.neg e4)
              (.neg e4)))) e2) (.mul e0 (.mul (.add e4 e4) e2))))) (.add (.mul (.sub e1 e6) e2)
              (.add (.mul (.add (.add e3 (.mul e0 e4)) (.mul e5 (.mul e4 e4))) e2) (.add (.mul e6
              e2) (.mul e0 .one)))) rfl))
          (eqv_of_sum law (law.add_congr (scale (r.add (r.mul g g) (r.mul g g)) v.right.right)
              (law.add_congr (scale (r.add (r.mul g g) (r.mul g g)) v.left) (law.add_congr (law.symm
              (scale (r.add (r.add (r.mul g g) (r.mul g g)) (r.add (r.mul g g) (r.mul g g)))
              v.right.left)) (law.add_congr (law.symm (double (r.mul a.j2 (r.mul (r.add h h) g))))
              (law.symm (double a.j2)))))) (prove r law (.cons a.j2 (.cons z (.cons g (.cons x
              (.cons a.j0 (.cons a.j1 (.cons h (.cons y (Variables.nil r))))))))) (.add e0
              (.add (.mul e1 (.add (.mul e2 e2) (.mul e2 e2))) (.add (.mul e3 (.add (.mul e2 e2)
              (.mul e2 e2))) (.add (.mul (.add (.add e4 (.mul e5 .zero)) (.mul e0 (.mul .zero
              .zero))) (.add (.add (.mul e2 e2) (.mul e2 e2)) (.add (.mul e2 e2) (.mul e2 e2))))
              (.add (.mul (.mul e0 (.mul (.add e6 e6) e2)) (.mul (.add e6 e6) e2)) (.mul e0
              (.mul (.add e6 e6) e2))))))) (.add (.mul (.add (.sub e1 e7) (.sub e3 e7))
              (.add (.mul e2 e2) (.mul e2 e2))) (.add (.mul (.add (.add e4 (.mul e5 e6)) (.mul e0
              (.mul e6 e6))) (.add (.mul e2 e2) (.mul e2 e2))) (.add (.mul (.add (.add e4 (.mul e5
              (.neg e6))) (.mul e0 (.mul (.neg e6) (.neg e6)))) (.add (.mul e2 e2) (.mul e2 e2)))
              (.add (.mul e7 (.add (.add (.mul e2 e2) (.mul e2 e2)) (.add (.mul e2 e2) (.mul e2
              e2)))) (.add (.mul (.mul e0 (.mul (.add e6 e6) e2)) .one) (.mul e0 .one)))))) rfl))))
    (fun e =>
      have same (t : A) : r.eqv (jetValue r a t) (jetValue r (threeJet r g x y z) t) :=
        law.add_congr (law.add_congr e.left (law.mul_congr e.right.left (law.refl t)))
          (law.mul_congr e.right.right (law.refl _))
      have v := threeJet_hasValues law unit x y z
      And.intro (law.trans (same _) v.left)
        (And.intro (law.trans (same _) v.right.left) (law.trans (same _) v.right.right)))

/-- **When every three values come from a jet.** This holds if and only if `2 h` is invertible. -/
theorem exists_jet_iff (h : A) :
    Iff (∀ x y z, Exists fun a => HasValues r h a x y z)
      (Exists fun g => r.eqv (r.mul (r.add h h) g) r.one) :=
  Iff.intro
    (fun all => (all r.zero r.zero r.one).elim (fun a v => Exists.intro a.j1
      (eqv_of_sum law (law.add_congr v.right.right (law.symm v.left)) (prove r law (.cons h (.cons
          a.j1 (.cons a.j0 (.cons a.j2 (Variables.nil r))))) (.add (.mul (.add e0 e0) e1) (.add .one
          (.add (.add e2 (.mul e1 (.neg e0))) (.mul e3 (.mul (.neg e0) (.neg e0)))))) (.add .one
          (.add (.add (.add e2 (.mul e1 e0)) (.mul e3 (.mul e0 e0))) .zero)) rfl))))
    (fun e x y z => e.elim (fun g unit =>
      Exists.intro (threeJet r g x y z) (threeJet_hasValues law unit x y z)))

/-- **When three values determine the jet.** Two jets with the same values at `-h`, `0`, `h` are
always equal if and only if `2 h` is not a zero divisor. -/
theorem jet_unique_iff (h : A) :
    Iff (∀ a b x y z, HasValues r h a x y z → HasValues r h b x y z → RingJet2.Equivalent r a b)
      (∀ x, r.eqv (r.mul (r.add h h) x) r.zero → r.eqv x r.zero) :=
  Iff.intro
    (fun unique x e =>
      have hx (c : A) : r.eqv (r.mul (r.mul (r.add h h) x) c) (r.mul r.zero c) := law.mul_congr e
          (law.refl c)
      (unique ⟨r.zero, (r.mul h x), x⟩ ⟨r.zero, r.zero, r.zero⟩ r.zero r.zero r.zero
        (And.intro
          (prove r law (.cons h (.cons x (Variables.nil r))) (.add (.add .zero (.mul (.mul e0 e1)
              (.neg e0))) (.mul e1 (.mul (.neg e0) (.neg e0)))) .zero rfl)
          (And.intro (prove r law (.cons h (.cons x (Variables.nil r))) (.add (.add .zero
              (.mul (.mul e0 e1) .zero)) (.mul e1 (.mul .zero .zero))) .zero rfl)
            (eqv_of_sum law (hx h) (prove r law (.cons h (.cons x (Variables.nil r)))
                (.add (.add (.add .zero (.mul (.mul e0 e1) e0)) (.mul e1 (.mul e0 e0))) (.mul .zero
                e0)) (.add .zero (.mul (.mul (.add e0 e0) e1) e0)) rfl))))
        (And.intro (prove r law (.cons h (Variables.nil r)) (.add (.add .zero (.mul .zero
            (.neg e0))) (.mul .zero (.mul (.neg e0) (.neg e0)))) .zero rfl)
          (And.intro (prove r law (Variables.nil r) (.add (.add .zero (.mul .zero .zero))
              (.mul .zero (.mul .zero .zero))) .zero rfl)
            (prove r law (.cons h (Variables.nil r)) (.add (.add .zero (.mul .zero e0)) (.mul .zero
                (.mul e0 e0))) .zero rfl)))).right.right)
    (fun regular a b x y z v w =>
      have equal {s t : A} (e : r.eqv (r.sub s t) r.zero) : r.eqv s t :=
        eqv_of_sum law e (prove r law (.cons s (.cons t (Variables.nil r))) (.add e0 .zero) (.add e1
            (.sub e0 e1)) rfl)
      have first : r.eqv a.j0 b.j0 := eqv_of_sum law (law.add_congr v.right.left (law.symm
          w.right.left)) (prove r law (.cons a.j0 (.cons y (.cons b.j0 (.cons b.j1 (.cons b.j2
          (.cons a.j1 (.cons a.j2 (Variables.nil r)))))))) (.add e0 (.add e1 (.add (.add e2 (.mul e3
          .zero)) (.mul e4 (.mul .zero .zero))))) (.add e2 (.add (.add (.add e0 (.mul e5 .zero))
          (.mul e6 (.mul .zero .zero))) e1)) rfl)
      have third : r.eqv (r.mul (r.add h h) (r.mul h (r.sub a.j2 b.j2))) r.zero :=
        eqv_of_sum law (law.add_congr v.right.right (law.add_congr (law.symm w.right.right)
            (law.add_congr v.left (law.add_congr (law.symm w.left) (law.add_congr (law.symm first)
            (law.symm first)))))) (prove r law (.cons h (.cons a.j2 (.cons b.j2 (.cons z (.cons b.j0
            (.cons b.j1 (.cons x (.cons a.j0 (.cons a.j1 (Variables.nil r))))))))))
            (.add (.mul (.add e0 e0) (.mul e0 (.sub e1 e2))) (.add e3 (.add (.add (.add e4 (.mul e5
            e0)) (.mul e2 (.mul e0 e0))) (.add e6 (.add (.add (.add e4 (.mul e5 (.neg e0))) (.mul e2
            (.mul (.neg e0) (.neg e0)))) (.add e7 e7)))))) (.add .zero (.add (.add (.add e7
            (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) e0))
            (.mul e1 (.mul e0 e0))) (.add e3 (.add (.add (.add e7
            (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
            (.neg e0))) (.mul e1 (.mul (.neg e0) (.neg e0)))) (.add e6 (.add e4 e4)))))) rfl)
      have fourth := regular _ third
      And.intro first (And.intro
        (equal (regular _ (eqv_of_sum law (law.add_congr v.right.right (law.add_congr (law.symm
            w.right.right) (law.add_congr (law.symm v.left) w.left))) (prove r law (.cons h (.cons
            a.j1 (.cons b.j1 (.cons z (.cons b.j0 (.cons b.j2 (.cons a.j0 (.cons a.j2 (.cons x
            (Variables.nil r)))))))))) (.add (.mul (.add e0 e0) (.sub e1 e2)) (.add e3
            (.add (.add (.add e4 (.mul e2 e0)) (.mul e5 (.mul e0 e0))) (.add (.add (.add e6 (.mul e1
            (.neg e0))) (.mul e7 (.mul (.neg e0) (.neg e0))))
            (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
            (.add .zero (.add (.add (.add e6 (.mul e1 e0)) (.mul e7 (.mul e0 e0))) (.add e3
            (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
            (.add (.add e4 (.mul e2 (.neg e0))) (.mul e5 (.mul (.neg e0) (.neg e0)))))))) rfl))))
        (equal (regular _ (eqv_of_sum law (law.add_congr fourth fourth) (prove r law (.cons h (.cons
            a.j2 (.cons b.j2 (Variables.nil r)))) (.add (.mul (.add e0 e0) (.sub e1 e2)) (.add .zero
            .zero)) (.add .zero (.add (.mul e0 (.sub e1 e2)) (.mul e0 (.sub e1 e2)))) rfl))))))

/-! ### Products -/

/-- **Products of functions.** Let `g` be the inverse of `2 h`, and let `a` and `b` be the jets of
the values `x`, `y`, `z` and `x'`, `y'`, `z'`. The jet of the products `x x'`, `y y'`, `z z'` is the
product `a b` in `R[η] / (η³)` plus `h² ((a₁ b₂ + a₂ b₁) η + a₂ b₂ η²)`. -/
theorem threeJet_mul {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (x y z x' y' z' : A) :
    let a := threeJet r g x y z
    let b := threeJet r g x' y' z'
    RingJet2.Equivalent r (threeJet r g (r.mul x x') (r.mul y y') (r.mul z z'))
      (RingJet2.add r (RingJet2.mul r a b)
        ⟨r.zero, (r.mul (r.mul h h) (r.add (r.mul a.j1 b.j2) (r.mul a.j2 b.j1))), (r.mul (r.mul h h)
            (r.mul a.j2 b.j2))⟩) :=
  let a := threeJet r g x y z
  let b := threeJet r g x' y' z'
  let c := RingJet2.add r (RingJet2.mul r a b)
    ⟨r.zero, (r.mul (r.mul h h) (r.add (r.mul a.j1 b.j2) (r.mul a.j2 b.j1))), (r.mul (r.mul h h)
        (r.mul a.j2 b.j2))⟩
  have v := threeJet_hasValues law unit x y z
  have w := threeJet_hasValues law unit x' y' z'
  have l := RingJet2.ringLaws law
  l.symm ((hasValues_iff law unit c _ _ _).mp (And.intro
    (law.trans (prove r law (.cons a.j0 (.cons b.j0 (.cons b.j1 (.cons a.j1 (.cons h (.cons b.j2
        (.cons a.j2 (Variables.nil r)))))))) (.add (.add (.add (.mul e0 e1) .zero)
        (.mul (.add (.add (.mul e0 e2) (.mul e3 e1)) (.mul (.mul e4 e4) (.add (.mul e3 e5) (.mul e6
        e2)))) (.neg e4))) (.mul (.add (.add (.add (.mul e0 e5) (.mul e3 e2)) (.mul e6 e1))
        (.mul (.mul e4 e4) (.mul e6 e5))) (.mul (.neg e4) (.neg e4)))) (.mul (.add (.add e0 (.mul e3
        (.neg e4))) (.mul e6 (.mul (.neg e4) (.neg e4)))) (.add (.add e1 (.mul e2 (.neg e4)))
        (.mul e5 (.mul (.neg e4) (.neg e4))))) rfl) (law.mul_congr v.left w.left))
    (And.intro
      (law.trans (prove r law (.cons a.j0 (.cons b.j0 (.cons b.j1 (.cons a.j1 (.cons h (.cons b.j2
          (.cons a.j2 (Variables.nil r)))))))) (.add (.add (.add (.mul e0 e1) .zero)
          (.mul (.add (.add (.mul e0 e2) (.mul e3 e1)) (.mul (.mul e4 e4) (.add (.mul e3 e5)
          (.mul e6 e2)))) .zero)) (.mul (.add (.add (.add (.mul e0 e5) (.mul e3 e2)) (.mul e6 e1))
          (.mul (.mul e4 e4) (.mul e6 e5))) (.mul .zero .zero))) (.mul (.add (.add e0 (.mul e3
          .zero)) (.mul e6 (.mul .zero .zero))) (.add (.add e1 (.mul e2 .zero)) (.mul e5 (.mul .zero
          .zero)))) rfl)
        (law.mul_congr v.right.left w.right.left))
      (law.trans (prove r law (.cons a.j0 (.cons b.j0 (.cons b.j1 (.cons a.j1 (.cons h (.cons b.j2
          (.cons a.j2 (Variables.nil r)))))))) (.add (.add (.add (.mul e0 e1) .zero)
          (.mul (.add (.add (.mul e0 e2) (.mul e3 e1)) (.mul (.mul e4 e4) (.add (.mul e3 e5)
          (.mul e6 e2)))) e4)) (.mul (.add (.add (.add (.mul e0 e5) (.mul e3 e2)) (.mul e6 e1))
          (.mul (.mul e4 e4) (.mul e6 e5))) (.mul e4 e4))) (.mul (.add (.add e0 (.mul e3 e4))
          (.mul e6 (.mul e4 e4))) (.add (.add e1 (.mul e2 e4)) (.mul e5 (.mul e4 e4)))) rfl)
        (law.mul_congr v.right.right w.right.right)))))

end Ring

end Omega.GridScheme
