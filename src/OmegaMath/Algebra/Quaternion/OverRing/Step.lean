/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Algebra.Quaternion.OverRing

/-!
Omega original.

Implicit quaternion steps `(T + pA) X = (T + qA) X₀` over any commutative ring: the exact relation
between the squared norms of the two ends, and the inner product of the two ends of a Cayley step.
The scalar `T` keeps the statements usable before denominators are cleared; `T = 1` is the step
as it is usually written.
-/

noncomputable section

@[expose] public section

namespace Omega.RingQuaternion

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The factor `t + p a` with a scalar part `t`. -/
def affine (t p : A) (a : RingQuaternion A) : RingQuaternion A := add r (scalar r t) (scale r p a)

/-- The squared norm `t² + 2 t p w + p² N(a)` of `t + p a`, where `w` is the real part of `a`. -/
def affineNorm (t p : A) (a : RingQuaternion A) : A :=
  r.add (r.add (r.mul t t) (r.mul (r.mul r.two (r.mul t p)) a.w))
    (r.mul (r.mul p p) (normSq r a))

variable {r} (law : r.Laws)
include law

open Polynomial

/-- The squared norm of `t + p a` is `t² + 2 t p w + p² N(a)`. -/
theorem normSq_affine (t p : A) (a : RingQuaternion A) :
    r.eqv (normSq r (affine r t p a)) (affineNorm r t p a) :=
  let vars := Variables.cons t (Variables.cons p (values a (Variables.nil r)))
  let V := variables Nat.zero.succ.succ
  let e := exprRing
  prove r law vars (normSq e (affine e e0 e1 V)) (affineNorm e e0 e1 V) rfl

/-- For a pure quaternion the squared norm of `t + p a` is `t² + p² N(a)`. -/
theorem affineNorm_of_pure (t p : A) {a : RingQuaternion A} (pure : Pure r a) :
    r.eqv (affineNorm r t p a) (r.add (r.mul t t) (r.mul (r.mul p p) (normSq r a))) :=
  have cross := law.trans (law.mul_congr (law.refl (r.mul r.two (r.mul t p))) pure)
    (law.mul_zero (r.mul r.two (r.mul t p)))
  law.add_congr (law.trans (law.add_congr (law.refl (r.mul t t)) cross)
    (law.add_zero (r.mul t t))) (law.refl (r.mul (r.mul p p) (normSq r a)))

/-- Every solution of `(t + p a) x = (t + q a) x₀` has
`(t² + 2 t p w + p² N(a)) N(x) = (t² + 2 t q w + q² N(a)) N(x₀)`, for any generator `a` with
real part `w` and any start `x₀`. -/
theorem step_normSq (t p q : A) (a : RingQuaternion A) {x₀ x : RingQuaternion A}
    (step : Equivalent r (mul r (affine r t p a) x) (mul r (affine r t q a) x₀)) :
    r.eqv (r.mul (affineNorm r t p a) (normSq r x)) (r.mul (affineNorm r t q a) (normSq r x₀)) :=
  have side (k : A) (y : RingQuaternion A) :
      r.eqv (normSq r (mul r (affine r t k a) y)) (r.mul (affineNorm r t k a) (normSq r y)) :=
    law.trans (normSq_mul law (affine r t k a) y)
      (law.mul_congr (normSq_affine law t k a) (law.refl (normSq r y)))
  law.trans (law.symm (side p x)) (law.trans (normSq_congr law step) (side q x₀))

/-- For a pure `s`, every solution of `(t - s) x = (t + s) x₀` has
`(t² + N(s)) ⟨x₀, x⟩ = (t² - N(s)) N(x₀)`, for any start `x₀`. -/
theorem cayley_step_dot (t : A) {s x₀ x : RingQuaternion A} (pure : Pure r s)
    (step : Equivalent r (mul r (sub r (scalar r t) s) x) (mul r (add r (scalar r t) s) x₀)) :
    r.eqv (r.mul (r.add (r.mul t t) (normSq r s)) (dot r x₀ x))
      (r.mul (r.sub (r.mul t t) (normSq r s)) (normSq r x₀)) :=
  let u : RingQuaternion A := ⟨r.zero, s.x, s.y, s.z⟩
  have flat : Equivalent r s u := And.intro pure (refl law s).right
  let plus := add r (scalar r t) u
  let minus := sub r (scalar r t) u
  let vars := Variables.cons t (Variables.cons s.x (Variables.cons s.y (Variables.cons s.z
    (values x₀ (values x (Variables.nil r))))))
  let e := exprRing
  let U : RingQuaternion Expr := ⟨.zero, e1, e2, e3⟩
  let V := variables Nat.zero.succ.succ.succ.succ
  let W := variables Nat.zero.succ.succ.succ.succ.succ.succ.succ.succ
  let P := add e (scalar e e0) U
  let M := sub e (scalar e e0) U
  have hPlus : Equivalent r (add r (scalar r t) s) plus :=
    add_congr law (refl law (scalar r t)) flat
  have hMinus : Equivalent r (sub r (scalar r t) s) minus :=
    add_congr law (refl law (scalar r t)) (And.intro (law.neg_congr flat.left)
      (refl law (neg r s)).right)
  have flatStep : Equivalent r (mul r minus x) (mul r plus x₀) :=
    trans law (mul_congr law (symm law hMinus) (refl law x))
      (trans law step (mul_congr law hPlus (refl law x₀)))
  have norm := normSq_congr law flat
  have left := prove r law vars (e.mul (e.add (e.mul e0 e0) (normSq e U)) (dot e V W))
    (dot e V (mul e P (mul e M W))) rfl
  have right := prove r law vars (dot e V (mul e P (mul e P V)))
    (e.mul (e.sub (e.mul e0 e0) (normSq e U)) (normSq e V)) rfl
  law.trans (law.mul_congr (law.add_congr (law.refl (r.mul t t)) norm) (law.refl (dot r x₀ x)))
    (law.trans left
      (law.trans (dot_congr law (refl law x₀) (mul_congr law (refl law plus) flatStep))
        (law.trans right
          (law.mul_congr (law.sub_congr (law.refl (r.mul t t)) (law.symm norm))
            (law.refl (normSq r x₀))))))

/-- For a pure `s`, both ends of `(t - s) x = (t + s) x₀` have the same squared norm after
multiplication by `t² + N(s)`. -/
theorem cayley_step_normSq (t : A) {s x₀ x : RingQuaternion A} (pure : Pure r s)
    (step : Equivalent r (mul r (sub r (scalar r t) s) x) (mul r (add r (scalar r t) s) x₀)) :
    r.eqv (r.mul (r.add (r.mul t t) (normSq r s)) (normSq r x))
      (r.mul (r.add (r.mul t t) (normSq r s)) (normSq r x₀)) :=
  let vars := Variables.cons t (values s (Variables.nil r))
  let e := exprRing
  let V := variables Nat.zero.succ
  let unit := Expr.one
  have minus : Equivalent r (sub r (scalar r t) s) (affine r t (r.neg r.one) s) :=
    certify law vars (sub e (scalar e e0) V) (affine e e0 unit.neg V) rfl rfl rfl rfl
  have plus : Equivalent r (add r (scalar r t) s) (affine r t r.one s) :=
    certify law vars (add e (scalar e e0) V) (affine e e0 unit V) rfl rfl rfl rfl
  have base := step_normSq law t (r.neg r.one) r.one s (trans law
    (mul_congr law (symm law minus) (refl law x)) (trans law step
      (mul_congr law plus (refl law x₀))))
  have below := law.trans (affineNorm_of_pure law t (r.neg r.one) pure)
    (prove r law vars (e.add (e.mul e0 e0) (e.mul (e.mul unit.neg unit.neg) (normSq e V)))
      (e.add (e.mul e0 e0) (normSq e V)) rfl)
  have above := law.trans (affineNorm_of_pure law t r.one pure)
    (prove r law vars (e.add (e.mul e0 e0) (e.mul (e.mul unit unit) (normSq e V)))
      (e.add (e.mul e0 e0) (normSq e V)) rfl)
  law.trans (law.mul_congr (law.symm below) (law.refl (normSq r x)))
    (law.trans base (law.mul_congr above (law.refl (normSq r x₀))))

end Omega.RingQuaternion
