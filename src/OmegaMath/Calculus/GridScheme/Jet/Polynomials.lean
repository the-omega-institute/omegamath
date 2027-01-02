/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Jet2
public import OmegaMath.Algebra.Semiring.TaylorQuotient
public import OmegaMath.Calculus.GridScheme.Jet.Values

/-!
Omega original.

The jet of three neighbouring values of a polynomial `p` and the jet `p(x + η)` in the ring
`R[η] / (η³)`. The two are equal for polynomials of degree at most two. For every polynomial their
difference is an explicit multiple of `h²`, and the cube shows that it does not vanish in general.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)

variable {A : Type} {relation : A → A → Prop}

/-- The jet `p(x + η)` of a polynomial, computed in the ring `R[η] / (η³)`. -/
def polynomialJet (r : CommRingOps A relation) (p : List A) (x : A) : RingJet2 A :=
  CoeffList.aeval (RingJet2.ring r).toCommSemiringOps (RingJet2.const r) p
    (RingJet2.add r (RingJet2.const r x) (RingJet2.eta r))

section Ring

variable {r : CommRingOps A relation} (law : r.Laws)
include law

/-- The coefficients of `p(x + η)` are the value and the divided-power derivatives of the orders one
and two at `x`. -/
theorem polynomialJet_eq (p : List A) (x : A) :
    let R := r.toCommSemiringOps
    RingJet2.Equivalent r (polynomialJet r p x)
      ⟨CoeffList.eval R p x, CoeffList.eval R (CoeffList.hasse R Nat.one p) x,
        CoeffList.eval R (CoeffList.hasse R Nat.one.succ p) x⟩ :=
  let R := r.toCommSemiringOps
  let lawR : R.Laws := law.toCommSemiringLaws
  let two := Nat.one.succ
  let J := SemiringJet.jets R two
  let T := (RingJet2.ring r).toCommSemiringOps
  let l := RingJet2.ringLaws law
  have hom : J.IsHom T SemiringJet.truncate :=
    And.intro (fun a b h => (SemiringJet.truncate_equivalent_iff r a b).mp h)
      (And.intro (And.intro (l.refl _) (l.refl _))
        (And.intro (fun _ _ => l.refl _) (fun a b => SemiringJet.truncate_mul law a b)))
  have read := CoeffList.aeval_hom (f := SemiringJet.const R) l.toCommSemiringLaws hom p
    (J.add (SemiringJet.const R x) (SemiringJet.eta R))
  have outer := SemiringJet.aeval_add_increment lawR two p x
  l.trans (l.symm read) (And.intro
    (law.trans (outer Nat.zero (Nat.zero_le two))
      (CoeffList.aeval_congr lawR lawR (R.isHom_id lawR) (CoeffList.hasse_zero lawR p)
        (law.refl x)))
    (And.intro (outer Nat.one (Nat.le.step (Nat.le_refl Nat.one))) (outer two (Nat.le_refl two))))

/-- **The jet of three values of a polynomial.** Let `g` be the inverse of `2 h`. Let `D` be the
divided-power derivative of `p` of order three at `x`, and let `V(t)` be the Taylor quotient of
order four, so that `p(x + t)` is the cubic Taylor polynomial plus `t⁴ V(t)`. The jet of the values
of `p` at `x - h`, `x`, `x + h` is `p(x + η)` plus `h²` times the jet with the coefficients `0`,
`D + h² g (V(h) - V(-h))` and `h g (V(h) + V(-h))`. -/
theorem threeJet_polynomial {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (p : List A)
    (x : A) :
    let R := r.toCommSemiringOps
    let D := CoeffList.eval R (CoeffList.hasse R Nat.one.succ.succ p) x
    let V := CoeffList.taylorQuotient R (fun a => a) Nat.one.succ.succ.succ p x
    RingJet2.Equivalent r
      (threeJet r g (CoeffList.eval R p (r.sub x h)) (CoeffList.eval R p x)
        (CoeffList.eval R p (r.add x h)))
      (RingJet2.add r (polynomialJet r p x)
        ⟨r.zero, (r.mul (r.mul h h) (r.add D (r.mul (r.mul h h) (r.mul g (r.sub (V h)
            (V (r.neg h))))))),
          (r.mul (r.mul h h) (r.mul h (r.mul g (r.add (V h) (V (r.neg h))))))⟩) :=
  let R := r.toCommSemiringOps
  let lawR : R.Laws := law.toCommSemiringLaws
  let three := Nat.one.succ.succ
  let D := fun k => CoeffList.eval R (CoeffList.hasse R k p) x
  let V := CoeffList.taylorQuotient R (fun a => a) three.succ p x
  let W := CoeffList.taylorQuotient R (fun a => a) three p x
  let L := CoeffList.eval R p (r.sub x h)
  let N := CoeffList.eval R p (r.add x h)
  let C := CoeffList.eval R p x
  let D₁ := D Nat.one
  let D₂ := D Nat.one.succ
  let D₃ := D three
  have l := RingJet2.ringLaws law
  have id := R.isHom_id lawR
  have double (c : A) : r.eqv (r.mul c (r.mul (r.add h h) g)) (r.mul c r.one) := law.mul_congr
      (law.refl c) unit
  have scale (c : A) {s t : A} (e : r.eqv s t) : r.eqv (r.mul c s) (r.mul c t) :=
    law.mul_congr (law.refl c) e
  have value (t : A) : r.eqv (CoeffList.eval R p (r.add x t))
      (r.add (r.add (r.add C (r.mul D₁ t)) (r.mul D₂ (r.mul t t))) (r.mul (r.mul t (r.mul t t))
          (W t))) :=
    CoeffList.aeval_add_eq_jet_add lawR lawR id p x t
  have next (t : A) : r.eqv (W t) (r.add D₃ (r.mul t (V t))) :=
    CoeffList.taylorQuotient_eq_add lawR lawR id three p x t
  have full (t : A) : r.eqv (CoeffList.eval R p (r.add x t))
      (r.add (r.add (r.add C (r.mul D₁ t)) (r.mul D₂ (r.mul t t))) (r.mul (r.mul t (r.mul t t))
          (r.add D₃ (r.mul t (V t))))) :=
    law.trans (value t) (law.add_congr (law.refl _) (law.mul_congr (law.refl _) (next t)))
  have shape := polynomialJet_eq law p x
  l.trans (b := RingJet2.add r ⟨C, D₁, D₂⟩
      ⟨r.zero, (r.mul (r.mul h h) (r.add D₃ (r.mul (r.mul h h) (r.mul g (r.sub (V h)
          (V (r.neg h))))))),
        (r.mul (r.mul h h) (r.mul h (r.mul g (r.add (V h) (V (r.neg h))))))⟩)
    (And.intro (prove r law (.cons C (Variables.nil r)) e0 (.add e0 .zero) rfl) (And.intro
      (eqv_of_sum law (law.add_congr (scale g (full h)) (law.add_congr (law.symm (scale g
          (full (r.neg h)))) (double (r.add D₁ (r.mul (r.mul h h) D₃))))) (prove r law (.cons N
          (.cons L (.cons g (.cons C (.cons D₁ (.cons h (.cons D₂ (.cons D₃ (.cons (V h) (.cons
          (V (r.neg h)) (Variables.nil r))))))))))) (.add (.mul (.sub e0 e1) e2) (.add (.mul e2
          (.add (.add (.add e3 (.mul e4 e5)) (.mul e6 (.mul e5 e5))) (.mul (.mul e5 (.mul e5 e5))
          (.add e7 (.mul e5 (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero)))))))))))))) (.add (.mul e2 e1) (.mul (.add e4 (.mul (.mul e5 e5) e7)) .one))))
          (.add (.add e4 (.mul (.mul e5 e5) (.add e7 (.mul (.mul e5 e5) (.mul e2
          (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
          (.add (.mul e2 e0) (.add (.mul e2 (.add (.add (.add e3 (.mul e4 (.neg e5))) (.mul e6
          (.mul (.neg e5) (.neg e5)))) (.mul (.mul (.neg e5) (.mul (.neg e5) (.neg e5))) (.add e7
          (.mul (.neg e5) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))) (.mul (.add e4 (.mul (.mul e5 e5) e7)) (.mul (.add e5 e5) e2)))))
          rfl))
      (eqv_of_sum law (law.add_congr (scale (r.add (r.mul g g) (r.mul g g)) (full h)) (law.add_congr
          (scale (r.add (r.mul g g) (r.mul g g)) (full (r.neg h))) (law.add_congr (double (r.add
          (r.mul D₂ (r.mul (r.add h h) g)) (r.mul (r.mul h h) (r.mul h (r.mul g (r.add (V h)
          (V (r.neg h)))))))) (double D₂)))) (prove r law (.cons N (.cons C (.cons L (.cons g (.cons
          D₁ (.cons h (.cons D₂ (.cons D₃ (.cons (V h) (.cons (V (r.neg h)) (Variables.nil
          r))))))))))) (.add (.mul (.add (.sub e0 e1) (.sub e2 e1)) (.add (.mul e3 e3) (.mul e3
          e3))) (.add (.mul (.add (.mul e3 e3) (.mul e3 e3)) (.add (.add (.add e1 (.mul e4 e5))
          (.mul e6 (.mul e5 e5))) (.mul (.mul e5 (.mul e5 e5)) (.add e7 (.mul e5
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))
          (.add (.mul (.add (.mul e3 e3) (.mul e3 e3)) (.add (.add (.add e1 (.mul e4 (.neg e5)))
          (.mul e6 (.mul (.neg e5) (.neg e5)))) (.mul (.mul (.neg e5) (.mul (.neg e5) (.neg e5)))
          (.add e7 (.mul (.neg e5) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          (.succ .zero))))))))))))))) (.add (.mul (.add (.mul e6 (.mul (.add e5 e5) e3))
          (.mul (.mul e5 e5) (.mul e5 (.mul e3
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          .one) (.mul e6 .one))))) (.add (.add e6 (.mul (.mul e5 e5) (.mul e5 (.mul e3
          (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
          (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))))
          (.add (.mul (.add (.mul e3 e3) (.mul e3 e3)) e0) (.add (.mul (.add (.mul e3 e3) (.mul e3
          e3)) e2) (.add (.mul (.add (.mul e6 (.mul (.add e5 e5) e3)) (.mul (.mul e5 e5) (.mul e5
          (.mul e3 (.add (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
          .zero))))))))))))))) (.mul (.add e5 e5) e3)) (.mul e6 (.mul (.add e5 e5) e3)))))) rfl))))
    (l.add_congr (l.symm shape) (l.refl _))

/-- **Polynomials of degree at most two are reproduced.** Let `g` be the inverse of `2 h`, and let
the coefficients of `p` vanish from degree three on. The jet of the values of `p` at `x - h`, `x`,
`x + h` is `p(x + η)`. -/
theorem threeJet_quadratic {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (p : List A)
    (degree : ∀ k : Nat, r.eqv (CoeffList.coeff r.toCommSemiringOps p k.succ.succ.succ) r.zero)
    (x : A) :
    let R := r.toCommSemiringOps
    RingJet2.Equivalent r
      (threeJet r g (CoeffList.eval R p (r.sub x h)) (CoeffList.eval R p x)
        (CoeffList.eval R p (r.add x h))) (polynomialJet r p x) :=
  let R := r.toCommSemiringOps
  let lawR : R.Laws := law.toCommSemiringLaws
  let three := Nat.one.succ.succ
  let D := CoeffList.eval R (CoeffList.hasse R three p) x
  let V := CoeffList.taylorQuotient R (fun a => a) three.succ p x
  have l := RingJet2.ringLaws law
  have id := R.isHom_id lawR
  have hV (t : A) : r.eqv (V t) r.zero :=
    CoeffList.taylorQuotient_eq_sum lawR lawR id three.succ p x t Nat.zero (fun k _ => degree
        k.succ)
  have hD : r.eqv D r.zero :=
    law.trans (law.symm (CoeffList.taylorQuotient_of_zero lawR lawR id three p x (law.refl r.zero)))
      (CoeffList.taylorQuotient_eq_sum lawR lawR id three p x r.zero Nat.zero (fun k _ => degree k))
  let q := polynomialJet r p x
  have scale (c : A) {s t : A} (e : r.eqv s t) : r.eqv (r.mul c s) (r.mul c t) :=
    law.mul_congr (law.refl c) e
  l.trans (threeJet_polynomial law unit p x) (And.intro (prove r law (.cons q.j0 (Variables.nil r))
      (.add e0 .zero) e0 rfl) (And.intro
    (eqv_of_sum law (law.add_congr (scale (r.mul h h) hD) (law.add_congr (scale (r.mul (r.mul h h)
        (r.mul (r.mul h h) g)) (hV h)) (law.symm (scale (r.mul (r.mul h h) (r.mul (r.mul h h) g))
        (hV (r.neg h)))))) (prove r law (.cons q.j1 (.cons h (.cons D (.cons g (.cons (V h) (.cons
        (V (r.neg h)) (Variables.nil r))))))) (.add (.add e0 (.mul (.mul e1 e1) (.add e2
        (.mul (.mul e1 e1) (.mul e3 (.sub e4 e5)))))) (.add (.mul (.mul e1 e1) .zero)
        (.add (.mul (.mul (.mul e1 e1) (.mul (.mul e1 e1) e3)) .zero) (.mul (.mul (.mul e1 e1)
        (.mul (.mul e1 e1) e3)) e5)))) (.add e0 (.add (.mul (.mul e1 e1) e2)
        (.add (.mul (.mul (.mul e1 e1) (.mul (.mul e1 e1) e3)) e4) (.mul (.mul (.mul e1 e1)
        (.mul (.mul e1 e1) e3)) .zero)))) rfl))
    (eqv_of_sum law (law.add_congr (scale (r.mul (r.mul h h) (r.mul h g)) (hV h)) (scale (r.mul
        (r.mul h h) (r.mul h g)) (hV (r.neg h)))) (prove r law (.cons q.j2 (.cons h (.cons g (.cons
        (V h) (.cons (V (r.neg h)) (Variables.nil r)))))) (.add (.add e0 (.mul (.mul e1 e1) (.mul e1
        (.mul e2 (.add e3 e4))))) (.add (.mul (.mul (.mul e1 e1) (.mul e1 e2)) .zero)
        (.mul (.mul (.mul e1 e1) (.mul e1 e2)) .zero))) (.add e0 (.add (.mul (.mul (.mul e1 e1)
        (.mul e1 e2)) e3) (.mul (.mul (.mul e1 e1) (.mul e1 e2)) e4))) rfl))))

/-- **The jet of three samples of the cube.** The cubes of `x - h`, `x`, `x + h` give the first
coefficient `3 x² + h²`, while `(x + η)³` has `3 x²`. The two differ by `h²`. -/
theorem threeJet_cube {h g : A} (unit : r.eqv (r.mul (r.add h h) g) r.one) (x : A) :
    RingJet2.Equivalent r
      (threeJet r g (r.mul (r.sub x h) (r.mul (r.sub x h) (r.sub x h))) (r.mul x (r.mul x x))
        (r.mul (r.add x h) (r.mul (r.add x h) (r.add x h))))
      ⟨(r.mul x (r.mul x x)), (r.add (r.mul (r.add (r.add r.one r.one) r.one) (r.mul x x)) (r.mul h
          h)), (r.mul (r.add (r.add r.one r.one) r.one) x)⟩ :=
  (RingJet2.ringLaws law).symm ((hasValues_iff law unit _ _ _ _).mp (And.intro
    (prove r law (.cons x (.cons h (Variables.nil r))) (.add (.add (.mul e0 (.mul e0 e0))
        (.mul (.add (.mul (.add (.add .one .one) .one) (.mul e0 e0)) (.mul e1 e1)) (.neg e1)))
        (.mul (.mul (.add (.add .one .one) .one) e0) (.mul (.neg e1) (.neg e1)))) (.mul (.sub e0 e1)
        (.mul (.sub e0 e1) (.sub e0 e1))) rfl)
    (And.intro
      (prove r law (.cons x (.cons h (Variables.nil r))) (.add (.add (.mul e0 (.mul e0 e0))
          (.mul (.add (.mul (.add (.add .one .one) .one) (.mul e0 e0)) (.mul e1 e1)) .zero))
          (.mul (.mul (.add (.add .one .one) .one) e0) (.mul .zero .zero))) (.mul e0 (.mul e0 e0))
          rfl)
      (prove r law (.cons x (.cons h (Variables.nil r))) (.add (.add (.mul e0 (.mul e0 e0))
          (.mul (.add (.mul (.add (.add .one .one) .one) (.mul e0 e0)) (.mul e1 e1)) e1))
          (.mul (.mul (.add (.add .one .one) .one) e0) (.mul e1 e1))) (.mul (.add e0 e1)
          (.mul (.add e0 e1) (.add e0 e1))) rfl))))

end Ring

end Omega.GridScheme
