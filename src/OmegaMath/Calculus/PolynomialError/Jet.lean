/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Jet2
public import OmegaMath.Calculus.PolynomialError.Enclosure

/-!
Omega original.

Evaluating a polynomial at the second-order jet `x + η` yields its value and its first two
divided-power derivatives at `x`, over every commutative ring. Over the exact finite ratios this
jet then predicts `p(x + h)` with an error in an explicit rational interval.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace RingJet2

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The value of the polynomial `p` at a second-order jet, its coefficients read as constants. -/
def aeval (p : List A) (j : RingJet2 A) : RingJet2 A :=
  CoeffList.aeval (ring r).toCommSemiringOps (const r) p j

variable {r} (law : r.Laws)
include law

/-- Evaluating a polynomial at a jet of order two and truncating is evaluating it at the
truncated jet. -/
theorem truncate_aeval (p : List A) (d : Nat → A) :
    let R := r.toCommSemiringOps
    Equivalent r
      (SemiringJet.truncate (CoeffList.aeval (SemiringJet.jets R Nat.zero.succ.succ)
        (SemiringJet.const R) p d))
      (aeval r p (SemiringJet.truncate d)) :=
  let R := r.toCommSemiringOps
  let l := ringLaws law
  List.rec (motive := fun p => Equivalent r
      (SemiringJet.truncate (CoeffList.aeval (SemiringJet.jets R Nat.zero.succ.succ)
        (SemiringJet.const R) p d))
      (aeval r p (SemiringJet.truncate d)))
    (l.refl (const r r.zero))
    (fun a _ ih => l.add_congr (l.refl (const r a))
      (l.trans (SemiringJet.truncate_mul law d _)
        (l.mul_congr (l.refl (SemiringJet.truncate d)) ih))) p

/-- Over a commutative ring, evaluating a polynomial at the second-order jet `x + η` gives its
value and its first and second divided-power derivatives at `x`. -/
theorem aeval_const_add_eta (p : List A) (x : A) :
    let R := r.toCommSemiringOps
    Equivalent r (aeval r p (add r (const r x) (eta r)))
      ⟨CoeffList.eval R p x, CoeffList.eval R (CoeffList.hasse R Nat.zero.succ p) x,
        CoeffList.eval R (CoeffList.hasse R Nat.zero.succ.succ p) x⟩ :=
  let R := r.toCommSemiringOps
  let l := ringLaws law
  let lawR : R.Laws := law.toCommSemiringLaws
  let two := Nat.zero.succ.succ
  have read := (SemiringJet.truncate_equivalent_iff r _ _).mp
    (SemiringJet.aeval_add_increment lawR two p x)
  l.trans (l.symm (truncate_aeval law p
      (SemiringJet.add R (SemiringJet.const R x) (SemiringJet.eta R))))
    (l.trans read (And.intro
      (CoeffList.aeval_congr lawR lawR (R.isHom_id lawR) (CoeffList.hasse_zero lawR p)
        (law.refl x))
      (And.intro (law.refl _) (law.refl _))))

end RingJet2

namespace RatioPolynomial

open FiniteRatio (Equivalent equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem point)

/-- The second-order jet of `p` at `x`: the value of `p` at `x + η`. -/
def jet (p : List FiniteRatio) (x : FiniteRatio) : RingJet2 FiniteRatio :=
  RingJet2.aeval rationalRing p
    (RingJet2.add rationalRing (RingJet2.const rationalRing x) (RingJet2.eta rationalRing))

/-- The prediction `j₀ + j₁ h + j₂ h²` of a second-order jet at the step `h`. -/
def predict (j : RingJet2 FiniteRatio) (h : FiniteRatio) : FiniteRatio :=
  (j.j0.add (j.j1.mul h)).add (j.j2.mul (h.mul h))

/-- The coordinates of the jet of `p` at `x` are the value and the first and second divided-power
derivatives of `p` at `x`. -/
theorem jet_equivalent (p : List FiniteRatio) (x : FiniteRatio) :
    RingJet2.Equivalent rationalRing (jet p x)
      ⟨value p x, derivativeAt Nat.zero.succ p x, derivativeAt Nat.zero.succ.succ p x⟩ :=
  RingJet2.aeval_const_add_eta rationalRingLaws p x

private theorem predict_congr {a b : RingJet2 FiniteRatio}
    (e : RingJet2.Equivalent rationalRing a b) (h : FiniteRatio) :
    Equivalent (predict a h) (predict b h) :=
  FiniteRatio.add_congr
    (FiniteRatio.add_congr e.left (FiniteRatio.mul_congr e.right.left (equivalent_refl h)))
    (FiniteRatio.mul_congr e.right.right (equivalent_refl _))

/-- The exact error of the prediction of the jet is `h³` times the Taylor quotient of order
three. -/
theorem value_sub_predict_jet (p : List FiniteRatio) (x h : FiniteRatio) :
    Equivalent ((value p (x.add h)).sub (predict (jet p x) h))
      ((h.mul (h.mul h)).mul (quotient Nat.zero.succ.succ.succ p x h)) :=
  equivalent_trans
    (FiniteRatio.add_congr (value_add_eq_jet_add p x h)
      (FiniteRatio.neg_congr (predict_congr (jet_equivalent p x) h)))
    (FiniteRatio.add_sub_cancel_left _ _)

/-- If the third divided-power derivative lies in `J` at every rational point between `x` and
`x + h`, then `p(x + h)` differs from the prediction of the jet of `p` at `x` by an element of
`h³ J`. -/
theorem value_sub_predict_jet_mem (p : List FiniteRatio) {x h : FiniteRatio}
    {J : RatioInterval}
    (g : ∀ y, Mem y ⟨x, x.add h⟩ → Mem (derivativeAt Nat.zero.succ.succ.succ p y) J) :
    Mem ((value p (x.add h)).sub (predict (jet p x) h))
      ((point (h.mul (h.mul h))).mul J) :=
  RatioInterval.mem_congr (equivalent_symm (value_sub_predict_jet p x h))
    (RatioInterval.mem_mul (RatioInterval.mem_point _) (quotient_mem _ p g))

/-- For `x` and `x + h` in `I`, the value `p(x + h)` differs from the prediction of the jet of `p`
at `x` by an element of `h³` times Horner's interval value of the third divided-power derivative
at `I`. -/
theorem value_sub_predict_jet_mem_horner (p : List FiniteRatio) {x h : FiniteRatio}
    {I : RatioInterval} (hx : Mem x I) (hh : Mem (x.add h) I) :
    Mem ((value p (x.add h)).sub (predict (jet p x) h))
      ((point (h.mul (h.mul h))).mul
        (horner (CoeffList.hasse ratios Nat.zero.succ.succ.succ p) I)) :=
  value_sub_predict_jet_mem p (fun _ hy => value_mem_horner _
    (RatioInterval.mem_of_between hx hh hy))

end RatioPolynomial

end Omega
