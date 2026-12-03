/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Data.Int.Lemmas
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIdentifications

/-!
Omega original.

Injectivity of the existing natural-indexed rational Cayley nodes.
The two actual reciprocal witnesses clear the denominators, and the public
inverse of the complex constant two cancels that constant. The linear integer
coordinates then recover the natural indices. No new node, carrier, field
instance, no-zero-divisor premise, or distinctness hypothesis is introduced.
-/

noncomputable section
@[expose] public section

namespace Omega.LagrangeSchur.RationalCayleyNodeInjective

open Polynomial
open Omega.RationalAffineReciprocalSpecialization
open RationalCayleyHighestMoment RationalCayleyIdentifications

/-- The actual reciprocal witness gives u_j*node_j=v_j. -/
theorem u_mul_node (j : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (u j) (node j)) (v j) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  let vars := Variables.cons (u j) (.cons (v j) (.cons (q j) (Variables.nil gr)))
  gl.trans
    (prove gr gl vars (.mul e0 (.mul e1 e2)) (.mul (.mul e0 e2) e1) rfl)
    (gl.trans (gl.mul_congr (hq j) (gl.refl (v j))) (gl.one_mul (v j)))

/-- Exact cleared difference for the original nodes, at every pair of indices. -/
theorem cleared_node_difference (i j : Nat) :
    QuadPoly.Equivalent rationalRing
      (QuadPoly.mul rationalRing (QuadPoly.mul rationalRing (u i) (u j))
        (QuadPoly.sub rationalRing (node i) (node j)))
      (QuadPoly.mul rationalRing two (QuadPoly.sub rationalRing (u j) (u i))) :=
  let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
    QuadPoly.ring rationalRing
  let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
  have first :
      gr.eqv (gr.mul (gr.mul (u i) (u j)) (gr.sub (node i) (node j)))
        (gr.sub (gr.mul (u j) (gr.mul (u i) (node i)))
          (gr.mul (u i) (gr.mul (u j) (node j)))) :=
    let vars := Variables.cons (u i) (.cons (u j) (.cons (node i) (.cons (node j) (Variables.nil gr))))
    prove gr gl vars (.mul (.mul e0 e1) (.sub e2 e3))
      (.sub (.mul e1 (.mul e0 e2)) (.mul e0 (.mul e1 e3))) rfl
  have last :
      gr.eqv (gr.sub (gr.mul (u j) (gr.sub two (u i)))
          (gr.mul (u i) (gr.sub two (u j))))
        (gr.mul two (gr.sub (u j) (u i))) :=
    let vars := Variables.cons (u i) (.cons (u j) (.cons two (Variables.nil gr)))
    prove gr gl vars (.sub (.mul e1 (.sub e2 e0)) (.mul e0 (.sub e2 e1)))
      (.mul e2 (.sub e1 e0)) rfl
  gl.trans first
    (gl.trans
      (gl.sub_congr
        (gl.mul_congr (gl.refl (u j)) (u_mul_node i))
        (gl.mul_congr (gl.refl (u i)) (u_mul_node j)))
      (gl.trans
        (gl.sub_congr
          (gl.mul_congr (gl.refl (u j)) (conjugate_eq_complement i))
          (gl.mul_congr (gl.refl (u i)) (conjugate_eq_complement j)))
        last))

private theorem ofInt_equivalent_injective {a b : Int}
    (h : (FiniteRatio.ofInt a).Equivalent (FiniteRatio.ofInt b)) : Eq a b :=
  Eq.trans (Eq.symm (Int.mul_one a)) (Eq.trans h (Int.mul_one b))

/-- Equivalence of the actual rational Cayley nodes holds exactly at equal indices. -/
theorem node_equivalent_iff (i j : Nat) :
    Iff (QuadPoly.Equivalent rationalRing (node i) (node j)) (Eq i j) :=
  Iff.intro
    (fun h =>
      let gr : CommRingOps (RatQuadPoly Int.zero Int.one.neg) (QuadPoly.Equivalent rationalRing) :=
        QuadPoly.ring rationalRing
      let gl : gr.Laws := QuadPoly.ringLaws rationalRingLaws
      let difference := gr.sub (u j) (u i)
      have nodeDifferenceZero : gr.eqv (gr.sub (node i) (node j)) gr.zero :=
        gl.trans (gl.sub_congr h (gl.refl (node j))) (gl.add_neg (node j))
      have twiceDifferenceZero : gr.eqv (gr.mul two difference) gr.zero :=
        gl.trans (gl.symm (cleared_node_difference i j))
          (gl.trans
            (gl.mul_congr (gl.refl (gr.mul (u i) (u j))) nodeDifferenceZero)
            (gl.mul_zero (gr.mul (u i) (u j))))
      have halfTwo : gr.eqv (gr.mul half two) gr.one :=
        gl.trans (gl.mul_comm half two) two_mul_half
      have differenceZero : gr.eqv difference gr.zero :=
        gl.trans (gl.symm (gl.one_mul difference))
          (gl.trans
            (gl.mul_congr (gl.symm halfTwo) (gl.refl difference))
            (gl.trans (gl.mul_assoc half two difference)
              (gl.trans (gl.mul_congr (gl.refl half) twiceDifferenceZero)
                (gl.mul_zero half))))
      have equalU : gr.eqv (u j) (u i) :=
        let vars := Variables.cons (u j) (.cons (u i) (Variables.nil gr))
        gl.trans (prove gr gl vars e0 (.add (.sub e0 e1) e1) rfl)
          (gl.trans (gl.add_congr differenceZero (gl.refl (u i))) (gl.zero_add (u i)))
      have equalPair : QuadPoly.Equivalent rationalRing (u i) (u j) :=
        gl.symm equalU
      have negativeCast : Eq (Int.ofNat i).neg (Int.ofNat j).neg :=
        ofInt_equivalent_injective equalPair.right
      have integerCast : Eq (Int.ofNat i) (Int.ofNat j) :=
        Eq.trans (Eq.symm (Int.neg_neg (Int.ofNat i)))
          (Eq.trans (congrArg Int.neg negativeCast) (Int.neg_neg (Int.ofNat j)))
      Int.ofNat_inj.mp integerCast)
    (fun h => Eq.subst (motive := fun k =>
      QuadPoly.Equivalent rationalRing (node i) (node k)) h
        (QuadPoly.refl rationalRingLaws (node i)))

/-- Structural injectivity follows from the stronger equivalence-class statement. -/
theorem node_injective {i j : Nat} (h : Eq (node i) (node j)) : Eq i j :=
  (node_equivalent_iff i j).mp
    (Eq.subst (motive := fun a => QuadPoly.Equivalent rationalRing (node i) a) h
      (QuadPoly.refl rationalRingLaws (node i)))

/-- Different natural indices give non-equivalent actual nodes. -/
theorem node_not_equivalent_of_ne (i j : Nat) (hne : Not (Eq i j)) :
    Not (QuadPoly.Equivalent rationalRing (node i) (node j)) :=
  fun h => hne ((node_equivalent_iff i j).mp h)

end Omega.LagrangeSchur.RationalCayleyNodeInjective
