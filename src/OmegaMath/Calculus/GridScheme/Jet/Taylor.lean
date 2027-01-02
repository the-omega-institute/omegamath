/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.GridScheme.TaylorBound
public import OmegaMath.Calculus.GridScheme.Jet.Scheme

/-!
Omega original.

The jet of three values with Taylor bounds. If two neighbouring values agree with a cubic up to
`Q h⁴`, the coefficients of the jet of the three values are those of the cubic up to multiples of
`h²`. This is the bound used for the residual of every jet scheme.
-/

noncomputable section

@[expose] public section

namespace Omega.GridScheme

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans add_congr mul_congr)
open FiniteRatio (le_trans le_of_equivalent mul_nonneg)

variable {h Q : FiniteRatio}

/-- **The grid jet of samples with Taylor bounds.** Let the two neighbouring values be given by the
coefficients `c₀`, `c₁`, `c₂`, `c₃` up to `Q h⁴`. Then the jet of the three values has the first
coefficient `c₁` up to `|c₃| h² + Q h³` and the second coefficient `c₂` up to `Q h²`. -/
theorem TaylorPair.threeJet_near {c₀ c₁ c₂ c₃ y z : FiniteRatio} (hh : Lt zero h)
    (t : TaylorPair h (Q.mul (((h.mul h).mul h).mul h)) c₀ c₁ c₂ c₃ y z) :
    let a := threeJet rationalRing (halfInv h) z c₀ y
    And (Le (a.j1.sub c₁).abs ((c₃.abs.mul (h.mul h)).add (Q.mul ((h.mul h).mul h))))
      (Le (a.j2.sub c₂).abs (Q.mul (h.mul h))) :=
  let g := halfInv h
  let ρ := (y.sub (((c₀.add (c₁.mul h)).add (c₂.mul (h.mul h))).add (c₃.mul ((h.mul h).mul h))))
  let σ := (z.sub (((c₀.add (c₁.mul h.neg)).add (c₂.mul (h.neg.mul h.neg))).add (c₃.mul
      ((h.neg.mul h.neg).mul h.neg))))
  have unit : Equivalent ((h.add h).mul g) one := halfInv_unit hh
  have hg : Le zero g := mul_nonneg (FiniteRatio.inv_nonneg hh.left) oneHalf_pos.left
  have u₁ (c : FiniteRatio) : Equivalent (c.mul ((h.add h).mul g)) (c.mul one) :=
    mul_congr (equivalent_refl c) unit
  have square : Equivalent (c₃.mul (h.mul h)).abs (c₃.abs.mul (h.mul h)) :=
    equivalent_trans (FiniteRatio.abs_mul c₃ _)
      (mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg (square_nonneg h)))
  And.intro
    (abs_le_congr (eqv_of_certificate (add_congr (equivalent_symm (u₁ (c₁.add (c₃.mul (h.mul h)))))
        (equivalent_refl (g.mul (ρ.sub σ)))) (prove rationalRing rationalRingLaws (.cons c₃ (.cons h
        (.cons g (.cons ρ (.cons σ (.cons c₁ (.cons y (.cons c₀ (.cons c₂ (.cons z (Variables.nil
        rationalRing))))))))))) (.add (.add (.mul e0 (.mul e1 e1)) (.mul e2 (.sub e3 e4)))
        (.add (.mul (.add e5 (.mul e0 (.mul e1 e1))) (.mul (.add e1 e1) e2)) (.mul e2 (.sub (.sub e6
        (.add (.add (.add e7 (.mul e5 e1))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.mul e1
        e1))) (.mul e0 (.mul (.mul e1 e1) e1))))
        (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        (.add (.add (.add e7 (.mul e5 (.neg e1)))
        (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))
        (.mul (.neg e1) (.neg e1)))) (.mul e0 (.mul (.mul (.neg e1) (.neg e1)) (.neg e1)))))))))
        (.add (.sub (.mul (.sub e6
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))) e2)
        e5) (.add (.mul (.add e5 (.mul e0 (.mul e1 e1))) .one) (.mul e2 (.sub e3 e4)))) rfl))
      (le_trans (abs_add_le (le_of_equivalent square) (abs_mul_le hg (abs_sub_le t.left t.right)))
        (le_of_equivalent (eqv_of_certificate (u₁ (Q.mul ((h.mul h).mul h))) (prove rationalRing
            rationalRingLaws (.cons c₃.abs (.cons h (.cons g (.cons Q (Variables.nil
            rationalRing))))) (.add (.add (.mul e0 (.mul e1 e1)) (.mul e2 (.add (.mul e3
            (.mul (.mul (.mul e1 e1) e1) e1)) (.mul e3 (.mul (.mul (.mul e1 e1) e1) e1)))))
            (.mul (.mul e3 (.mul (.mul e1 e1) e1)) .one)) (.add (.add (.mul e0 (.mul e1 e1))
            (.mul e3 (.mul (.mul e1 e1) e1))) (.mul (.mul e3 (.mul (.mul e1 e1) e1)) (.mul (.add e1
            e1) e2))) rfl)))))
    (abs_le_congr (eqv_of_certificate (add_congr (equivalent_symm (u₁ (c₂.mul ((h.add h).mul g))))
        (add_congr (equivalent_symm (u₁ c₂)) (equivalent_refl (((g.mul g).add (g.mul g)).mul (ρ.add
        σ))))) (prove rationalRing rationalRingLaws (.cons g (.cons ρ (.cons σ (.cons c₂ (.cons h
        (.cons y (.cons c₀ (.cons c₁ (.cons c₃ (.cons z (Variables.nil rationalRing)))))))))))
        (.add (.mul (.add (.mul e0 e0) (.mul e0 e0)) (.add e1 e2)) (.add (.mul (.mul e3
        (.mul (.add e4 e4) e0)) (.mul (.add e4 e4) e0)) (.add (.mul e3 (.mul (.add e4 e4) e0))
        (.mul (.add (.mul e0 e0) (.mul e0 e0)) (.add (.sub e5 (.add (.add (.add e6 (.mul e7 e4))
        (.mul e3 (.mul e4 e4))) (.mul
        (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.mul (.mul e4
        e4) e4)))) (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero)))))))))) (.add (.add (.add e6 (.mul e7 (.neg e4))) (.mul e3 (.mul (.neg e4)
        (.neg e4)))) (.mul (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ
        .zero))))))))) (.mul (.mul (.neg e4) (.neg e4)) (.neg e4))))))))))
        (.add (.sub (.mul (.add (.sub e5 e6)
        (.sub (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))
        e6)) (.add (.mul e0 e0) (.mul e0 e0))) e3) (.add (.mul (.mul e3 (.mul (.add e4 e4) e0))
        .one) (.add (.mul e3 .one) (.mul (.add (.mul e0 e0) (.mul e0 e0)) (.add e1 e2))))) rfl))
      (le_trans (abs_mul_le (add_nonneg (square_nonneg g) (square_nonneg g))
          (abs_add_le t.left t.right))
        (le_of_equivalent (eqv_of_certificate (add_congr (u₁ ((Q.mul (h.mul h)).mul ((h.add h).mul
            g))) (u₁ (Q.mul (h.mul h)))) (prove rationalRing rationalRingLaws (.cons g (.cons Q
            (.cons h (Variables.nil rationalRing)))) (.add (.mul (.add (.mul e0 e0) (.mul e0 e0))
            (.add (.mul e1 (.mul (.mul (.mul e2 e2) e2) e2)) (.mul e1 (.mul (.mul (.mul e2 e2) e2)
            e2)))) (.add (.mul (.mul (.mul e1 (.mul e2 e2)) (.mul (.add e2 e2) e0)) .one)
            (.mul (.mul e1 (.mul e2 e2)) .one))) (.add (.mul e1 (.mul e2 e2))
            (.add (.mul (.mul (.mul e1 (.mul e2 e2)) (.mul (.add e2 e2) e0)) (.mul (.add e2 e2) e0))
            (.mul (.mul e1 (.mul e2 e2)) (.mul (.add e2 e2) e0)))) rfl)))))

end Omega.GridScheme
