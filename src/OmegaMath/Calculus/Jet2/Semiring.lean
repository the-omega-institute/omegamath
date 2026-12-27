/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Semiring.Jet2
public import OmegaMath.Calculus.Jet2.Ring

/-!
Omega original.

The rational second-order chain rule is the order two case of jet substitution over any
commutative semiring, read in the ring of finite ratios.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace RingJet2

/-- Reading jets in the extended ratios preserves composition. -/
theorem toJet2_compose (g f : RingJet2 FiniteRatio) :
    Eq (compose rationalRing g f).toJet2 (g.toJet2.compose f.toJet2) := rfl

open Polynomial in
/-- The first and second chain rules for jets over the finite ratios, from the order two case of
jet substitution over commutative semirings. -/
theorem toJet2_chain_rule (g : RingJet2 FiniteRatio) {f : RingJet2 FiniteRatio}
    (hf : FiniteRatio.Equivalent f.j0 FiniteRatio.zero) :
    let G := g.toJet2
    let F := f.toJet2
    And (IntRatio.Equivalent (G.compose F).first (G.first.mul F.first))
      (IntRatio.Equivalent (G.compose F).second
        ((G.second.mul (F.first.mul F.first)).add (G.first.mul F.second))) :=
  let two : FiniteRatio := ⟨Int.two, Nat.zero⟩
  have general := compose_zero_shift rationalRingLaws g hf
  have linear := general.right.left
  have quadratic := general.right.right
  let vars := Variables.cons two (Variables.cons g.j1 (Variables.cons g.j2
    (Variables.cons f.j1 (Variables.cons f.j2 (Variables.nil rationalRing)))))
  have expand : FiniteRatio.Equivalent
      (two.mul ((g.j1.mul f.j2).add (g.j2.mul (f.j1.mul f.j1))))
      (((two.mul g.j2).mul (f.j1.mul f.j1)).add (g.j1.mul (two.mul f.j2))) :=
    prove rationalRing rationalRingLaws vars
      (e0.mul ((e1.mul e4).add (e2.mul (e3.mul e3))))
      (((e0.mul e2).mul (e3.mul e3)).add (e1.mul (e0.mul e4))) rfl
  And.intro linear
    (rationalRingLaws.trans
      (rationalRingLaws.mul_congr (rationalRingLaws.refl two) quadratic) expand)

end RingJet2

end Omega
