/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Calculus.Functions.Elementary.Composition
public import OmegaMath.Computability.EffectiveFunction.Basic

/-!
Omega original.

Operations on effective functions: negatives, sums, differences, products, rational multiples,
constants given by computable interval sequences, the identity, reflections, restrictions and
compositions of effective stream extensions are effective. Each statement holds for families, so
that one program serves all parameters, and for every class of functions closed under recursion.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Computability
open Coding (nat ratio interval)
open FiniteRatio (zero one Le)
open RatioInterval (Inside Ordered point)

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

/-! ### Parts of intervals on codes -/

/-- The nearest point of a computable interval to a computable ratio is computable. -/
theorem computable_clamp {I : X → RatioInterval} {x : X → FiniteRatio}
    (hI : Computable C c interval I) (hx : Computable C c ratio x) :
    Computable C c ratio (fun z => clamp (I z) (x z)) :=
  h.ratioMax (h.lower hI) (h.ratioMin hx (h.upper hI))

/-- The part of a computable interval inside another one is computable. -/
theorem computable_confineInterval {E J : X → RatioInterval} (hE : Computable C c interval E)
    (hJ : Computable C c interval J) :
    Computable C c interval (fun z => confineInterval (E z) (J z)) :=
  h.intervalMk (computable_clamp h hE (h.lower hJ)) (computable_clamp h hE (h.upper hJ))

/-- The error `ε / (M + 1)` is computable from `ε` and `M`. -/
theorem computable_share {M ε : X → FiniteRatio} (hM : Computable C c ratio M)
    (hε : Computable C c ratio ε) :
    Computable C c ratio (fun z => (ε z).mul ((M z).add one).inv) :=
  h.ratioMul hε (h.ratioInv (h.ratioAdd hM (h.constant c ratio one)))

namespace EffectiveFamily

/-! ### Simple functions -/

/-- **Constants.** A computable family of interval sequences at the dyadic rate gives an effective
family of constant functions on every computable family of domains. -/
theorem ofStream {D : X → RatioInterval} (hD : Computable C c interval D)
    {a : X → Nat → RatioInterval}
    (ha : Computable C (c.prod nat) interval (fun q => a q.fst q.snd))
    (r : ∀ x, RatioInterval.Sequence.IsDyadic (a x)) :
    EffectiveFamily C c (fun x => StreamExtension.ofStream (D x) (a x) (r x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  ⟨hD, h.compose ha (h.prodMk (h.fst i) (h.fst (h.snd i))), h.constant (c.prod ratio) ratio one,
    h.dyadicLevel (h.snd (h.identity (c.prod ratio)))⟩

/-- Rational constants are effective, as a function of the constant. -/
theorem constant {D : X → RatioInterval} (hD : Computable C c interval D) {a : X → FiniteRatio}
    (ha : Computable C c ratio a) :
    EffectiveFamily C c (fun x => StreamExtension.constant (D x) (a x)) :=
  ofStream h hD (a := fun x => RatioInterval.Sequence.const (a x))
    (h.point (h.compose ha (h.fst (h.identity (c.prod nat)))))
    (fun x => RatioInterval.Sequence.isDyadic_const (a x))

/-- The identity is effective on every computable family of domains. -/
theorem identity {D : X → RatioInterval} (hD : Computable C c interval D) :
    EffectiveFamily C c (fun x => StreamExtension.identity (D x)) :=
  ⟨hD, h.snd (h.snd (h.identity (c.prod (nat.prod interval)))),
    h.snd (h.identity (c.prod ratio)), h.constant (c.prod ratio) nat Nat.zero⟩

/-- The reflections `t ↦ a - t` are effective, as a function of `a`. -/
theorem reflection {D : X → RatioInterval} (hD : Computable C c interval D) {a : X → FiniteRatio}
    (ha : Computable C c ratio a) :
    EffectiveFamily C c (fun x => StreamExtension.reflection (a x) (D x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  ⟨hD, h.intervalAdd (h.point (h.compose ha (h.fst i))) (h.intervalNeg (h.snd (h.snd i))),
    h.snd (h.identity (c.prod ratio)), h.constant (c.prod ratio) nat Nat.zero⟩

/-! ### Operations on families -/

section

variable {D : X → RatioInterval} {F G : ∀ x, StreamExtension (D x)}
variable (hF : EffectiveFamily C c F) (hG : EffectiveFamily C c G)
include hF

/-- The bound for the absolute values of the members is computable. -/
theorem bound : Computable C c ratio (fun x => (F x).bound) :=
  h.magnitude (hF.mapAt h (h.identity c) (h.constant c nat Nat.zero) hF.domain)

/-- **Negatives** of effective functions are effective. -/
theorem neg : EffectiveFamily C c (fun x => (F x).neg) :=
  ⟨hF.domain, h.intervalNeg hF.map, hF.precision, hF.stage⟩

/-- **Rational multiples** of effective functions are effective, as a function of the factor. -/
theorem smul {a : X → FiniteRatio} (ha : Computable C c ratio a) :
    EffectiveFamily C c (fun x => (F x).smul (a x)) :=
  have i := h.identity (c.prod (nat.prod interval))
  have j := h.identity (c.prod ratio)
  have ε := computable_share h (h.ratioAbs (h.compose ha (h.fst j))) (h.snd j)
  ⟨hF.domain, h.intervalMul (h.point (h.compose ha (h.fst i))) hF.map,
    hF.precisionAt h (h.fst j) ε, hF.stageAt h (h.fst j) ε⟩

omit h in
/-- **Restrictions** of effective functions to computable domains are effective. -/
theorem restrict {E : X → RatioInterval} (hE : Computable C c interval E)
    (i : ∀ x, Inside (E x) (D x)) : EffectiveFamily C c (fun x => (F x).restrict (i x)) :=
  ⟨hE, hF.map, hF.precision, hF.stage⟩

/-- An effective function whose interval values are replaced by their parts inside a computable
interval is effective. -/
theorem confine {E : X → RatioInterval} (hE : Computable C c interval E) :
    EffectiveFamily C c (fun x => (F x).confine (E x)) :=
  ⟨hF.domain, computable_confineInterval h
      (h.compose hE (h.fst (h.identity (c.prod (nat.prod interval))))) hF.map,
    hF.precision, hF.stage⟩

include hG

/-- **Sums** of effective functions are effective. -/
theorem add : EffectiveFamily C c (fun x => (F x).add (G x)) :=
  have j := h.identity (c.prod ratio)
  have ε := h.ratioHalf (h.snd j)
  ⟨hF.domain, h.intervalAdd hF.map hG.map,
    h.ratioMin (hF.precisionAt h (h.fst j) ε) (hG.precisionAt h (h.fst j) ε),
    h.natMax (hF.stageAt h (h.fst j) ε) (hG.stageAt h (h.fst j) ε)⟩

/-- **Differences** of effective functions are effective. -/
theorem sub : EffectiveFamily C c (fun x => (F x).sub (G x)) := hF.add h (hG.neg h)

/-- **Products** of effective functions are effective. -/
theorem mul : EffectiveFamily C c (fun x => (F x).mul (G x)) :=
  have j := h.identity (c.prod ratio)
  have ε := h.ratioHalf (h.snd j)
  have first := computable_share h (h.compose (hG.bound h) (h.fst j)) ε
  have second := computable_share h (h.compose (hF.bound h) (h.fst j)) ε
  ⟨hF.domain, h.intervalMul hF.map hG.map,
    h.ratioMin (hF.precisionAt h (h.fst j) first) (hG.precisionAt h (h.fst j) second),
    h.natMax (hF.stageAt h (h.fst j) first) (hG.stageAt h (h.fst j) second)⟩

end

/-! ### Compositions -/

section

variable {D E : X → RatioInterval} {F : ∀ x, StreamExtension (D x)}
variable {G : ∀ x, StreamExtension (E x)}
variable (hG : EffectiveFamily C c G) (hF : EffectiveFamily C c F)
include hG hF

private theorem compose_rate :
    And (Computable C (c.prod ratio) ratio
        (fun q => (F q.fst).precision ((G q.fst).precision q.snd)))
      (Computable C (c.prod ratio) nat (fun q => Nat.max ((G q.fst).stage q.snd)
        ((F q.fst).stage ((G q.fst).precision q.snd)))) :=
  have j := h.fst (h.identity (c.prod ratio))
  And.intro (hF.precisionAt h j hG.precision) (h.natMax hG.stage (hF.stageAt h j hG.precision))

/-- **Compositions** of effective functions are effective, where the values of the inner function at
its domain lie in the domain of the outer one. -/
theorem comp (i : ∀ x, Inside (((F x).map Nat.zero).toFun (D x)) (E x)) :
    EffectiveFamily C c (fun x => (G x).comp (F x) (i x)) :=
  have j := h.identity (c.prod (nat.prod interval))
  have r := compose_rate h hG hF
  ⟨hF.domain, hG.mapAt h (h.fst j) (h.fst (h.snd j)) hF.map, r.left, r.right⟩

/-- **Compositions with an adjusted inner value** are effective. The values of the inner function
are first moved into the domain of the outer one, so nothing is assumed of them. -/
theorem compose (i : ∀ x, Ordered (D x) → Ordered (E x)) :
    EffectiveFamily C c (fun x => (G x).compose (F x) (i x)) :=
  have j := h.identity (c.prod (nat.prod interval))
  have r := compose_rate h hG hF
  ⟨hF.domain, hG.mapAt h (h.fst j) (h.fst (h.snd j)) (computable_confineInterval h
      (h.compose hG.domain (h.fst j)) hF.map), r.left, r.right⟩

end

end EffectiveFamily

/-! ### Single functions -/

namespace StreamExtension

open EffectiveFamily (ofStream)

variable {D E : RatioInterval}

/-- **Constants.** The constant function given by an interval sequence at the dyadic rate is
effective if the sequence is computable. -/
theorem effective_ofStream (D : RatioInterval) {a : Nat → RatioInterval}
    (ha : Computable C nat interval a) (r : RatioInterval.Sequence.IsDyadic a) :
    (StreamExtension.ofStream D a r).Effective C :=
  .of_family h (EffectiveFamily.ofStream h (h.constant nat interval D) (a := fun _ => a)
    (h.compose ha (h.snd (h.identity (nat.prod nat)))) (fun _ => r))

/-- Rational constants are effective. -/
theorem effective_constant (D : RatioInterval) (a : FiniteRatio) :
    (StreamExtension.constant D a).Effective C :=
  .of_family h (.constant h (h.constant nat interval D) (h.constant nat ratio a))

/-- The identity is effective. -/
theorem effective_identity (D : RatioInterval) : (StreamExtension.identity D).Effective C :=
  .of_family h (.identity h (h.constant nat interval D))

/-- The reflection `t ↦ a - t` is effective. -/
theorem effective_reflection (a : FiniteRatio) (D : RatioInterval) :
    (StreamExtension.reflection a D).Effective C :=
  .of_family h (.reflection h (h.constant nat interval D) (h.constant nat ratio a))

namespace Effective

variable {F G : StreamExtension D} (hF : F.Effective C) (hG : G.Effective C)
include hF

/-- **Negatives** of effective functions are effective. -/
theorem neg : F.neg.Effective C := of_family h ((hF.family h nat).neg h)

/-- **Rational multiples** of effective functions are effective. -/
theorem smul (a : FiniteRatio) : (F.smul a).Effective C :=
  of_family h ((hF.family h nat).smul h (h.constant nat ratio a))

omit h in
/-- **Restrictions** of effective functions are effective. -/
theorem restrict (i : Inside E D) : (F.restrict i).Effective C :=
  ⟨hF.map, hF.precision, hF.stage⟩

/-- An effective function whose interval values are replaced by their parts inside an interval is
effective. -/
theorem confine (E : RatioInterval) : (F.confine E).Effective C :=
  of_family h ((hF.family h nat).confine h (h.constant nat interval E))

/-- The reflected function `t ↦ F(a - t)` of an effective function is effective. -/
theorem reflect (a : FiniteRatio) (i : Inside ((point a).add E.neg) D) :
    (F.reflect a i).Effective C :=
  of_family h ((hF.family h nat).comp h ((effective_reflection h a E).family h nat) (fun _ => i))

/-- **Compositions** of effective functions are effective. -/
theorem comp {K : StreamExtension E} (hK : K.Effective C)
    (i : Inside ((F.map Nat.zero).toFun D) E) : (K.comp F i).Effective C :=
  of_family h ((hK.family h nat).comp h (hF.family h nat) (fun _ => i))

/-- **Compositions with an adjusted inner value** are effective. The values of `F` are first moved
into the domain of `K`, so nothing is assumed of them. -/
theorem compose {K : StreamExtension E} (hK : K.Effective C) (i : Ordered D → Ordered E) :
    (K.compose F i).Effective C :=
  of_family h ((hK.family h nat).compose h (hF.family h nat) (fun _ => i))

include hG

/-- **Sums** of effective functions are effective. -/
theorem add : (F.add G).Effective C := of_family h ((hF.family h nat).add h (hG.family h nat))

/-- **Differences** of effective functions are effective. -/
theorem sub : (F.sub G).Effective C := of_family h ((hF.family h nat).sub h (hG.family h nat))

/-- **Products** of effective functions are effective. -/
theorem mul : (F.mul G).Effective C := of_family h ((hF.family h nat).mul h (hG.family h nat))

end Effective

end StreamExtension

end Omega.Integral
