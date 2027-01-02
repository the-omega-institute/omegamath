/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.EffectiveFunction.Polynomials

/-!
Omega original.

Division of polynomials on codes. Over a field with computable operations and a computable test for
zero, division with remainder, the extended Euclidean algorithm, the separable part, the repeated
part and the separable decomposition of a polynomial are computable, for every class of functions
closed under recursion.
-/

noncomputable section

@[expose] public section

namespace Omega

open Computability
open Computability.Coding (nat)
open CoeffList (trim size lead coeff)
open FieldPolynomial (Division ExtendedGcd)

/-- The code of a division is the code of its quotient and its remainder. -/
def Computability.Coding.division {A : Type} (a : Coding A) : Coding (Division A) :=
  (a.list.prod a.list).retract (fun s => Prod.mk s.quotient s.remainder)
    (fun p => ⟨p.fst, p.snd⟩) (fun _ => rfl)

/-- The code of a result of the extended Euclidean algorithm is the code of its five
polynomials. -/
def Computability.Coding.extendedGcd {A : Type} (a : Coding A) : Coding (ExtendedGcd A) :=
  (a.list.prod (a.list.prod (a.list.prod (a.list.prod a.list)))).retract
    (fun s => Prod.mk s.divisor (Prod.mk s.left (Prod.mk s.right
      (Prod.mk s.leftQuotient s.rightQuotient))))
    (fun p => ⟨p.fst, p.snd.fst, p.snd.snd.fst, p.snd.snd.snd.fst, p.snd.snd.snd.snd⟩)
    (fun _ => rfl)

namespace FieldPolynomial

variable {A : Type} {relation : A → A → Prop} {f : FieldOps A relation} {t : f.semiring.ZeroTest}
variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {X : Type u} {c : Coding X} {a : Coding A}
include h

/-! ### Parts of a result -/

section

variable {s : X → Division A} (hs : Computable C c a.division s)
include hs

/-- The quotient of a computable division is computable. -/
theorem computable_quotient : Computable C c a.list (fun x => (s x).quotient) :=
  h.fst (Computable.describe hs)

/-- The remainder of a computable division is computable. -/
theorem computable_remainder : Computable C c a.list (fun x => (s x).remainder) :=
  h.snd (Computable.describe hs)

end

section

variable {s : X → ExtendedGcd A} (hs : Computable C c a.extendedGcd s)
include hs

/-- The divisor of a computable result is computable. -/
theorem computable_divisor : Computable C c a.list (fun x => (s x).divisor) :=
  h.fst (Computable.describe hs)

/-- The left factor of a computable result is computable. -/
theorem computable_left : Computable C c a.list (fun x => (s x).left) :=
  h.fst (h.snd (Computable.describe hs))

/-- The right factor of a computable result is computable. -/
theorem computable_right : Computable C c a.list (fun x => (s x).right) :=
  h.fst (h.snd (h.snd (Computable.describe hs)))

/-- The left quotient of a computable result is computable. -/
theorem computable_leftQuotient : Computable C c a.list (fun x => (s x).leftQuotient) :=
  h.fst (h.snd (h.snd (h.snd (Computable.describe hs))))

/-- The right quotient of a computable result is computable. -/
theorem computable_rightQuotient : Computable C c a.list (fun x => (s x).rightQuotient) :=
  h.snd (h.snd (h.snd (h.snd (Computable.describe hs))))

end

/-! ### The algorithms -/

variable (hf : f.Effective C a) (ht : t.Effective C a)
include hf ht

/-- Division with remainder of computable polynomials is computable. -/
theorem computable_divMod {p q : X → List A} (hp : Computable C c a.list p)
    (hq : Computable C c a.list q) :
    Computable C c a.division (fun x => divMod f t (p x) (q x)) :=
  have hR := hf.ring.semiring
  have i := h.identity (c.prod (a.prod (a.list.prod a.division)))
  have x := h.fst i
  have divisor := h.compose (CoeffList.computable_trim h ht hq) x
  have inverse := h.compose (h.compose hf.inv (CoeffList.computable_lead h ht hq)) x
  have degree := h.compose (h.natPred (CoeffList.computable_size h ht hq)) x
  have longer := h.cons (h.fst (h.snd i)) (computable_remainder h (h.snd (h.snd (h.snd i))))
  have top := CoeffList.computable_coeff (R := f.semiring) h longer degree
  have digit := h.compose ht.reduce (h.compose hR.mul (h.prodMk top inverse))
  have rest := CoeffList.computable_trim h ht (CoeffList.computable_add h hR longer
    (CoeffList.computable_smul h hR (h.compose hf.ring.neg digit) divisor))
  have empty := h.constant c a.list List.nil
  have start : Computable C c a.division (fun _ => ⟨List.nil, List.nil⟩) := .build
    (h.prodMk empty empty)
  have step : Computable C (c.prod (a.prod (a.list.prod a.division))) a.division
      (fun z => divStep f t (trim t (q z.fst)) (f.inv (lead t (q z.fst)))
        (Nat.pred (size t (q z.fst))) z.snd.fst z.snd.snd.snd) := .build
    (h.prodMk (h.cons digit (computable_quotient h (h.snd (h.snd (h.snd i))))) rest)
  h.listRec (s := fun z => divStep f t (trim t (q z.fst)) (f.inv (lead t (q z.fst)))
    (Nat.pred (size t (q z.fst))) z.snd.fst z.snd.snd.snd) start step hp

/-- The reduced inverse of the highest coefficient of a computable polynomial is computable. -/
theorem computable_leadInverse {p : X → List A} (hp : Computable C c a.list p) :
    Computable C c a (fun x => t.reduce (f.inv (lead t (p x)))) :=
  h.compose ht.reduce (h.compose hf.inv (CoeffList.computable_lead h ht hp))

/-- The multiple with highest coefficient one of a computable polynomial is computable. -/
theorem computable_monic {p : X → List A} (hp : Computable C c a.list p) :
    Computable C c a.list (fun x => monic f t (p x)) :=
  CoeffList.computable_trim h ht (CoeffList.computable_smul h hf.ring.semiring
    (computable_leadInverse h hf ht hp) hp)

/-- The result of the Euclidean algorithm for a computable polynomial and zero is computable. -/
theorem computable_last {p : X → List A} (hp : Computable C c a.list p) :
    Computable C c a.extendedGcd (fun x => ExtendedGcd.last f t (p x)) :=
  have empty := h.constant c a.list List.nil
  have inverse := h.cons (computable_leadInverse h hf ht hp) empty
  have highest := h.cons (CoeffList.computable_lead h ht hp) empty
  .build (h.prodMk (computable_monic h hf ht hp) (h.prodMk inverse (h.prodMk empty
    (h.prodMk highest empty))))

/-- One step back in the Euclidean algorithm is computable. -/
theorem computable_step {s : X → Division A} (hs : Computable C c a.division s)
    {g : X → ExtendedGcd A} (hg : Computable C c a.extendedGcd g) :
    Computable C c a.extendedGcd (fun x => ExtendedGcd.step f t (s x) (g x)) :=
  have hP := CoeffList.effective_polyRing h hf.ring
  have quotient := computable_quotient h hs
  have right := computable_right h hg
  have leftQuotient := computable_leftQuotient h hg
  have divisor := computable_divisor h hg
  have product := h.compose hP.semiring.mul (h.prodMk quotient right)
  have other := h.compose hP.semiring.mul (h.prodMk quotient leftQuotient)
  have difference := h.compose hP.semiring.add
    (h.prodMk (computable_left h hg) (h.compose hP.neg product))
  have sum := h.compose hP.semiring.add (h.prodMk other (computable_rightQuotient h hg))
  .build (h.prodMk divisor (h.prodMk right (h.prodMk
    (CoeffList.computable_trim h ht difference) (h.prodMk (CoeffList.computable_trim h ht sum)
      leftQuotient))))

/-- The result of the Euclidean algorithm with a computable number of steps is computable. -/
theorem computable_euclid {n : X → Nat} (hn : Computable C c nat n) {p q : X → List A}
    (hp : Computable C c a.list p) (hq : Computable C c a.list q) :
    Computable C c a.extendedGcd (fun x => euclid f t (n x) (p x) (q x)) :=
  have i := h.identity (c.prod (a.list.prod a.list))
  have j := h.identity (c.prod ((a.list.prod a.list).prod a.extendedGcd))
  have pair := h.fst (h.snd j)
  have next := h.prodMk (h.snd (h.snd i)) (computable_remainder h
    (computable_divMod h hf ht (h.fst (h.snd i)) (h.snd (h.snd i))))
  have back := h.compose (computable_step h hf ht (computable_divMod h hf ht (h.fst pair)
    (h.snd pair)) (h.snd (h.snd j))) (h.fst (h.identity ((c.prod ((a.list.prod a.list).prod
      a.extendedGcd)).prod (a.prod a.list))))
  have step : Computable C (c.prod ((a.list.prod a.list).prod a.extendedGcd)) a.extendedGcd
      (fun z => List.rec (motive := fun _ => ExtendedGcd A)
        (ExtendedGcd.last f t z.snd.fst.fst) (fun _ _ _ => ExtendedGcd.step f t
          (divMod f t z.snd.fst.fst z.snd.fst.snd) z.snd.snd) (trim t z.snd.fst.snd)) :=
    h.listCases (computable_last h hf ht (h.fst pair)) back
      (CoeffList.computable_trim h ht (h.snd pair))
  h.stateDescend (V := fun _ n s => euclid f t n s.fst s.snd) (σ := a.list.prod a.list)
    (s := fun x => Prod.mk (p x) (q x)) (base := fun z => ExtendedGcd.last f t z.snd.fst)
    next (computable_last h hf ht (h.fst (h.snd i))) step
    (fun _ _ => rfl) (fun _ _ _ => rfl) hn (h.prodMk hp hq)

section

variable {p q : X → List A} (hp : Computable C c a.list p) (hq : Computable C c a.list q)
include hp hq

/-- **The extended Euclidean algorithm is computable**: a greatest common divisor of two
computable polynomials, its two factors and the two quotients. -/
theorem computable_extendedGcd :
    Computable C c a.extendedGcd (fun x => extendedGcd f t (p x) (q x)) :=
  computable_euclid h hf ht (CoeffList.computable_size h ht hq) hp hq

/-- The greatest common divisor of two computable polynomials is computable. -/
theorem computable_gcd : Computable C c a.list (fun x => gcd f t (p x) (q x)) :=
  computable_divisor h (computable_extendedGcd h hf ht hp hq)

end

/-- The repeated splitting behind the separable decomposition is computable. -/
theorem computable_splitParts {n : X → Nat} (hn : Computable C c nat n) {q s : X → List A}
    (hq : Computable C c a.list q) (hs : Computable C c a.list s) :
    Computable C c a.list.list (fun x => splitParts f t (n x) (q x) (s x)) :=
  have i := h.identity (c.prod (a.list.prod a.list))
  have j := h.identity (c.prod ((a.list.prod a.list).prod a.list.list))
  have common := computable_gcd h hf ht (h.fst (h.snd i)) (h.snd (h.snd i))
  have left := CoeffList.computable_trim h ht
    (computable_quotient h (computable_divMod h hf ht (h.fst (h.snd i)) common))
  have right := CoeffList.computable_trim h ht
    (computable_quotient h (computable_divMod h hf ht (h.snd (h.snd i)) common))
  have next : Computable C (c.prod (a.list.prod a.list)) (a.list.prod a.list)
      (fun z => Prod.mk (gcd f t z.snd.fst z.snd.snd)
        (trim t (divMod f t z.snd.snd (gcd f t z.snd.fst z.snd.snd)).quotient)) :=
    h.prodMk common right
  have first := h.compose left (h.prodMk (h.fst j) (h.fst (h.snd j)))
  have longer : Computable C (c.prod ((a.list.prod a.list).prod a.list.list)) a.list.list
      (fun z => List.cons (trim t (divMod f t z.snd.fst.fst
        (gcd f t z.snd.fst.fst z.snd.fst.snd)).quotient) z.snd.snd) :=
    h.cons first (h.snd (h.snd j))
  have empty : Computable C (c.prod ((a.list.prod a.list).prod a.list.list)) a.list.list
      (fun _ => List.nil) := h.constant _ _ _
  have degree : Computable C (c.prod ((a.list.prod a.list).prod a.list.list)) nat
      (fun z => Nat.pred (size t z.snd.fst.fst)) :=
    h.natPred (CoeffList.computable_size h ht (h.fst (h.fst (h.snd j))))
  have step : Computable C (c.prod ((a.list.prod a.list).prod a.list.list)) a.list.list
      (fun z => Nat.rec (motive := fun _ => List (List A)) List.nil
        (fun _ _ => List.cons (trim t (divMod f t z.snd.fst.fst
          (gcd f t z.snd.fst.fst z.snd.fst.snd)).quotient) z.snd.snd)
        (Nat.pred (size t z.snd.fst.fst))) :=
    h.natCases empty (h.compose longer (h.fst (h.identity _))) degree
  h.stateDescend (V := fun _ n s => splitParts f t n s.fst s.snd) (σ := a.list.prod a.list)
    (s := fun x => Prod.mk (q x) (s x)) next
    (h.constant (c.prod (a.list.prod a.list)) a.list.list List.nil) step
    (fun _ _ => rfl) (fun _ _ _ => rfl) hn (h.prodMk hq hs)

section

variable {p : X → List A} (hp : Computable C c a.list p)
include hp

/-- The separable part of a computable polynomial is computable. -/
theorem computable_separablePart : Computable C c a.list (fun x => separablePart f t (p x)) :=
  computable_monic h hf ht (computable_leftQuotient h (computable_extendedGcd h hf ht hp
    (CoeffList.computable_derivative h hf.ring.semiring hp)))

/-- The repeated part of a computable polynomial is computable. -/
theorem computable_repeatedPart : Computable C c a.list (fun x => repeatedPart f t (p x)) :=
  have result := computable_extendedGcd h hf ht hp
    (CoeffList.computable_derivative h hf.ring.semiring hp)
  CoeffList.computable_trim h ht (CoeffList.computable_smul h hf.ring.semiring
    (CoeffList.computable_lead h ht (computable_leftQuotient h result))
    (computable_divisor h result))

/-- The separable decomposition of a computable polynomial is computable. -/
theorem computable_separableParts :
    Computable C c a.list.list (fun x => separableParts f t (p x)) :=
  computable_splitParts h hf ht (CoeffList.computable_size h ht hp)
    (computable_separablePart h hf ht hp) (computable_repeatedPart h hf ht hp)

end

end FieldPolynomial

end Omega
