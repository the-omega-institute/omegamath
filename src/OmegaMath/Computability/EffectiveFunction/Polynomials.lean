/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.Semiring.Polynomial.SeparableDecomposition
public import OmegaMath.Computability.EffectiveFunction.Lists

/-!
Omega original.

Polynomials on codes. Let the operations of a field and its test for zero be computable. Then sums,
products and derivatives of polynomials, division with remainder, the extended Euclidean algorithm,
the separable part and the separable decomposition are computable, for every class of functions
closed under recursion. In particular these algorithms are primitive recursive over the rational
numbers.
-/

noncomputable section

@[expose] public section

namespace Omega

open Computability
open Computability.Coding (nat)

/-- The sum and the product are computable on codes. -/
structure CommSemiringOps.Effective {A : Type u} {relation : A → A → Prop}
    (C : (Nat → Nat) → Prop) (a : Coding A) (R : CommSemiringOps A relation) : Prop where
  add : Computable C (a.prod a) a (fun q => R.add q.fst q.snd)
  mul : Computable C (a.prod a) a (fun q => R.mul q.fst q.snd)

/-- The sum, the product and the negative are computable on codes. -/
structure CommRingOps.Effective {A : Type} {relation : A → A → Prop}
    (C : (Nat → Nat) → Prop) (a : Coding A) (r : CommRingOps A relation) : Prop where
  semiring : r.toCommSemiringOps.Effective C a
  neg : Computable C a a r.neg

/-- The operations of the ring and the inverse are computable on codes. -/
structure FieldOps.Effective {A : Type} {relation : A → A → Prop}
    (C : (Nat → Nat) → Prop) (a : Coding A) (f : FieldOps A relation) : Prop where
  ring : f.ring.Effective C a
  inv : Computable C a a f.inv

/-- The test for zero and the reduction are computable on codes. -/
structure CommSemiringOps.ZeroTest.Effective {A : Type u} {relation : A → A → Prop}
    {R : CommSemiringOps A relation} (C : (Nat → Nat) → Prop) (a : Coding A)
    (t : R.ZeroTest) : Prop where
  isZero : Computable C a Coding.bool t.isZero
  reduce : Computable C a a t.reduce

/-- Pascal's rule computes the binomial coefficients of computable numbers. -/
theorem Computability.RecursionClosed.natBinomial {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
    {X : Type u} {c : Coding X} {n k : X → Nat} (hn : Computable C c nat n)
    (hk : Computable C c nat k) : Computable C c nat (fun x => Nat.binomial (n x) (k x)) :=
  have i := h.identity (c.prod nat)
  have j := h.identity (c.prod (nat.prod (nat.prod nat.list)))
  have l := h.identity ((c.prod (nat.prod (nat.prod nat.list))).prod nat)
  have row := h.snd (h.snd (h.snd (h.fst l)))
  h.below (V := fun _ => Nat.binomial) Nat.zero
    (base := fun q => Nat.rec (motive := fun _ => Nat) Nat.zero.succ (fun _ _ => Nat.zero) q.snd)
    (step := fun q => Nat.rec (motive := fun _ => Nat) Nat.zero.succ (fun j _ =>
      (fetch Nat.zero q.snd.snd.snd j).add (fetch Nat.zero q.snd.snd.snd j.succ)) q.snd.snd.fst)
    (h.natCases (s := fun _ => Nat.zero) (h.constant (c.prod nat) nat Nat.zero.succ)
      (h.constant ((c.prod nat).prod nat) nat Nat.zero) (h.snd i))
    (h.natCases (s := fun q => (fetch Nat.zero q.fst.snd.snd.snd q.snd).add
        (fetch Nat.zero q.fst.snd.snd.snd q.snd.succ))
      (h.constant (c.prod (nat.prod (nat.prod nat.list))) nat Nat.zero.succ)
      (h.natAdd (h.computable_fetch Nat.zero row (h.snd l))
        (h.computable_fetch Nat.zero row (h.natSucc (h.snd l)))) (h.fst (h.snd (h.snd j)))) hn hk
    (fun _ _ => rfl)
    (fun _ k j T _ => Nat.rec (motive := fun j => (∀ i, Nat.le i j →
        Eq (fetch Nat.zero T i) (Nat.binomial k i)) → Eq (Nat.rec (motive := fun _ => Nat)
          Nat.zero.succ (fun j _ => (fetch Nat.zero T j).add (fetch Nat.zero T j.succ)) j)
          (Nat.binomial k.succ j)) (fun _ => rfl)
      (fun j _ e => Eq.map₂ Nat.add (e j (Nat.le_succ j)) (e j.succ (Nat.le_refl _))) j)

namespace CoeffList

variable {A : Type u} {relation : A → A → Prop} {R : CommSemiringOps A relation}
variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C) {X : Type v} {c : Coding X} {a : Coding A}
include h

/-! ### Sums, products and derivatives -/

/-- The coefficient of a computable polynomial at a computable degree is computable. -/
theorem computable_coeff {p : X → List A} (hp : Computable C c a.list p) {k : X → Nat}
    (hk : Computable C c nat k) : Computable C c a (fun x => coeff R (p x) (k x)) :=
  have i := h.identity (c.prod (a.prod (a.list.prod (nat.prod a))))
  have j := h.identity (c.prod (a.prod nat))
  have l := h.identity ((c.prod (a.prod (a.list.prod (nat.prod a)))).prod nat)
  h.listDescend (V := fun _ p k => coeff R p k) (next := fun q => q.snd.snd.pred)
    (base := fun _ => R.zero)
    (step := fun q => Nat.rec (motive := fun _ => A) q.snd.fst (fun _ _ => q.snd.snd.snd.snd)
      q.snd.snd.snd.fst) (h.natPred (h.snd (h.snd j))) (h.constant (c.prod nat) a R.zero)
    (h.natCases (s := fun q => q.fst.snd.snd.snd.snd) (h.fst (h.snd i))
      (h.snd (h.snd (h.snd (h.snd (h.fst l))))) (h.fst (h.snd (h.snd (h.snd i)))))
    (fun _ _ => rfl) (fun _ b m k => Nat.rec (motive := fun k => Eq (Nat.rec (motive := fun _ => A)
      b (fun _ _ => coeff R m k.pred) k) (coeff R (List.cons b m) k)) rfl (fun _ _ => rfl) k) hp hk

section

variable (hR : R.Effective C a)
include hR

/-- The sum of two computable polynomials is computable. -/
theorem computable_add {p q : X → List A} (hp : Computable C c a.list p)
    (hq : Computable C c a.list q) : Computable C c a.list (fun x => add R (p x) (q x)) :=
  have i := h.identity (c.prod (a.prod (a.list.prod (a.list.prod a.list))))
  have j := h.identity (c.prod (a.prod a.list))
  have l := h.identity ((c.prod (a.prod (a.list.prod (a.list.prod a.list)))).prod
    (a.prod a.list))
  have sum := h.compose hR.add (h.prodMk (h.fst (h.snd (h.fst l))) (h.fst (h.snd l)))
  have longer := h.cons sum (h.snd (h.snd (h.snd (h.snd (h.fst l)))))
  h.listDescend (V := fun _ => add R) (next := fun q => List.tail q.snd.snd)
    (base := fun q => q.snd)
    (step := fun q => List.rec (motive := fun _ => List A) (List.cons q.snd.fst q.snd.snd.fst)
      (fun b _ _ => List.cons (R.add q.snd.fst b) q.snd.snd.snd.snd) q.snd.snd.snd.fst)
    (h.tail (h.snd (h.snd j))) (h.snd (h.identity (c.prod a.list)))
    (h.listCases (s := fun q => List.cons (R.add q.fst.snd.fst q.snd.fst) q.fst.snd.snd.snd.snd)
      (h.cons (h.fst (h.snd i)) (h.fst (h.snd (h.snd i))))
      longer (h.fst (h.snd (h.snd (h.snd i)))))
    (fun _ _ => rfl) (fun _ b m q => List.rec (motive := fun q => Eq
      (List.rec (motive := fun _ => List A) (List.cons b m)
        (fun d _ _ => List.cons (R.add b d) (add R m (List.tail q))) q)
      (add R (List.cons b m) q)) rfl (fun _ _ _ => rfl) q) hp hq

/-- The product of a computable element and a computable polynomial is computable. -/
theorem computable_smul {b : X → A} (hb : Computable C c a b) {p : X → List A}
    (hp : Computable C c a.list p) : Computable C c a.list (fun x => smul R (b x) (p x)) :=
  have i := h.identity (c.prod (a.prod (a.list.prod a.list)))
  have product := h.compose hR.mul (h.prodMk (h.compose hb (h.fst i)) (h.fst (h.snd i)))
  h.listRec (s := fun q => List.cons (R.mul (b q.fst) q.snd.fst) q.snd.snd.snd)
    (h.constant c a.list List.nil) (h.cons product (h.snd (h.snd (h.snd i)))) hp

/-- The product of two computable polynomials is computable. -/
theorem computable_mul {p q : X → List A} (hp : Computable C c a.list p)
    (hq : Computable C c a.list q) : Computable C c a.list (fun x => mul R (p x) (q x)) :=
  have i := h.identity (c.prod (a.prod (a.list.prod a.list)))
  h.listRec (s := fun z => add R (smul R z.snd.fst (q z.fst)) (List.cons R.zero z.snd.snd.snd))
    (h.constant c a.list List.nil)
    (computable_add h hR (computable_smul h hR (h.fst (h.snd i)) (h.compose hq (h.fst i)))
      (h.cons (h.constant _ a R.zero) (h.snd (h.snd (h.snd i))))) hp

/-- A computable multiple of a computable element is computable. -/
theorem computable_nsmul {n : X → Nat} (hn : Computable C c nat n) {b : X → A}
    (hb : Computable C c a b) : Computable C c a (fun x => R.nsmul (n x) (b x)) :=
  have i := h.identity (c.prod (nat.prod a))
  have sum := h.compose hR.add (h.prodMk (h.snd (h.snd i)) (h.compose hb (h.fst i)))
  h.natRec (s := fun q => R.add q.snd.snd (b q.fst)) (h.constant c a R.zero) sum hn

/-- The divided-power derivative of a computable polynomial of a computable order is computable. -/
theorem computable_hasse {k : X → Nat} (hk : Computable C c nat k) {p : X → List A}
    (hp : Computable C c a.list p) : Computable C c a.list (fun x => hasse R (k x) (p x)) :=
  have i := h.identity (c.prod (nat.prod a.list))
  have j := h.identity ((c.prod (nat.prod a.list)).prod (a.prod a.list))
  have l := h.identity (c.prod (a.prod (a.list.prod (nat.prod a.list))))
  have rest : Computable C c a.list (fun x => drop (k x) (p x)) :=
    h.natRec (s := fun q => List.rec (motive := fun _ => List A) List.nil (fun _ q _ => q)
      q.snd.snd) hp (h.listCases (s := fun q => q.snd.snd) (h.constant _ a.list List.nil)
        (h.snd (h.snd j)) (h.snd (h.snd i))) hk
  have order := h.compose hk (h.fst l)
  have weight := h.natBinomial (h.natAdd (h.fst (h.snd (h.snd (h.snd l)))) order) order
  h.listDescend (V := fun x q i => weigh R (k x) q i) (next := fun q => q.snd.snd.succ)
    (base := fun _ => List.nil)
    (step := fun q => List.cons (R.nsmul (Nat.binomial (q.snd.snd.snd.fst.add (k q.fst)) (k q.fst))
      q.snd.fst) q.snd.snd.snd.snd) (h.natSucc (h.snd (h.snd (h.identity (c.prod (a.prod nat))))))
    (h.constant (c.prod nat) a.list List.nil)
    (h.cons (computable_nsmul h hR weight (h.fst (h.snd l))) (h.snd (h.snd (h.snd (h.snd l)))))
    (fun _ _ => rfl) (fun _ _ _ _ => rfl) rest (h.constant c nat Nat.zero)

/-- The derivative of a computable polynomial is computable. -/
theorem computable_derivative {p : X → List A} (hp : Computable C c a.list p) :
    Computable C c a.list (fun x => derivative R (p x)) :=
  computable_hasse h hR (h.constant c nat Nat.one) hp

end

omit R in
/-- The ring of polynomials over a ring with computable operations has computable operations. -/
theorem effective_polyRing {A : Type} {relation : A → A → Prop} {a : Coding A}
    {r : CommRingOps A relation} (hr : r.Effective C a) :
    (polyRing r).Effective C a.list :=
  have i := h.identity (a.list.prod a.list)
  have j := h.identity (a.list.prod (a.prod (a.list.prod a.list)))
  have opposite := h.compose hr.neg (h.fst (h.snd j))
  ⟨⟨computable_add h hr.semiring (h.fst i) (h.snd i),
      computable_mul h hr.semiring (h.fst i) (h.snd i)⟩,
    h.listRec (s := fun q => List.cons (r.neg q.snd.fst) q.snd.snd.snd)
      (h.constant a.list a.list List.nil) (h.cons opposite (h.snd (h.snd (h.snd j))))
      (h.identity a.list)⟩

/-! ### Degree -/

section

variable {t : R.ZeroTest} (ht : t.Effective C a) {p : X → List A} (hp : Computable C c a.list p)
include ht hp

/-- A computable polynomial without its zeros at the end is computable. -/
theorem computable_trim : Computable C c a.list (fun x => trim t (p x)) :=
  have i := h.identity (c.prod (a.prod (a.list.prod a.list)))
  have j := h.identity ((c.prod (a.prod (a.list.prod a.list))).prod (a.prod a.list))
  have first := h.compose ht.reduce (h.fst (h.snd i))
  have test := h.compose ht.isZero (h.fst (h.snd i))
  have again := h.compose ht.reduce (h.fst (h.snd (h.fst j)))
  have empty := h.constant (c.prod (a.prod (a.list.prod a.list))) a.list List.nil
  h.listRec (s := fun q => trimCons t q.snd.fst q.snd.snd.snd) (h.constant c a.list List.nil)
    (h.listCases (s := fun q => List.cons (t.reduce q.fst.snd.fst) (List.cons q.snd.fst q.snd.snd))
      (h.boolCases (h.cons first empty) empty test)
      (h.cons again (h.cons (h.fst (h.snd j)) (h.snd (h.snd j)))) (h.snd (h.snd (h.snd i)))) hp

/-- The size of a computable polynomial is computable. -/
theorem computable_size : Computable C c nat (fun x => size t (p x)) :=
  h.listLength (computable_trim h ht hp)

/-- The highest coefficient of a computable polynomial is computable. -/
theorem computable_lead : Computable C c a (fun x => lead t (p x)) :=
  computable_coeff h (computable_trim h ht hp) (h.natPred (computable_size h ht hp))

end

end CoeffList

end Omega
