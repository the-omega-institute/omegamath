/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Algebra.QuadraticExt.Polynomial
public import OmegaMath.Data.FiniteRatio.Order
public import OmegaMath.Harmonic.PiFreeHaar.Step

/-!
Omega original.

The moment functional on finite sums of monomials in four coordinates, with every exponent allowed
and odd exponents giving zero. The functional depends only on the coefficients of the sum, and
multiplying the sum by `w² + x² + y² + z²` does not change it.
-/

noncomputable section

@[expose] public section

namespace Omega.Harmonic.PiFreeHaar

open Numerals
open FiniteRatio (Equivalent)
open Polynomial (Variables Expr e0 e1 e2 e3 e4 e5)

/-! ### Moments of single monomials -/

/-- Whether a number is odd or twice a given number. -/
inductive Parity where
  | odd
  | even (half : Nat)

namespace Parity

/-- The parity after adding two. -/
def next (p : Parity) : Parity := Parity.rec odd (fun k => even k.succ) p

end Parity

/-- The parities of two consecutive numbers. -/
structure ParityPair where
  current : Parity
  following : Parity

/-- The parities of `n` and `n + 1`. -/
def parityPair (n : Nat) : ParityPair :=
  Nat.rec ⟨.even Nat.zero, .odd⟩ (fun _ p => ⟨p.following, p.current.next⟩) n

/-- The parity of a number together with its half when it is even. -/
def parity (n : Nat) : Parity := (parityPair n).current

/-- A double is even with the given half, and its successor is odd. -/
theorem parity_double (k : Nat) :
    And (Eq (parity (two.mul k)) (.even k)) (Eq (parity (two.mul k).succ) .odd) :=
  have step (k : Nat) : Eq (two.mul k.succ) (two.mul k).succ.succ :=
    (Nat.mul_succ two k).trans
      ((Nat.add_succ (two.mul k) Nat.one).trans (congrArg Nat.succ (Nat.add_one (two.mul k))))
  Nat.rec (motive := fun k => And (Eq (parity (two.mul k)) (.even k))
      (Eq (parity (two.mul k).succ) .odd))
    (And.intro (congrArg parity (Nat.mul_zero two))
      (congrArg (fun n => parity (Nat.succ n)) (Nat.mul_zero two)))
    (fun k ih => And.intro
      ((congrArg parity (step k)).trans (congrArg Parity.next ih.left))
      ((congrArg (fun n => parity (Nat.succ n)) (step k)).trans
        (congrArg Parity.next ih.right))) k

/-- The moment `H(a, b, c, d)` as a finite ratio. -/
def finiteMoment (a b c d : Nat) : FiniteRatio :=
  ⟨Int.ofNat (haarNumerator a b c d), (haarDenominator a b c d).pred⟩

/-- The finite ratio represents the factorial moment. -/
theorem finiteMoment_toRatio (a b c d : Nat) :
    Eq (finiteMoment a b c d).toRatio (haarMonomial a b c d) :=
  let n := Int.ofNat (haarNumerator a b c d)
  (Nat.rec (motive := fun k => Not (Eq k Nat.zero) →
      Eq (IntRatio.fraction n k.pred) (IntRatio.value n k))
    (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) (haarDenominator a b c d))
    (haarDenominator_ne_zero a b c d)

/-- The finite ratio of a moment with even exponents is positive. -/
theorem finiteMoment_pos (a b c d : Nat) : FiniteRatio.Lt FiniteRatio.zero (finiteMoment a b c d) :=
  Eq.subst (motive := IntRatio.Lt (IntRatio.ofInt Int.zero)) (finiteMoment_toRatio a b c d).symm
    (haarMonomial_pos a b c d)

/-- The moment read off from four parities: zero when one of them is odd. -/
def parityMoment (p q r s : Parity) : FiniteRatio :=
  Parity.rec FiniteRatio.zero (fun a => Parity.rec FiniteRatio.zero (fun b =>
    Parity.rec FiniteRatio.zero (fun c => Parity.rec FiniteRatio.zero
      (fun d => finiteMoment a b c d) s) r) q) p

/-- The moment of `w^a x^b y^c z^d` for any exponents. -/
def monomialMoment (e : Exponents) : FiniteRatio :=
  parityMoment (parity e.a) (parity e.b) (parity e.c) (parity e.d)

/-- On even exponents the moment is the factorial expression `H(a, b, c, d)`. -/
theorem monomialMoment_even (a b c d : Nat) :
    Eq (monomialMoment ⟨two.mul a, two.mul b, two.mul c, two.mul d⟩).toRatio
      (haarMonomial a b c d) :=
  (congrArg FiniteRatio.toRatio
    ((Eq.map₂ (fun p q => parityMoment p q (parity (two.mul c)) (parity (two.mul d)))
        (parity_double a).left (parity_double b).left).trans
      (Eq.map₂ (fun r s => parityMoment (.even a) (.even b) r s)
        (parity_double c).left (parity_double d).left))).trans
    (finiteMoment_toRatio a b c d)

private theorem parityMoment_odd (p q r s : Parity)
    (h : Or (Eq p .odd) (Or (Eq q .odd) (Or (Eq r .odd) (Eq s .odd)))) :
    Eq (parityMoment p q r s) FiniteRatio.zero :=
  let P (p q r s : Parity) := Eq (parityMoment p q r s) FiniteRatio.zero
  have fourth (p q r : Parity) : P p q r .odd :=
    Parity.rec (motive := fun p => P p q r .odd) rfl (fun a =>
      Parity.rec (motive := fun q => P (.even a) q r .odd) rfl (fun b =>
        Parity.rec (motive := fun r => P (.even a) (.even b) r .odd) rfl (fun _ => rfl) r) q) p
  have third (p q s : Parity) : P p q .odd s :=
    Parity.rec (motive := fun p => P p q .odd s) rfl (fun a =>
      Parity.rec (motive := fun q => P (.even a) q .odd s) rfl (fun _ => rfl) q) p
  have second (p r s : Parity) : P p .odd r s :=
    Parity.rec (motive := fun p => P p .odd r s) rfl (fun _ => rfl) p
  h.elim (fun h => Eq.subst (motive := fun p => P p q r s) h.symm rfl)
    (fun h => h.elim (fun h => Eq.subst (motive := fun q => P p q r s) h.symm (second p r s))
      (fun h => h.elim (fun h => Eq.subst (motive := fun r => P p q r s) h.symm (third p q s))
        (fun h => Eq.subst (motive := fun s => P p q r s) h.symm (fourth p q r))))

/-- The number is one more than a double. -/
def IsOdd (n : Nat) : Prop := Exists (fun k : Nat => Eq n (two.mul k).succ)

/-- The moment of a monomial with an odd exponent is zero. -/
theorem monomialMoment_odd (e : Exponents)
    (h : Or (IsOdd e.a) (Or (IsOdd e.b) (Or (IsOdd e.c) (IsOdd e.d)))) :
    Eq (monomialMoment e) FiniteRatio.zero :=
  have read {n : Nat} (h : IsOdd n) : Eq (parity n) .odd :=
    h.elim (fun k hk => (congrArg parity hk).trans (parity_double k).right)
  parityMoment_odd _ _ _ _ (h.elim (fun h => Or.inl (read h)) (fun h => Or.inr
    (h.elim (fun h => Or.inl (read h)) (fun h => Or.inr
      (h.elim (fun h => Or.inl (read h)) (fun h => Or.inr (read h)))))))

private theorem zero_sum : Equivalent (((FiniteRatio.zero.add FiniteRatio.zero).add
    FiniteRatio.zero).add FiniteRatio.zero) FiniteRatio.zero :=
  let law := rationalRingLaws
  law.trans (law.add_zero _) (law.trans (law.add_zero _) (law.add_zero _))

private theorem finiteMoment_direction_sum (a b c d : Nat) :
    Equivalent ((((finiteMoment a.succ b c d).add (finiteMoment a b.succ c d)).add
        (finiteMoment a b c.succ d)).add (finiteMoment a b c d.succ))
      (finiteMoment a b c d) :=
  have read (a b c d : Nat) : IntRatio.Equivalent (finiteMoment a b c d).toRatio
      (haarMonomial a b c d) :=
    Eq.subst (motive := IntRatio.Equivalent (finiteMoment a b c d).toRatio)
      (finiteMoment_toRatio a b c d) (IntRatio.equivalent_refl _)
  IntRatio.Equivalent.trans
    (IntRatio.add_congr (IntRatio.add_congr (IntRatio.add_congr (read a.succ b c d)
      (read a b.succ c d)) (read a b c.succ d)) (read a b c d.succ))
    ((haarMonomial_direction_sum a b c d).trans (read a b c d).symm)

private theorem parityMoment_direction_sum (p q r s : Parity) :
    Equivalent ((((parityMoment p.next q r s).add (parityMoment p q.next r s)).add
        (parityMoment p q r.next s)).add (parityMoment p q r s.next))
      (parityMoment p q r s) :=
  let P (p q r s : Parity) := Equivalent ((((parityMoment p.next q r s).add
    (parityMoment p q.next r s)).add (parityMoment p q r.next s)).add (parityMoment p q r s.next))
      (parityMoment p q r s)
  Parity.rec (motive := fun p => P p q r s) zero_sum (fun a =>
    Parity.rec (motive := fun q => P (.even a) q r s) zero_sum (fun b =>
      Parity.rec (motive := fun r => P (.even a) (.even b) r s) zero_sum (fun c =>
        Parity.rec (motive := fun s => P (.even a) (.even b) (.even c) s) zero_sum
          (fun d => finiteMoment_direction_sum a b c d) s) r) q) p

/-- For every monomial, the moments after raising one exponent by two add up to the moment. -/
theorem monomialMoment_direction_sum (a b c d : Nat) :
    Equivalent ((((monomialMoment ⟨a.succ.succ, b, c, d⟩).add
        (monomialMoment ⟨a, b.succ.succ, c, d⟩)).add
        (monomialMoment ⟨a, b, c.succ.succ, d⟩)).add (monomialMoment ⟨a, b, c, d.succ.succ⟩))
      (monomialMoment ⟨a, b, c, d⟩) :=
  parityMoment_direction_sum (parity a) (parity b) (parity c) (parity d)

/-! ### Finite sums of monomials -/

/-- A finite sum of monomials in four coordinates with finite-ratio coefficients. -/
inductive MonomialSum where
  | nil
  | cons (coefficient : FiniteRatio) (exponents : Exponents) (tail : MonomialSum)

/-- The exponents of a product of two monomials. -/
def Exponents.add (e f : Exponents) : Exponents :=
  ⟨e.a.add f.a, e.b.add f.b, e.c.add f.c, e.d.add f.d⟩

namespace MonomialSum

/-- The sum of two finite sums. -/
def append (p q : MonomialSum) : MonomialSum := MonomialSum.rec q (fun c e _ v => .cons c e v) p

/-- The product of one monomial term with a finite sum. -/
def term (c : FiniteRatio) (e : Exponents) (p : MonomialSum) : MonomialSum :=
  MonomialSum.rec .nil (fun b f _ v => .cons (c.mul b) (e.add f) v) p

/-- The product of two finite sums, expanded term by term. -/
def mul (p q : MonomialSum) : MonomialSum :=
  MonomialSum.rec .nil (fun c e _ v => (term c e q).append v) p

/-- The polynomial `w² + x² + y² + z²`. -/
def normSq : MonomialSum :=
  .cons .one ⟨two, .zero, .zero, .zero⟩ (.cons .one ⟨.zero, two, .zero, .zero⟩
    (.cons .one ⟨.zero, .zero, two, .zero⟩ (.cons .one ⟨.zero, .zero, .zero, two⟩ .nil)))

/-- The product of a finite sum with the `n`-th power of `w² + x² + y² + z²`. -/
def mulNormSqPow (p : MonomialSum) (n : Nat) : MonomialSum :=
  Nat.rec p (fun _ q => q.mul normSq) n

/-- The moment functional, extended linearly from monomials. -/
def expectation (p : MonomialSum) : FiniteRatio :=
  MonomialSum.rec FiniteRatio.zero (fun c e _ v => (c.mul (monomialMoment e)).add v) p

/-- The functional is additive. -/
theorem expectation_append (p q : MonomialSum) :
    Equivalent (p.append q).expectation (p.expectation.add q.expectation) :=
  let law := rationalRingLaws
  MonomialSum.rec (motive := fun p =>
      Equivalent (p.append q).expectation (p.expectation.add q.expectation))
    (law.symm (law.zero_add q.expectation))
    (fun c e tail ih =>
      law.trans (law.add_congr (law.refl (c.mul (monomialMoment e))) ih)
        (law.symm (law.add_assoc (c.mul (monomialMoment e)) tail.expectation q.expectation))) p

private theorem term_normSq (c : FiniteRatio) (e : Exponents) :
    Equivalent (term c e normSq).expectation (c.mul (monomialMoment e)) :=
  let law := rationalRingLaws
  let h₁ := monomialMoment ⟨e.a.succ.succ, e.b, e.c, e.d⟩
  let h₂ := monomialMoment ⟨e.a, e.b.succ.succ, e.c, e.d⟩
  let h₃ := monomialMoment ⟨e.a, e.b, e.c.succ.succ, e.d⟩
  let h₄ := monomialMoment ⟨e.a, e.b, e.c, e.d.succ.succ⟩
  let u := c.mul FiniteRatio.one
  have shape : Eq (term c e normSq).expectation
      ((u.mul h₁).add ((u.mul h₂).add ((u.mul h₃).add ((u.mul h₄).add .zero)))) :=
    have flat (n : Nat) : Eq (n.add .zero) n := Nat.add_zero n
    have lift (n : Nat) : Eq (n.add two) n.succ.succ :=
      (Nat.add_succ n Nat.one).trans (congrArg Nat.succ (Nat.add_one n))
    have tuple {a a' b b' c c' d d' : Nat} (ha : Eq a a') (hb : Eq b b') (hc : Eq c c')
        (hd : Eq d d') : Eq (monomialMoment ⟨a, b, c, d⟩) (monomialMoment ⟨a', b', c', d'⟩) :=
      (Eq.map₂ (fun x y => monomialMoment ⟨x, y, c, d⟩) ha hb).trans
        (Eq.map₂ (fun x y => monomialMoment ⟨a', b', x, y⟩) hc hd)
    let join {x x' y y' : FiniteRatio} (hx : Eq x x') (hy : Eq y y') :
        Eq ((u.mul x).add y) ((u.mul x').add y') :=
      Eq.map₂ (fun s t => (FiniteRatio.mul u s).add t) hx hy
    join (tuple (lift e.a) (flat e.b) (flat e.c) (flat e.d))
      (join (tuple (flat e.a) (lift e.b) (flat e.c) (flat e.d))
        (join (tuple (flat e.a) (flat e.b) (lift e.c) (flat e.d))
          (join (tuple (flat e.a) (flat e.b) (flat e.c) (lift e.d)) rfl)))
  let vars := Variables.cons c (Variables.cons h₁ (Variables.cons h₂ (Variables.cons h₃
    (Variables.cons h₄ (Variables.nil rationalRing)))))
  let w := e0.mul .one
  Eq.subst (motive := fun x => Equivalent x (c.mul (monomialMoment e))) shape.symm
    (law.trans (Polynomial.prove rationalRing law vars
        ((w.mul e1).add ((w.mul e2).add ((w.mul e3).add ((w.mul e4).add .zero))))
        (e0.mul (((e1.add e2).add e3).add e4)) rfl)
      (law.mul_congr (law.refl c) (monomialMoment_direction_sum e.a e.b e.c e.d)))

/-- Multiplying a finite sum of monomials by `w² + x² + y² + z²` does not change its value under
the moment functional. -/
theorem expectation_mul_normSq (p : MonomialSum) :
    Equivalent (p.mul normSq).expectation p.expectation :=
  let law := rationalRingLaws
  MonomialSum.rec (motive := fun p => Equivalent (p.mul normSq).expectation p.expectation)
    (law.refl FiniteRatio.zero)
    (fun c e tail ih => law.trans (expectation_append (term c e normSq) (tail.mul normSq))
      (law.add_congr (term_normSq c e) ih)) p

/-- Multiplying by any power of `w² + x² + y² + z²` does not change the value. -/
theorem expectation_mulNormSqPow (p : MonomialSum) (n : Nat) :
    Equivalent (p.mulNormSqPow n).expectation p.expectation :=
  let law := rationalRingLaws
  Nat.rec (motive := fun n => Equivalent (p.mulNormSqPow n).expectation p.expectation)
    (law.refl p.expectation)
    (fun n ih => law.trans (expectation_mul_normSq (p.mulNormSqPow n)) ih) n

/-! ### The value depends only on the coefficients -/

private def same (e f : Exponents) : Bool :=
  ((e.a.beq f.a).and (e.b.beq f.b)).and ((e.c.beq f.c).and (e.d.beq f.d))

private theorem and_true {x y : Bool} (h : Eq (x.and y) .true) :
    And (Eq x .true) (Eq y .true) :=
  (Bool.rec (motive := fun x => Eq (x.and y) .true → And (Eq x .true) (Eq y .true))
    (fun h => False.elim (Bool.noConfusion h)) (fun h => And.intro rfl h) x) h

private theorem beq_eq (a b : Nat) (h : Eq (a.beq b) .true) : Eq a b :=
  Nat.rec (motive := fun a => ∀ b, Eq (Nat.beq a b) .true → Eq a b)
    (fun b => Nat.rec (motive := fun b => Eq (Nat.beq .zero b) .true → Eq Nat.zero b)
      (fun _ => rfl) (fun _ _ h => False.elim (Bool.noConfusion h)) b)
    (fun a ih b => Nat.rec (motive := fun b => Eq (Nat.beq a.succ b) .true → Eq a.succ b)
      (fun h => False.elim (Bool.noConfusion h)) (fun b _ h => congrArg Nat.succ (ih b h)) b) a b h

private theorem same_eq {e f : Exponents} (h : Eq (same e f) .true) : Eq e f :=
  have ab := and_true (and_true h).left
  have cd := and_true (and_true h).right
  (Eq.map₂ (fun a b => Exponents.mk a b e.c e.d) (beq_eq _ _ ab.left) (beq_eq _ _ ab.right)).trans
    (Eq.map₂ (fun c d => Exponents.mk f.a f.b c d) (beq_eq _ _ cd.left) (beq_eq _ _ cd.right))

private theorem same_refl (e : Exponents) : Eq (same e e) .true :=
  Eq.map₂ Bool.and (Eq.map₂ Bool.and (Nat.beq_refl e.a) (Nat.beq_refl e.b))
    (Eq.map₂ Bool.and (Nat.beq_refl e.c) (Nat.beq_refl e.d))

/-- The coefficient of the monomial `e`, that is the sum of the coefficients of its terms. -/
def coefficient (e : Exponents) (p : MonomialSum) : FiniteRatio :=
  MonomialSum.rec FiniteRatio.zero (fun c f _ v => Bool.rec v (c.add v)
    (((e.a.beq f.a).and (e.b.beq f.b)).and ((e.c.beq f.c).and (e.d.beq f.d)))) p

private def remove (e : Exponents) (p : MonomialSum) : MonomialSum :=
  MonomialSum.rec .nil (fun c f _ v => Bool.rec (.cons c f v) v (same e f)) p

private def length (p : MonomialSum) : Nat := MonomialSum.rec .zero (fun _ _ _ n => n.succ) p

private theorem by_same {P : Prop} (e f : Exponents) (yes : Eq (same e f) .true → P)
    (no : Eq (same e f) .false → P) : P :=
  Bool.rec (motive := fun b => Eq (same e f) b → P) no yes (same e f) rfl

private theorem coefficient_hit {e f : Exponents} (h : Eq (same e f) .true) (c : FiniteRatio)
    (p : MonomialSum) : Eq (coefficient e (.cons c f p)) (c.add (coefficient e p)) :=
  congrArg (fun b => Bool.rec (motive := fun _ => FiniteRatio) (coefficient e p)
    (c.add (coefficient e p)) b) h

private theorem coefficient_miss {e f : Exponents} (h : Eq (same e f) .false) (c : FiniteRatio)
    (p : MonomialSum) : Eq (coefficient e (.cons c f p)) (coefficient e p) :=
  congrArg (fun b => Bool.rec (motive := fun _ => FiniteRatio) (coefficient e p)
    (c.add (coefficient e p)) b) h

private theorem remove_hit {e f : Exponents} (h : Eq (same e f) .true) (c : FiniteRatio)
    (p : MonomialSum) : Eq (remove e (.cons c f p)) (remove e p) :=
  congrArg (fun b => Bool.rec (motive := fun _ => MonomialSum) (.cons c f (remove e p))
    (remove e p) b) h

private theorem remove_miss {e f : Exponents} (h : Eq (same e f) .false) (c : FiniteRatio)
    (p : MonomialSum) : Eq (remove e (.cons c f p)) (.cons c f (remove e p)) :=
  congrArg (fun b => Bool.rec (motive := fun _ => MonomialSum) (.cons c f (remove e p))
    (remove e p) b) h

private theorem length_remove (e : Exponents) (p : MonomialSum) :
    Nat.le (length (remove e p)) (length p) :=
  MonomialSum.rec (motive := fun p => Nat.le (length (remove e p)) (length p))
    (Nat.le_refl Nat.zero)
    (fun c f tail ih => by_same e f
      (fun h => Eq.subst (motive := fun q => Nat.le (length q) (length tail).succ)
        (remove_hit h c tail).symm (Nat.le_succ_of_le ih))
      (fun h => Eq.subst (motive := fun q => Nat.le (length q) (length tail).succ)
        (remove_miss h c tail).symm (Nat.succ_le_succ ih))) p

private theorem coefficient_remove_self (e : Exponents) (p : MonomialSum) :
    Eq (coefficient e (remove e p)) FiniteRatio.zero :=
  MonomialSum.rec (motive := fun p => Eq (coefficient e (remove e p)) FiniteRatio.zero) rfl
    (fun c f tail ih => by_same e f
      (fun h => (congrArg (coefficient e) (remove_hit h c tail)).trans ih)
      (fun h => (congrArg (coefficient e) (remove_miss h c tail)).trans
        ((coefficient_miss h c (remove e tail)).trans ih))) p

private theorem coefficient_remove_other {f e : Exponents} (other : Eq (same f e) .false)
    (p : MonomialSum) : Eq (coefficient f (remove e p)) (coefficient f p) :=
  MonomialSum.rec (motive := fun p => Eq (coefficient f (remove e p)) (coefficient f p)) rfl
    (fun c g tail ih => by_same e g
      (fun h => (congrArg (coefficient f) (remove_hit h c tail)).trans
        (ih.trans (coefficient_miss ((congrArg (same f) (same_eq h)).symm.trans other)
          c tail).symm))
      (fun h => (congrArg (coefficient f) (remove_miss h c tail)).trans
        (congrArg (fun v => Bool.rec (motive := fun _ => FiniteRatio) v (c.add v) (same f g))
          ih))) p

private theorem expectation_remove (e : Exponents) (p : MonomialSum) :
    Equivalent p.expectation
      (((coefficient e p).mul (monomialMoment e)).add (remove e p).expectation) :=
  let law := rationalRingLaws
  let m := monomialMoment e
  MonomialSum.rec (motive := fun p => Equivalent p.expectation
      (((coefficient e p).mul m).add (remove e p).expectation))
    (law.symm (law.trans (law.add_zero (FiniteRatio.zero.mul m)) (law.zero_mul m)))
    (fun c f tail ih =>
      let k := coefficient e tail
      let v := (remove e tail).expectation
      let x := monomialMoment f
      by_same e f
        (fun h =>
          have hx : Eq x m := (congrArg monomialMoment (same_eq h)).symm
          let vars := Variables.cons c (Variables.cons m (Variables.cons k (Variables.cons v
            (Variables.nil rationalRing))))
          Eq.subst (motive := fun w => Equivalent ((c.mul x).add tail.expectation) w)
            (Eq.map₂ (fun a (q : MonomialSum) => (FiniteRatio.mul a m).add q.expectation)
              (coefficient_hit h c tail) (remove_hit h c tail)).symm
            (law.trans (law.add_congr (law.mul_congr (law.refl c)
                (Eq.subst (motive := Equivalent x) hx (law.refl x))) ih)
              (Polynomial.prove rationalRing law vars
                ((e0.mul e1).add ((e2.mul e1).add e3)) (((e0.add e2).mul e1).add e3) rfl)))
        (fun h =>
          let vars := Variables.cons (c.mul x) (Variables.cons (k.mul m) (Variables.cons v
            (Variables.nil rationalRing)))
          Eq.subst (motive := fun w => Equivalent ((c.mul x).add tail.expectation) w)
            (Eq.map₂ (fun a (q : MonomialSum) => (FiniteRatio.mul a m).add q.expectation)
              (coefficient_miss h c tail) (remove_miss h c tail)).symm
            (law.trans (law.add_congr (law.refl (c.mul x)) ih)
              (Polynomial.prove rationalRing law vars
                (e0.add (e1.add e2)) (e1.add (e0.add e2)) rfl)))) p

private theorem expectation_zero (n : Nat) (p : MonomialSum) (bound : Nat.le (length p) n)
    (zero : ∀ e, Equivalent (coefficient e p) FiniteRatio.zero) :
    Equivalent p.expectation FiniteRatio.zero :=
  let law := rationalRingLaws
  let P (n : Nat) (p : MonomialSum) := Nat.le (length p) n →
    (∀ e, Equivalent (coefficient e p) FiniteRatio.zero) →
      Equivalent p.expectation FiniteRatio.zero
  Nat.rec (motive := fun n => ∀ p, P n p)
    (fun p => MonomialSum.rec (motive := P .zero) (fun _ _ => law.refl FiniteRatio.zero)
      (fun _ _ tail _ h _ => False.elim (Nat.not_succ_le_zero (length tail) h)) p)
    (fun n ih p => MonomialSum.rec (motive := P n.succ) (fun _ _ => law.refl FiniteRatio.zero)
      (fun c e tail _ h zero =>
        let whole := MonomialSum.cons c e tail
        have rest : Equivalent (remove e whole).expectation FiniteRatio.zero :=
          ih (remove e whole)
            (Eq.subst (motive := fun q => Nat.le (length q) n)
              (remove_hit (same_refl e) c tail).symm
              (Nat.le_trans (length_remove e tail) (Nat.le_of_succ_le_succ h)))
            (fun f => by_same f e
              (fun k => Eq.subst (motive := fun g => Equivalent (coefficient f (remove g whole))
                  FiniteRatio.zero) (same_eq k)
                (Eq.subst (motive := fun x => Equivalent x FiniteRatio.zero)
                  (coefficient_remove_self f whole).symm (law.refl FiniteRatio.zero)))
              (fun k => Eq.subst (motive := fun x => Equivalent x FiniteRatio.zero)
                (coefficient_remove_other k whole).symm (zero f)))
        law.trans (expectation_remove e whole)
          (law.trans (law.add_congr (law.trans (law.mul_congr (zero e)
            (law.refl (monomialMoment e))) (law.zero_mul (monomialMoment e))) rest)
              (law.add_zero FiniteRatio.zero))) p) n p bound zero

private def scale (k : FiniteRatio) (p : MonomialSum) : MonomialSum :=
  MonomialSum.rec .nil (fun c e _ v => .cons (k.mul c) e v) p

private theorem expectation_scale (k : FiniteRatio) (p : MonomialSum) :
    Equivalent (scale k p).expectation (k.mul p.expectation) :=
  let law := rationalRingLaws
  MonomialSum.rec (motive := fun p => Equivalent (scale k p).expectation (k.mul p.expectation))
    (law.symm (law.mul_zero k))
    (fun c e tail ih =>
      let m := monomialMoment e
      law.trans (law.add_congr (law.mul_assoc k c m) ih)
        (law.symm (law.mul_add k (c.mul m) tail.expectation))) p

private theorem coefficient_scale (k : FiniteRatio) (e : Exponents) (p : MonomialSum) :
    Equivalent (coefficient e (scale k p)) (k.mul (coefficient e p)) :=
  let law := rationalRingLaws
  MonomialSum.rec (motive := fun p =>
      Equivalent (coefficient e (scale k p)) (k.mul (coefficient e p)))
    (law.symm (law.mul_zero k))
    (fun c f tail ih => by_same e f
      (fun h => Eq.subst (motive := fun x => Equivalent x
          (k.mul (coefficient e (.cons c f tail)))) (coefficient_hit h (k.mul c) _).symm
        (Eq.subst (motive := fun x => Equivalent ((k.mul c).add (coefficient e (scale k tail)))
            (k.mul x)) (coefficient_hit h c tail).symm
          (law.trans (law.add_congr (law.refl (k.mul c)) ih)
            (law.symm (law.mul_add k c (coefficient e tail))))))
      (fun h => Eq.subst (motive := fun x => Equivalent x
          (k.mul (coefficient e (.cons c f tail)))) (coefficient_miss h (k.mul c) _).symm
        (Eq.subst (motive := fun x => Equivalent (coefficient e (scale k tail)) (k.mul x))
          (coefficient_miss h c tail).symm ih))) p

/-- The coefficients of a sum of two finite sums are the sums of their coefficients. -/
theorem coefficient_append (e : Exponents) (p q : MonomialSum) :
    Equivalent (coefficient e (p.append q)) ((coefficient e p).add (coefficient e q)) :=
  let law := rationalRingLaws
  let y := coefficient e q
  MonomialSum.rec (motive := fun p =>
      Equivalent (coefficient e (p.append q)) ((coefficient e p).add y))
    (law.symm (law.zero_add y))
    (fun c f tail ih => by_same e f
      (fun h => Eq.subst (motive := fun x => Equivalent x
          ((coefficient e (.cons c f tail)).add y)) (coefficient_hit h c _).symm
        (Eq.subst (motive := fun x => Equivalent (c.add (coefficient e (tail.append q)))
            (FiniteRatio.add x y)) (coefficient_hit h c tail).symm
          (law.trans (law.add_congr (law.refl c) ih)
            (law.symm (law.add_assoc c (coefficient e tail) y)))))
      (fun h => Eq.subst (motive := fun x => Equivalent x
          ((coefficient e (.cons c f tail)).add y)) (coefficient_miss h c _).symm
        (Eq.subst (motive := fun x => Equivalent (coefficient e (tail.append q))
          (FiniteRatio.add x y)) (coefficient_miss h c tail).symm ih))) p

/-- Finite sums with the same coefficients have the same value under the moment functional. -/
theorem expectation_congr {p q : MonomialSum}
    (h : ∀ e, Equivalent (coefficient e p) (coefficient e q)) :
    Equivalent p.expectation q.expectation :=
  let law := rationalRingLaws
  let k := FiniteRatio.one.neg
  let t := p.append (scale k q)
  have minus (x : FiniteRatio) : Equivalent (k.mul x) x.neg :=
    law.trans (law.neg_mul FiniteRatio.one x) (law.neg_congr (law.one_mul x))
  have zero : Equivalent t.expectation FiniteRatio.zero :=
    expectation_zero (length t) t (Nat.le_refl (length t)) (fun e =>
      law.trans (coefficient_append e p (scale k q))
        (law.trans (law.add_congr (h e)
            (law.trans (coefficient_scale k e q) (minus (coefficient e q))))
          (law.add_neg (coefficient e q))))
  have gap : Equivalent (p.expectation.sub q.expectation) FiniteRatio.zero :=
    law.trans (law.symm (law.trans (expectation_append p (scale k q))
      (law.add_congr (law.refl p.expectation)
        (law.trans (expectation_scale k q) (minus q.expectation))))) zero
  law.trans (law.symm (FiniteRatio.sub_add_cancel p.expectation q.expectation))
    (law.trans (law.add_congr gap (law.refl q.expectation)) (law.zero_add q.expectation))

/-- If two finite sums agree after multiplication by powers of `w² + x² + y² + z²`, their values
under the moment functional agree. -/
theorem expectation_spherical {p q : MonomialSum} (m n : Nat)
    (h : ∀ e, Equivalent (coefficient e (p.mulNormSqPow m)) (coefficient e (q.mulNormSqPow n))) :
    Equivalent p.expectation q.expectation :=
  let law := rationalRingLaws
  law.trans (law.symm (expectation_mulNormSqPow p m))
    (law.trans (expectation_congr h) (expectation_mulNormSqPow q n))

end MonomialSum
end Omega.Harmonic.PiFreeHaar
