/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import all OmegaInit.Prelude
public import OmegaMath.Algebra.Jet2
public import OmegaMath.Algebra.Semiring.OrderTwo

/-!
Omega original.

Over a commutative ring the jets of order two are the second-order jets `RingJet2`: keeping the
coefficients of the degrees zero, one and two respects equality, sums, products, constants and
the increment, and every second-order jet arises. The composition formula of second-order jets is
the order two case of jet substitution.
-/

noncomputable section

@[expose] public section

namespace Omega

namespace SemiringJet

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- The coefficients of the degrees zero, one and two, as a second-order jet. -/
def truncate (a : Nat → A) : RingJet2 A :=
  ⟨a Nat.zero, a Nat.zero.succ, a Nat.zero.succ.succ⟩

/-- Every second-order jet is the truncation of a sequence of coefficients. -/
theorem exists_truncate_eq (r : CommRingOps A rel) (a : RingJet2 A) :
    Exists fun b : Nat → A => Eq (truncate b) a :=
  Exists.intro (CoeffList.coeff r.toCommSemiringOps
    (List.cons a.j0 (List.cons a.j1 (List.cons a.j2 List.nil)))) rfl

/-- Jets of order two are equal exactly when their truncations are equal second-order jets. -/
theorem truncate_equivalent_iff (a b : Nat → A) :
    Iff ((jets r.toCommSemiringOps Nat.zero.succ.succ).eqv a b)
      (RingJet2.Equivalent r (truncate a) (truncate b)) :=
  Iff.intro
    (fun h => And.intro (h Nat.zero (Nat.zero_le Nat.zero.succ.succ))
      (And.intro (h Nat.zero.succ (Nat.le.step (Nat.le_refl Nat.zero.succ)))
        (h Nat.zero.succ.succ (Nat.le_refl Nat.zero.succ.succ))))
    (fun h k => Nat.rec
      (motive := fun k => Nat.le k Nat.zero.succ.succ → rel (a k) (b k)) (fun _ => h.left)
      (fun k _ => Nat.rec
        (motive := fun k => Nat.le k.succ Nat.zero.succ.succ → rel (a k.succ) (b k.succ))
        (fun _ => h.right.left)
        (fun k _ => Nat.rec
          (motive := fun k => Nat.le k.succ.succ Nat.zero.succ.succ →
            rel (a k.succ.succ) (b k.succ.succ))
          (fun _ => h.right.right)
          (fun k _ hk => False.elim (Nat.not_succ_le_zero k
            (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hk)))) k) k) k)

/-- Truncation preserves constants. -/
theorem truncate_const (c : A) :
    Eq (truncate (const r.toCommSemiringOps c)) (RingJet2.const r c) := rfl

/-- The truncation of the increment is the increment of second-order jets. -/
theorem truncate_eta : Eq (truncate (eta r.toCommSemiringOps)) (RingJet2.eta r) := rfl

/-- Truncation preserves sums. -/
theorem truncate_add (a b : Nat → A) :
    Eq (truncate (add r.toCommSemiringOps a b)) (RingJet2.add r (truncate a) (truncate b)) := rfl

variable {r} (law : r.Laws)
include law

/-- Truncation preserves products. -/
theorem truncate_mul (a b : Nat → A) :
    RingJet2.Equivalent r (truncate (mul r.toCommSemiringOps a b))
      (RingJet2.mul r (truncate a) (truncate b)) :=
  And.intro (law.refl (r.mul (a Nat.zero) (b Nat.zero)))
    (And.intro
      (law.refl (r.add (r.mul (a Nat.zero) (b Nat.zero.succ))
        (r.mul (a Nat.zero.succ) (b Nat.zero))))
      (law.symm (law.add_assoc (r.mul (a Nat.zero) (b Nat.zero.succ.succ))
        (r.mul (a Nat.zero.succ) (b Nat.zero.succ))
        (r.mul (a Nat.zero.succ.succ) (b Nat.zero)))))

end SemiringJet

namespace RingJet2

variable {A : Type} {rel : A → A → Prop} (r : CommRingOps A rel)

/-- Substitution of `f` for the increment of `g`: the jet `g₀ + g₁ f + g₂ f²`. -/
def compose (g f : RingJet2 A) : RingJet2 A :=
  add r (add r (const r g.j0) (mul r (const r g.j1) f)) (mul r (const r g.j2) (mul r f f))

/-- The polynomial `g₀ + g₁ X + g₂ X²` with the coefficients of a second-order jet. -/
def toList (g : RingJet2 A) : List A :=
  List.cons g.j0 (List.cons g.j1 (List.cons g.j2 List.nil))

variable {r} (law : r.Laws)
include law

/-- Substituting a jet into the polynomial `g₀ + g₁ X + g₂ X²` and truncating at order two
composes the two second-order jets. -/
theorem truncate_aeval_toList (g : RingJet2 A) (d : Nat → A) :
    let R := r.toCommSemiringOps
    Equivalent r
      (SemiringJet.truncate (CoeffList.aeval (SemiringJet.jets R Nat.zero.succ.succ)
        (SemiringJet.const R) (toList g) d))
      (compose r g (SemiringJet.truncate d)) :=
  let R := r.toCommSemiringOps
  let J := SemiringJet.jets R Nat.zero.succ.succ
  let l := ringLaws law
  let f := SemiringJet.truncate d
  let c := const r
  have step (a : A) (t : Nat → A) {u : RingJet2 A}
      (h : Equivalent r (SemiringJet.truncate t) u) :
      Equivalent r (SemiringJet.truncate (J.add (SemiringJet.const R a) (J.mul d t)))
        (add r (c a) (mul r f u)) :=
    l.add_congr (l.refl (c a))
      (l.trans (SemiringJet.truncate_mul law d t) (l.mul_congr (l.refl f) h))
  have nested := step g.j0 _ (step g.j1 _ (step g.j2 _ (l.refl (SemiringJet.truncate J.zero))))
  have last : Equivalent r (add r (c g.j2) (mul r f (SemiringJet.truncate J.zero))) (c g.j2) :=
    l.trans (l.add_congr (l.refl (c g.j2)) (l.mul_zero f)) (l.add_zero (c g.j2))
  have open_brackets : Equivalent r (mul r f (add r (c g.j1) (mul r f (c g.j2))))
      (add r (mul r (c g.j1) f) (mul r (c g.j2) (mul r f f))) :=
    l.trans (l.mul_add f (c g.j1) (mul r f (c g.j2)))
      (l.add_congr (l.mul_comm f (c g.j1))
        (l.trans (l.symm (l.mul_assoc f f (c g.j2))) (l.mul_comm (mul r f f) (c g.j2))))
  l.trans nested
    (l.trans
      (l.add_congr (l.refl (c g.j0)) (l.trans
        (l.mul_congr (l.refl f) (l.add_congr (l.refl (c g.j1)) (l.mul_congr (l.refl f) last)))
        open_brackets))
      (l.symm (l.add_assoc (c g.j0) (mul r (c g.j1) f) (mul r (c g.j2) (mul r f f)))))

/-- When the inner jet has no constant coefficient, the composite has the coefficients `g₀`,
`g₁ f₁` and `g₁ f₂ + g₂ f₁²`. This is the order two case of jet substitution, applied to the
polynomial `g₀ + g₁ X + g₂ X²` at zero. -/
theorem compose_zero_shift (g : RingJet2 A) {f : RingJet2 A} (hf : r.eqv f.j0 r.zero) :
    Equivalent r (compose r g f)
      ⟨g.j0, r.mul g.j1 f.j1, r.add (r.mul g.j1 f.j2) (r.mul g.j2 (r.mul f.j1 f.j1))⟩ :=
  let R := r.toCommSemiringOps
  let lawR : R.Laws := law.toCommSemiringLaws
  let two := Nat.zero.succ.succ
  let J := SemiringJet.jets R two
  let l := ringLaws law
  let p := toList g
  let d := CoeffList.coeff R (toList f)
  let hR : R.IsHom R (fun a => a) := R.isHom_id lawR
  have at_zero (k : Nat) :
      r.eqv (CoeffList.eval R (CoeffList.hasse R k p) r.zero) (CoeffList.coeff R p k) :=
    law.trans (law.symm (CoeffList.coeff_taylor lawR lawR hR R.zero p k))
      (law.trans
        (law.symm (SemiringJet.aeval_increment lawR k
          (CoeffList.taylor R (fun a => a) R.zero p) k (Nat.le_refl k)))
        (law.trans
          (CoeffList.aeval_taylor (f := fun a => a) (SemiringJet.jetsLaws lawR k)
            (SemiringJet.const_isHom lawR k) R.zero p (SemiringJet.eta R) k (Nat.le_refl k))
          (law.trans
            (CoeffList.aeval_congr lawR (SemiringJet.jetsLaws lawR k)
              (SemiringJet.const_isHom lawR k) (fun i => law.refl (CoeffList.coeff R p i))
              ((SemiringJet.jetsLaws lawR k).zero_add (SemiringJet.eta R)) k (Nat.le_refl k))
            (SemiringJet.aeval_increment lawR k p k (Nat.le_refl k)))))
  have read := SemiringJet.aeval_jet_order_two lawR p r.zero (d := d) hf
  have start : Equivalent r (compose r g f) (SemiringJet.truncate
      (CoeffList.aeval J (SemiringJet.const R) p (J.add (SemiringJet.const R r.zero) d))) :=
    l.trans (l.symm (truncate_aeval_toList law g d))
      ((SemiringJet.truncate_equivalent_iff r _ _).mp
        (CoeffList.aeval_congr lawR (SemiringJet.jetsLaws lawR two)
          (SemiringJet.const_isHom lawR two) (fun i => law.refl (CoeffList.coeff R p i))
          ((SemiringJet.jetsLaws lawR two).symm ((SemiringJet.jetsLaws lawR two).zero_add d))))
  l.trans start
    (And.intro
      (law.trans read.left (law.trans
        (law.symm (CoeffList.aeval_congr lawR lawR hR (CoeffList.hasse_zero lawR p)
          (law.refl r.zero)))
        (at_zero Nat.zero)))
      (And.intro
        (law.trans read.right.left
          (law.mul_congr (at_zero Nat.zero.succ) (law.refl f.j1)))
        (law.trans read.right.right
          (law.add_congr (law.mul_congr (at_zero Nat.zero.succ) (law.refl f.j2))
            (law.mul_congr (at_zero two) (law.refl (r.mul f.j1 f.j1)))))))

/-- Substituting `x + d` into a polynomial, truncated at order two, composes the truncation of
its value at `x + η` with the truncation of `d`, when `d` has no constant coefficient. -/
theorem truncate_aeval_jet (p : List A) (x : A) {d : Nat → A}
    (hd : r.eqv (d Nat.zero) r.zero) :
    let R := r.toCommSemiringOps
    let J := SemiringJet.jets R Nat.zero.succ.succ
    let substitute := fun e => SemiringJet.truncate
      (CoeffList.aeval J (SemiringJet.const R) p (J.add (SemiringJet.const R x) e))
    Equivalent r (substitute d)
      (compose r (substitute (SemiringJet.eta R)) (SemiringJet.truncate d)) :=
  let R := r.toCommSemiringOps
  let lawR : R.Laws := law.toCommSemiringLaws
  let two := Nat.zero.succ.succ
  let J := SemiringJet.jets R two
  let l := ringLaws law
  have read := SemiringJet.aeval_jet_order_two lawR p x hd
  have outer := SemiringJet.aeval_add_increment lawR two p x
  have first := law.symm (outer Nat.zero.succ (Nat.le.step (Nat.le_refl Nat.zero.succ)))
  have second := law.symm (outer two (Nat.le_refl two))
  let g := SemiringJet.truncate
    (CoeffList.aeval J (SemiringJet.const R) p (J.add (SemiringJet.const R x) (SemiringJet.eta R)))
  let f := SemiringJet.truncate d
  l.trans (b := ⟨g.j0, r.mul g.j1 f.j1, r.add (r.mul g.j1 f.j2) (r.mul g.j2 (r.mul f.j1 f.j1))⟩)
    (And.intro
      (law.trans read.left (law.symm (law.trans (outer Nat.zero (Nat.zero_le two))
        (CoeffList.aeval_congr lawR lawR (R.isHom_id lawR) (CoeffList.hasse_zero lawR p)
          (law.refl x)))))
      (And.intro
        (law.trans read.right.left
          (law.mul_congr first (law.refl (d Nat.zero.succ))))
        (law.trans read.right.right
          (law.add_congr (law.mul_congr first (law.refl (d two)))
            (law.mul_congr second
              (law.refl (r.mul (d Nat.zero.succ) (d Nat.zero.succ))))))))
    (l.symm (compose_zero_shift law g (f := f) hd))

end RingJet2
end Omega
