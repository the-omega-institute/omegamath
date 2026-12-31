/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.CompositeReflection

/-!
Omega original. AXIOM-Ω §8, Theorem comp (ii), algebraic generation.
The last bit selects 1 or i. There is a phase edge even for the empty
tensor. The interpretation by one free tensor factor requires N positive.
-/

noncomputable section
@[expose] public section

namespace Omega.Composite
open Polynomial

variable {n : Nat} {A : Type} {rel : A → A → Prop}

def count (i j : Bool) (d : Nat) : Nat :=
  Bool.rec (motive := fun _ => Nat) (Bool.rec d d.succ j) (Bool.rec d.succ d j) i

def hamming : {n : Nat} → Basis n → Basis n → Nat :=
  @Nat.rec (fun k => Basis k → Basis k → Nat)
    (fun a b => count a b .zero)
    (fun _ d a b => count (head a) (head b) (d (tail a) (tail b)))

private theorem count_same (i : Bool) (d : Nat) : Eq (count i i d) d :=
  Bool.rec (motive := fun j => Eq (count j j d) d) rfl rfl i

private theorem bit_cases (i j : Bool) :
    Or (Eq i j) (∀ d, Eq (count i j d) d.succ) :=
  let P := fun a b => Or (Eq a b) (∀ d, Eq (count a b d) d.succ)
  Bool.rec (motive := fun a => P a j)
    (Bool.rec (motive := P .false) (.inl rfl) (.inr (fun _ => rfl)) j)
    (Bool.rec (motive := P .true) (.inr (fun _ => rfl)) (.inl rfl) j) i

theorem hamming_self (a : Basis n) : Eq (hamming a a) Nat.zero :=
  Nat.rec (motive := fun k => ∀ b : Basis k, Eq (hamming b b) Nat.zero)
    (fun b => count_same b .zero)
    (fun _ ih b => (count_same (head b) _).trans (ih (tail b))) n a

private theorem same_count {i j : Bool} (h : Eq i j) (d : Nat) : Eq (count i j d) d :=
  (congrArg (fun b => count i b d) h.symm).trans (count_same i d)

private theorem same_word {a b : Basis n.succ} (h : Eq (head a) (head b))
    (t : Eq (tail a) (tail b)) : Eq a b :=
  (congrArg (fun j => cons j (tail a)) h).trans (congrArg (cons (head b)) t)

private theorem positive_ne_zero (d : Nat) : Not (Eq d.succ Nat.zero) :=
  fun h => Eq.subst (motive := fun k => Nat.rec (motive := fun _ => Prop) False (fun _ _ => True) k)
    h True.intro

theorem eq_of_hamming_zero (a b : Basis n) (h : Eq (hamming a b) Nat.zero) : Eq a b :=
  Nat.rec (motive := fun k => ∀ x y : Basis k, Eq (hamming x y) Nat.zero → Eq x y)
    (fun x y e => (bit_cases x y).elim (fun p => p)
      (fun p => False.elim (positive_ne_zero _ ((p .zero).symm.trans e))))
    (fun _ ih x y e => (bit_cases (head x) (head y)).elim
      (fun p => same_word p (ih _ _ ((same_count p _).symm.trans e)))
      (fun p => False.elim (positive_ne_zero _ ((p (hamming (tail x) (tail y))).symm.trans e))))
    n a b h

/-- Flip the first differing bit. No search or choice of a path is required. -/
private theorem shorten (a b : Basis n) (ne : Not (Eq a b)) :
    Exists (fun c => And (Eq (hamming a c) Nat.zero.succ)
      (Eq (hamming a b) (hamming c b).succ)) :=
  Nat.rec (motive := fun k => ∀ x y : Basis k, Not (Eq x y) →
      Exists (fun z => And (Eq (hamming x z) Nat.zero.succ)
        (Eq (hamming x y) (hamming z y).succ)))
    (fun x y h => (bit_cases x y).elim (fun e => False.elim (h e))
      (fun p => ⟨y, p .zero, (p .zero).trans (congrArg Nat.succ (hamming_self y).symm)⟩))
    (fun _ ih x y h => (bit_cases (head x) (head y)).elim
      (fun p => (ih (tail x) (tail y) (fun t => h (same_word p t))).elim fun z hz =>
        ⟨cons (head x) z, (count_same (head x) _).trans hz.left,
          (same_count p _).trans (hz.right.trans (congrArg Nat.succ (same_count p _).symm))⟩)
      (fun p => ⟨cons (head y) (tail x),
        (p _).trans (congrArg Nat.succ (hamming_self (tail x))),
        (p _).trans (congrArg Nat.succ (count_same (head y) _).symm)⟩)) n a b ne

/-- Forget the shared phase when fixing all other tensor factors. -/
def realPartIndex : {n : Nat} → Basis n → Basis n :=
  @Nat.rec (fun k => Basis k → Basis k) (fun _ => Bool.false)
    (fun _ f x => cons (head x) (f (tail x)))

/-- Membership in a common coordinate E_k. Either the first qubit is free
(and all remaining sites agree), or the first qubit is fixed and we recurse.
In both cases the phase is free, since i can be placed in the chosen factor. -/
def CommonFactor : {n : Nat} → Basis n → Basis n → Prop :=
  @Nat.rec (fun k => Basis k → Basis k → Prop) (fun _ _ => False)
    (fun _ localPair x y =>
      Or (Eq (realPartIndex (tail x)) (realPartIndex (tail y)))
        (And (Eq (head x) (head y)) (localPair (tail x) (tail y))))

theorem local_edge (a b : Basis n.succ) (h : Eq (hamming a b) Nat.zero.succ) :
    CommonFactor a b :=
  Nat.rec (motive := fun k => ∀ x y : Basis k.succ, Eq (hamming x y) Nat.zero.succ → CommonFactor x y)
    (fun _ _ _ => Or.inl rfl)
    (fun _ ih x y e => (bit_cases (head x) (head y)).elim
      (fun p => Or.inr ⟨p, ih _ _ ((same_count p _).symm.trans e)⟩)
      (fun p => Or.inl (congrArg realPartIndex (eq_of_hamming_zero _ _
        (Nat.succ.inj ((p (hamming (tail x) (tail y))).symm.trans e)))))) n a b h

variable (r : CommRingOps A rel)

theorem basis_self (a : Basis n) : Eq (basis r a a) r.one :=
  have same := fun (i : Bool) (s : A) =>
    Bool.rec (motive := fun j => Eq (gate r j j s) s) rfl rfl i
  Nat.rec (motive := fun k => ∀ b : Basis k, Eq (basis r b b) r.one)
    (fun b => same b r.one)
    (fun _ ih b => (same (head b) _).trans (ih (tail b))) n a

theorem basis_other (a b : Basis n) (h : Not (Eq a b)) : Eq (basis r a b) r.zero :=
  have step : ∀ (i j : Bool) (s : A), (Eq i j → Eq s r.zero) → Eq (gate r i j s) r.zero :=
    fun i j s =>
      let P := fun u v => (Eq u v → Eq s r.zero) → Eq (gate r u v s) r.zero
      Bool.rec (motive := fun u => P u j)
        (Bool.rec (motive := P .false) (fun k => k rfl) (fun _ => rfl) j)
        (Bool.rec (motive := P .true) (fun _ => rfl) (fun k => k rfl) j) i
  Nat.rec (motive := fun k => ∀ x y : Basis k, Not (Eq x y) → Eq (basis r x y) r.zero)
    (fun x y ne => step x y _ (fun e => False.elim (ne e)))
    (fun _ ih x y ne => step (head x) (head y) _
      (fun e => ih _ _ (fun t => ne (same_word e t)))) n a b h


abbrev Operator (n : Nat) (A : Type) := Vec n A → Vec n A

def E (a b : Basis n) : Operator n A :=
  fun v => diff r (scale r (v b) (basis r a)) (scale r (v a) (basis r b))

def commutator (X Y : Operator n A) : Operator n A := fun v => diff r (X (Y v)) (Y (X v))

def OpEquiv (X Y : Operator n A) := ∀ v, Equiv r (X v) (Y v)

/-- The least bracket-closed family modulo pointwise ring equivalence,
presented by its universal property. -/
def Generated (seed : Basis n → Basis n → Prop) (Z : Operator n A) : Prop :=
  ∀ L : Operator n A → Prop, (∀ a b, seed a b → L (E r a b)) →
    (∀ X Y, L X → L Y → L (commutator r X Y)) →
    (∀ X Y, OpEquiv r X Y → L X → L Y) → L Z

variable {r} (law : r.Laws)
include law

theorem E_reverse (a b : Basis n) :
    OpEquiv r (E r a b) (fun v i => r.neg (E r b a v i)) :=
  fun v i => prove r law (.cons (r.mul (v b) (basis r a i))
    (.cons (r.mul (v a) (basis r b i)) (.nil r))) (e0.sub e1) (e1.sub e0).neg rfl

theorem E_diag (a : Basis n) : OpEquiv r (E r a a) (fun _ _ => r.zero) :=
  fun _ _ => law.add_neg _

private theorem pairing_E (a b : Basis n) (u v : Vec n A) :
    r.eqv (dot r u (E r a b v)) (r.sub (r.mul (v b) (u a)) (r.mul (v a) (u b))) :=
  have coeff := fun i => law.trans (dot_comm law u (basis r i)) (dot_basis law i u)
  law.trans (dot_linear law u (basis r a) (basis r b) (v b) (v a))
    (law.sub_congr (law.mul_congr (law.refl _) (coeff a)) (law.mul_congr (law.refl _) (coeff b)))

theorem E_skew (a b : Basis n) (u v : Vec n A) :
    r.eqv (dot r u (E r a b v)) (r.neg (dot r (E r a b u) v)) :=
  law.trans (pairing_E law a b u v)
    (law.trans (prove r law (.cons (u a) (.cons (u b) (.cons (v a) (.cons (v b) (.nil r)))))
      ((e3.mul e0).sub (e2.mul e1)) ((e1.mul e2).sub (e0.mul e3)).neg rfl)
      (law.neg_congr (law.trans (law.symm (pairing_E law a b v u)) (dot_comm law v _))))

private theorem at_self (a : Basis n) (s : A) : r.eqv (r.mul s (basis r a a)) s :=
  Eq.subst (motive := fun t => r.eqv (r.mul s t) s) (basis_self r a).symm (law.mul_one s)

private theorem at_other {a b : Basis n} (h : Not (Eq a b)) (s : A) :
    r.eqv (r.mul s (basis r a b)) r.zero :=
  Eq.subst (motive := fun t => r.eqv (r.mul s t) r.zero) (basis_other r a b h).symm (law.mul_zero s)

/-- With E(a,b)b = a, the ordered bracket has the positive sign. -/
theorem commutator_E (a b c : Basis n) (ab : Not (Eq a b)) (bc : Not (Eq b c))
    (ac : Not (Eq a c)) : OpEquiv r (commutator r (E r a b) (E r b c)) (E r a c) :=
  fun v i =>
    have flip := fun {p q : Basis n} (ne : Not (Eq p q)) (h : Eq q p) => ne h.symm
    have first := law.sub_congr (at_self law b (v c)) (at_other law (flip bc) (v b))
    have away := law.sub_congr (at_other law (flip ab) (v c)) (at_other law (flip ac) (v b))
    have other := law.sub_congr (at_other law ac (v b)) (at_other law bc (v a))
    have last := law.sub_congr (at_other law ab (v b)) (at_self law b (v a))
    have times := fun {s t : A} (h : r.eqv s t) (d : Basis n) =>
      law.mul_congr h (law.refl (basis r d i))
    law.trans (law.sub_congr (law.sub_congr (times first a) (times away b))
      (law.sub_congr (times other b) (times last c)))
      (prove r law (.cons (v a) (.cons (v c) (.cons (basis r a i)
        (.cons (basis r b i) (.cons (basis r c i) (.nil r))))))
        ((((e1.sub .zero).mul e2).sub ((Expr.zero.sub .zero).mul e3)).sub
          (((Expr.zero.sub .zero).mul e3).sub ((Expr.zero.sub e0).mul e4)))
        ((e1.mul e2).sub (e0.mul e4)) rfl)

omit law in
private theorem distinct {a b : Basis n} {d : Nat} (h : Eq (hamming a b) d.succ) :
    Not (Eq a b) :=
  fun e => positive_ne_zero d (h.symm.trans
    ((congrArg (hamming a) e.symm).trans (hamming_self a)))

/-- Induction on the positive Hamming distance. Each step brackets a single
edge with the generator along a path shorter by one. -/
theorem generate_all (a b : Basis n) (ne : Not (Eq a b)) :
    Generated r (fun x y => Eq (hamming x y) Nat.zero.succ) (E r a b) :=
  fun L edge bracket congr =>
    have build : ∀ d : Nat, ∀ x : Basis n, Eq (hamming x b) d.succ → L (E r x b) :=
      Nat.rec (motive := fun d => ∀ x : Basis n, Eq (hamming x b) d.succ → L (E r x b))
        (fun x h => edge x b h)
        (fun d ih x h => (shorten x b (distinct h)).elim fun y p =>
          have hy : Eq (hamming y b) d.succ := Nat.succ.inj (p.right.symm.trans h)
          congr _ _ (commutator_E law x y b (distinct p.left) (distinct hy) (distinct h))
            (bracket _ _ (edge x y p.left) (ih y hy)))
    (shorten a b ne).elim fun _ p => build _ a p.right

theorem generate_local (a b : Basis n.succ) (ne : Not (Eq a b)) :
    Generated r CommonFactor (E r a b) :=
  fun L localPair => generate_all law a b ne L (fun x y h => localPair x y (local_edge x y h))

end Omega.Composite
