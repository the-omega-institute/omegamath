/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.TripleIncidence
public import OmegaMath.Data.Int
public import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Bool

/-!
Omega original.

Integer Walsh expansion for not-all-equal assignments. Each clause contributes either
no incidences or the two incidences opposite a chosen position. Summing the characters
over all spins cancels exactly the choices with an odd vertex. Incidences are counted
with multiplicity, so the formula also covers repeated endpoints and empty systems.
-/

noncomputable section

@[expose] public section

namespace Omega.CycleDuality

open ClosedWord NotAllEqual TripleIncidence

variable {n m : Nat}

/-- The character of the additive group of the two-element field. -/
def sign (a : F2) : Int := F2.rec Int.one Int.one.neg a

/-- The character takes sums to products. -/
theorem signAdd (a b : F2) : Eq (sign (a.add b)) ((sign a).mul (sign b)) :=
  F2.rec (F2.rec rfl rfl b) (F2.rec rfl rfl b) a

/-- Four times the indicator equals three minus the three pair characters. -/
theorem clause (a b c : F2) :
    Eq ((Int.ofNat 4).mul (Int.ofNat (weight ⟨a, b, c⟩)))
      ((((Int.ofNat 3).sub (sign (a.add b))).sub (sign (b.add c))).sub (sign (c.add a))) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- The monochromatic indicator contributes one to all four coefficients. -/
theorem monochrome (a b c : F2) :
    Eq ((Int.ofNat 4).mul (Int.ofNat (Nat.sub 1 (weight ⟨a, b, c⟩))))
      (((Int.one.add (sign (a.add b))).add (sign (b.add c))).add (sign (c.add a))) :=
  F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
    (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a

/-- Integer powers with the initial factor exposed at a successor. -/
def power (a : Int) (k : Nat) : Int := Nat.rec Int.one (fun _ v => a.mul v) k

/-- On natural bases the power is the cast of the natural power. -/
theorem power_ofNat (a k : Nat) : Eq (power (Int.ofNat a) k) (Int.ofNat (a.pow k)) :=
  Nat.rec (motive := fun k => Eq (power (Int.ofNat a) k) (Int.ofNat (a.pow k))) rfl
    (fun k ih => (congrArg (Int.ofNat a).mul ih).trans
      (congrArg Int.ofNat ((Nat.mul_comm a (a.pow k)).trans (Nat.pow_succ a k).symm))) k

/-- First position of a nonempty tuple. -/
def hd (n : Nat) : Fin n.succ := ⟨0, Nat.succ_le_succ (Nat.zero_le n)⟩

/-- Drop the first position. -/
def tail {A : Type} (x : Fin n.succ → A) (i : Fin n) : A := x i.succ

/-- Extend a tuple with a new first value. -/
def cons {A : Type} (a : A) (x : Fin n → A) (i : Fin n.succ) : A :=
  Nat.casesOn (motive := fun j => Nat.lt j n.succ → A) i.val (fun _ => a)
    (fun j h => x ⟨j, Nat.lt_of_succ_lt_succ h⟩) i.isLt

/-- Split a finite universal quantifier into its head and tail. -/
theorem allFin {p : Fin n.succ → Prop} (first : p (hd n))
    (rest : ∀ i : Fin n, p i.succ) (i : Fin n.succ) : p i :=
  Nat.casesOn (motive := fun j => ∀ h : Nat.lt j n.succ, p ⟨j, h⟩) i.val
    (fun _ => first) (fun j h => rest ⟨j, Nat.lt_of_succ_lt_succ h⟩) i.isLt

/-- One bit at each vertex. -/
abbrev Spin (n : Nat) := Fin n → F2

/-- A clause is empty or omits exactly one of its three positions. -/
abbrev Pick := Option Axis

/-- A choice of an even subset of incidences at each clause. -/
abbrev ClauseChoice (m : Nat) := Fin m → Pick

/-- Sum over the four possible choices at one clause. -/
def four (f : Pick → Int) : Int :=
  (((f .none).add (f (.some .first))).add (f (.some .second))).add (f (.some .third))

/-- Sum over the two independent choices at each of the vertices. -/
def spins (n : Nat) : (Spin n → Int) → Int :=
  Nat.rec (motive := fun j => (Spin j → Int) → Int) (fun f => f Fin.elim0)
    (fun _ s f => (s (fun x => f (cons .zero x))).add (s (fun x => f (cons .one x)))) n

/-- Sum over the four independent choices at each of the clauses. -/
def choices (m : Nat) : (ClauseChoice m → Int) → Int :=
  Nat.rec (motive := fun j => (ClauseChoice j → Int) → Int) (fun f => f Fin.elim0)
    (fun _ s f => four (fun a => s (fun x => f (cons a x)))) m

/-- Pointwise congruence for sums over spins. -/
theorem spins_congr (f g : Spin n → Int) (h : ∀ x, Eq (f x) (g x)) :
    Eq (spins n f) (spins n g) :=
  Nat.rec (motive := fun n => ∀ f g : Spin n → Int, (∀ x, Eq (f x) (g x)) →
      Eq (spins n f) (spins n g))
    (fun _ _ h => h _) (fun _ ih _ _ h =>
      Eq.map₂ Int.add (ih _ _ (fun x => h (cons .zero x)))
        (ih _ _ (fun x => h (cons .one x)))) n f g h

private theorem spins_add (f g : Spin n → Int) :
    Eq (spins n (fun x => (f x).add (g x))) ((spins n f).add (spins n g)) :=
  Nat.rec (motive := fun n => ∀ f g : Spin n → Int,
      Eq (spins n (fun x => (f x).add (g x))) ((spins n f).add (spins n g)))
    (fun _ _ => rfl) (fun _ ih f g =>
      (Eq.map₂ Int.add (ih (fun x => f (cons .zero x)) (fun x => g (cons .zero x)))
        (ih (fun x => f (cons .one x)) (fun x => g (cons .one x)))).trans
        (Int.add_add_add_comm _ _ _ _)) n f g

/-- Pull a constant out of a spin sum. -/
theorem spins_mul (c : Int) (f : Spin n → Int) :
    Eq (spins n (fun x => c.mul (f x))) (c.mul (spins n f)) :=
  Nat.rec (motive := fun n => ∀ f : Spin n → Int,
      Eq (spins n (fun x => c.mul (f x))) (c.mul (spins n f)))
    (fun _ => rfl) (fun _ ih f =>
      (Eq.map₂ Int.add (ih (fun x => f (cons .zero x)))
        (ih (fun x => f (cons .one x)))).trans (Int.mul_add _ _ _).symm) n f

/-- Congruence for a single clause sum. -/
theorem four_congr (f g : Pick → Int) (h : ∀ j, Eq (f j) (g j)) : Eq (four f) (four g) :=
  Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add (h .none) (h (.some .first)))
    (h (.some .second))) (h (.some .third))

/-- Pull a constant out of a single clause sum. -/
theorem four_mul (c : Int) (f : Pick → Int) :
    Eq (four (fun j => c.mul (f j))) (c.mul (four f)) :=
  (Eq.map₂ Int.add ((Eq.map₂ Int.add (Int.mul_add _ _ _).symm rfl).trans
    (Int.mul_add _ _ _).symm) rfl).trans (Int.mul_add _ _ _).symm

/-- Pointwise congruence for sums over choices. -/
theorem choices_congr (f g : ClauseChoice m → Int) (h : ∀ x, Eq (f x) (g x)) :
    Eq (choices m f) (choices m g) :=
  Nat.rec (motive := fun m => ∀ f g : ClauseChoice m → Int, (∀ C, Eq (f C) (g C)) →
      Eq (choices m f) (choices m g))
    (fun _ _ h => h _) (fun m ih f g h =>
      four_congr (fun j => choices m (fun C => f (cons j C)))
        (fun j => choices m (fun C => g (cons j C))) (fun j => ih _ _ (fun C => h (cons j C))))
    m f g h

/-- Pull a constant out of a choice sum. -/
theorem choices_mul (c : Int) (f : ClauseChoice m → Int) :
    Eq (choices m (fun C => c.mul (f C))) (c.mul (choices m f)) :=
  Nat.rec (motive := fun m => ∀ f : ClauseChoice m → Int,
      Eq (choices m (fun C => c.mul (f C))) (c.mul (choices m f)))
    (fun _ => rfl) (fun m ih f =>
      let g := fun j => choices m (fun C => f (cons j C))
      (four_congr _ (fun j => c.mul (g j)) (fun j => ih (fun C => f (cons j C)))).trans
        (four_mul c g)) m f

/-- Exchange spin and choice summation. -/
theorem interchange (f : Spin n → ClauseChoice m → Int) :
    Eq (spins n (fun x => choices m (f x))) (choices m (fun C => spins n (fun x => f x C))) :=
  Nat.rec (motive := fun m => ∀ f : Spin n → ClauseChoice m → Int,
      Eq (spins n (fun x => choices m (f x))) (choices m (fun C => spins n (fun x => f x C))))
    (fun _ => rfl) (fun m ih f =>
      let g := fun x j => choices m (fun C => f x (cons j C))
      have step : Eq (spins n (fun x => four (g x))) (four (fun j => spins n (fun x => g x j))) :=
        (spins_add _ _).trans (Eq.map₂ Int.add
          ((spins_add _ _).trans (Eq.map₂ Int.add (spins_add _ _) rfl)) rfl)
      step.trans (four_congr _ (fun j => choices m (fun C => spins n (fun x => f x (cons j C))))
        (fun j => ih (fun x C => f x (cons j C))))) m f

/-- Binary dot product on the vertex set. -/
def dot (n : Nat) : Spin n → Spin n → F2 :=
  Nat.rec (motive := fun j => Spin j → Spin j → F2) (fun _ _ => .zero)
    (fun j d a x => ((a (hd j)).mul (x (hd j))).add (d (tail a) (tail x))) n

/-- Test that every parity bit vanishes. -/
def even (n : Nat) : Spin n → Bool :=
  Nat.rec (motive := fun j => Spin j → Bool) (fun _ => .true)
    (fun j d a => Bool.and (F2.beq (a (hd j)) .zero) (d (tail a))) n

/-- Even parity at each index is equivalent to the zero vector. -/
theorem allEven (a : Spin n) : Iff (Eq (even n a) .true) (∀ i, Eq (a i) .zero) :=
  Nat.rec (motive := fun n => ∀ a : Spin n, Iff (Eq (even n a) .true) (∀ i, Eq (a i) .zero))
    (fun _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩)
    (fun n ih a => Bool.and_eq_true_iff.trans
      ⟨fun h => allFin (p := fun i => Eq (a i) .zero)
        ((F2.beq_eq_true_iff _ _).mp h.left) ((ih (tail a)).mp h.right),
       fun h => ⟨(F2.beq_eq_true_iff _ _).mpr (h (hd n)),
         (ih (tail a)).mpr (fun i => h i.succ)⟩⟩) n a

/-- Keep a term only when its parity test succeeds. -/
def keep (b : Bool) (x : Int) : Int := Bool.rec Int.zero x b

private theorem orthogonal (a : F2) (b : Bool) (t : Int) :
    Eq (((sign (a.mul .zero)).mul (keep b t)).add ((sign (a.mul .one)).mul (keep b t)))
      (keep (Bool.and (a.beq .zero) b) (Int.two.mul t)) :=
  F2.rec (Bool.rec rfl (Int.add_mul Int.one Int.one t).symm b)
    (Bool.rec rfl ((Int.add_mul Int.one Int.one.neg t).symm.trans (Int.zero_mul t)) b) a

/-- Walsh orthogonality. The trivial character sums to the number of spins. -/
theorem walsh (a : Spin n) :
    Eq (spins n (fun x => sign (dot n a x))) (keep (even n a) (power Int.two n)) :=
  Nat.rec (motive := fun n => ∀ a : Spin n,
      Eq (spins n (fun x => sign (dot n a x))) (keep (even n a) (power Int.two n)))
    (fun _ => rfl) (fun n ih a =>
      let g := fun x => sign (dot n (tail a) x)
      have step (b : F2) : Eq (spins n (fun x => sign (dot n.succ a (cons b x))))
          ((sign ((a (hd n)).mul b)).mul (keep (even n (tail a)) (power Int.two n))) :=
        (spins_congr _ (fun x => (sign ((a (hd n)).mul b)).mul (g x))
          (fun x => signAdd _ (dot n (tail a) x))).trans
          ((spins_mul _ g).trans (congrArg (sign ((a (hd n)).mul b)).mul (ih (tail a))))
      (Eq.map₂ Int.add (step .zero) (step .one)).trans (orthogonal _ _ _)) n a

/-- The zero mask pairs trivially with every spin. -/
theorem dot_zero (x : Spin n) : Eq (dot n (fun _ => .zero) x) .zero :=
  Nat.rec (motive := fun n => ∀ x : Spin n, Eq (dot n (fun _ => .zero) x) .zero)
    (fun _ => rfl) (fun _ ih x => ih (tail x)) n x

/-- A unit mask reads one spin. -/
theorem dot_delta (i : Fin n) (x : Spin n) : Eq (dot n (delta i) x) (x i) :=
  Nat.rec (motive := fun n => ∀ (i : Fin n) (x : Spin n), Eq (dot n (delta i) x) (x i))
    (fun i => Fin.elim0 i) (fun n ih =>
      allFin (p := fun i => ∀ x : Spin n.succ, Eq (dot n.succ (delta i) x) (x i))
        (fun x => (congrArg (x (hd n)).add (dot_zero (tail x))).trans (F2.add_zero _))
        (fun j x => ih j (tail x))) n i x

/-- Add parity vectors pointwise. -/
def join (a b : Spin n) : Spin n := fun i => (a i).add (b i)

/-- Binary dot product distributes over addition of masks. -/
theorem dot_join (a b x : Spin n) :
    Eq (dot n (join a b) x) ((dot n a x).add (dot n b x)) :=
  Nat.rec (motive := fun n => ∀ a b x : Spin n,
      Eq (dot n (join a b) x) ((dot n a x).add (dot n b x)))
    (fun _ _ _ => rfl) (fun n ih a b x =>
      (Eq.map₂ F2.add (F2.ringLaws.add_mul (a (hd n)) (b (hd n)) (x (hd n)))
        (ih (tail a) (tail b) (tail x))).trans (F2.ringLaws.add_add_add_comm _ _ _ _)) n a b x

/-- A single ordered clause. -/
abbrev Edge (n : Nat) := Axis → Fin n

/-- Add one hit at each selected endpoint. Repeated hits cancel modulo two. -/
def hits (e : Edge n) (j : Pick) : Spin n :=
  Option.rec (motive := fun _ => Spin n) (fun _ => .zero)
    (fun i => Axis.rec (motive := fun _ => Spin n)
      (join (delta (e .second)) (delta (e .third)))
      (join (delta (e .third)) (delta (e .first)))
      (join (delta (e .first)) (delta (e .second))) i) j

/-- Degree modulo two at every vertex of the selected incidence subgraph. -/
def degree (m : Nat) : System n m → ClauseChoice m → Spin n :=
  Nat.rec (motive := fun j => System n j → ClauseChoice j → Spin n)
    (fun _ _ _ => .zero)
    (fun j d E C => join (hits (E (hd j)) (C (hd j))) (d (tail E) (tail C))) m

/-- Clause degrees are even by construction. Test the remaining vertex degrees. -/
def evenDegree (E : System n m) (C : ClauseChoice m) : Bool := even n (degree m E C)

/-- The filter selects exactly the cycles. -/
theorem evenVertices (E : System n m) (C : ClauseChoice m) :
    Iff (Eq (evenDegree E C) .true) (∀ i, Eq (degree m E C i) .zero) := allEven _

/-- The constant coefficient is three and each pair coefficient is minus one. -/
def localWeight (j : Pick) : Int := Option.rec (Int.ofNat 3) (fun _ => Int.one.neg) j

/-- Coefficients after adding the monochromatic indicator. -/
def restored (j : Pick) : Int := Option.rec (Int.ofNat 4) (fun _ => Int.zero) j

/-- Restoring the missing triples cancels exactly the nonconstant coefficients. -/
theorem restoreLocal (j : Pick) : Eq ((localWeight j).add Int.one) (restored j) :=
  Option.rec rfl (fun _ => rfl) j

/-- Product of local coefficients. -/
def coefficient (w : Pick → Int) (m : Nat) : ClauseChoice m → Int :=
  Nat.rec (motive := fun j => ClauseChoice j → Int) (fun _ => Int.one)
    (fun j f C => (w (C (hd j))).mul (f (tail C))) m

/-- The number of clauses carrying a pair of incidences. -/
def count (m : Nat) : ClauseChoice m → Nat :=
  Nat.rec (motive := fun j => ClauseChoice j → Nat) (fun _ => 0)
    (fun j f C => Option.rec (f (tail C)) (fun _ => (f (tail C)).succ) (C (hd j))) m

/-- The number of selected pairs is bounded by the clause count. -/
theorem count_le (C : ClauseChoice m) : Nat.le (count m C) m :=
  Nat.rec (motive := fun m => ∀ C : ClauseChoice m, Nat.le (count m C) m)
    (fun _ => Nat.le_refl _) (fun m ih C =>
      let k := count m (tail C)
      Option.rec (motive := fun j : Pick => Nat.le
          (Option.rec (motive := fun _ => Nat) k (fun _ => k.succ) j) m.succ)
        (Nat.le.step (ih _)) (fun _ => Nat.succ_le_succ (ih _)) (C (hd m))) m C

/-- A choice of size k has coefficient (-1)^k times 3^(m-k). -/
def signedWeight (m k : Nat) : Int :=
  (power Int.one.neg k).mul (power (Int.ofNat 3) (m.sub k))

private theorem weight_step (j : Pick) (k : Nat) (h : Nat.le k m) :
    Eq ((localWeight j).mul (signedWeight m k))
      (signedWeight m.succ (Option.rec (motive := fun _ => Nat) k (fun _ => k.succ) j)) :=
  let a := power Int.one.neg k
  let b := power (Int.ofNat 3) (m.sub k)
  Option.rec (motive := fun j : Pick => Eq ((localWeight j).mul (signedWeight m k))
      (signedWeight m.succ (Option.rec (motive := fun _ => Nat) k (fun _ => k.succ) j)))
    ((Int.mul_assoc (Int.ofNat 3) a b).symm.trans
      ((congrArg (fun z => Int.mul z b) (Int.mul_comm _ _)).trans
        ((Int.mul_assoc a (Int.ofNat 3) b).trans
          (congrArg (fun l => a.mul (power (Int.ofNat 3) l)) (Nat.succ_sub h).symm))))
    (fun _ => (Int.mul_assoc Int.one.neg a b).symm.trans
      (congrArg (fun l => (Int.one.neg.mul a).mul (power (Int.ofNat 3) l))
        (Nat.succ_sub_succ m k).symm)) j

/-- Evaluating the product depends only on the number of selected pairs. -/
theorem coefficient_eq (C : ClauseChoice m) :
    Eq (coefficient localWeight m C) (signedWeight m (count m C)) :=
  Nat.rec (motive := fun m => ∀ C : ClauseChoice m,
      Eq (coefficient localWeight m C) (signedWeight m (count m C)))
    (fun _ => rfl) (fun m ih C =>
      (congrArg (localWeight (C (hd m))).mul (ih (tail C))).trans
        (weight_step _ _ (count_le (tail C)))) m C

/-- Every nonempty choice has zero coefficient after restoration. -/
theorem restoredZero (C : ClauseChoice m) (i : Fin m) (j : Axis) (h : Eq (C i) (.some j)) :
    Eq (coefficient restored m C) Int.zero :=
  Nat.rec (motive := fun m => ∀ (C : ClauseChoice m) (i : Fin m), Eq (C i) (.some j) →
      Eq (coefficient restored m C) Int.zero)
    (fun _ i => Fin.elim0 i) (fun m ih C =>
      allFin (p := fun i => Eq (C i) (.some j) → Eq (coefficient restored m.succ C) Int.zero)
        (fun e => (congrArg (fun z => (restored z).mul (coefficient restored m (tail C))) e).trans
          (Int.zero_mul _))
        (fun k e => (congrArg (restored (C (hd m))).mul (ih (tail C) k e)).trans
          (Int.mul_zero _))) m C i h

/-- The NAE indicator on a single clause. -/
def test (e : Edge n) (x : Spin n) : Int :=
  Int.ofNat (weight ⟨x (e .first), x (e .second), x (e .third)⟩)

/-- The empty product is one, so the empty family accepts every assignment. -/
def indicator (m : Nat) : System n m → Spin n → Int :=
  Nat.rec (motive := fun j => System n j → Spin n → Int)
    (fun _ _ => Int.one) (fun j f E x => (test (E (hd j)) x).mul (f (tail E) x)) m

/-- The number of satisfying assignments, summed over all vertex spins. -/
def solutionCount (E : System n m) : Int := spins n (indicator m E)

/-- The product contributes one exactly for valid assignments, and zero otherwise. -/
theorem indicatorSpec (E : System n m) (x : Spin n) :
    Or (And (valid E x) (Eq (indicator m E x) Int.one))
      (And (Not (valid E x)) (Eq (indicator m E x) Int.zero)) :=
  Nat.rec (motive := fun m => ∀ E : System n m,
      Or (And (valid E x) (Eq (indicator m E x) Int.one))
        (And (Not (valid E x)) (Eq (indicator m E x) Int.zero)))
    (fun _ => .inl ⟨fun i => Fin.elim0 i, rfl⟩)
    (fun m ih E =>
      have bit (a : F2) : Or (Eq a .zero) (Eq a .one) :=
        F2.rec (motive := fun a => Or (Eq a .zero) (Eq a .one)) (.inl rfl) (.inr rfl) a
      let value : F2 → Int := fun a => Int.ofNat (F2.rec (motive := fun _ => Nat) 0 1 a)
      (ih (tail E)).elim (fun yes => (bit (nae (row E x (hd m)))).elim
        (fun e => .inr ⟨fun v => F2.zero_ne_one (e.symm.trans (v (hd m))),
          Eq.map₂ Int.mul (congrArg value e) yes.right⟩)
        (fun e => .inl ⟨allFin (p := fun i => Eq (nae (row E x i)) .one) e yes.left,
          Eq.map₂ Int.mul (congrArg value e) yes.right⟩))
        (fun no => .inr ⟨fun v => no.left (fun i => v i.succ),
          (congrArg (test (E (hd m)) x).mul no.right).trans (Int.mul_zero _)⟩)) m E

private def atom (e : Edge n) (x : Spin n) (j : Pick) : Int :=
  (localWeight j).mul (sign (dot n (hits e j) x))

private theorem localExpansion (e : Edge n) (x : Spin n) :
    Eq (four (atom e x)) ((Int.ofNat 4).mul (test e x)) :=
  let pair := fun a b : F2 => Int.one.neg.mul (sign (a.add b))
  have pick (i j : Fin n) :
      Eq (Int.one.neg.mul (sign (dot n (join (delta i) (delta j)) x))) (pair (x i) (x j)) :=
    congrArg (fun a => Int.one.neg.mul (sign a))
      ((dot_join _ _ _).trans (Eq.map₂ F2.add (dot_delta i x) (dot_delta j x)))
  have expand (a b c : F2) :
      Eq ((((Int.ofNat 3).add (pair b c)).add (pair c a)).add (pair a b))
        ((((Int.ofNat 3).sub (sign (a.add b))).sub (sign (b.add c))).sub (sign (c.add a))) :=
    F2.rec (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b)
      (F2.rec (F2.rec rfl rfl c) (F2.rec rfl rfl c) b) a
  (Eq.map₂ Int.add (Eq.map₂ Int.add (Eq.map₂ Int.add
    (congrArg (fun a => (Int.ofNat 3).mul (sign a)) (dot_zero x))
    (pick (e .second) (e .third))) (pick (e .third) (e .first)))
      (pick (e .first) (e .second))).trans
      ((expand _ _ _).trans (clause _ _ _).symm)

private def term (E : System n m) (x : Spin n) (C : ClauseChoice m) : Int :=
  (coefficient localWeight m C).mul (sign (dot n (degree m E C) x))

private theorem factor (E : System n m.succ) (x : Spin n) (j : Pick) (C : ClauseChoice m) :
    Eq (term E x (cons j C)) ((atom (E (hd m)) x j).mul (term (tail E) x C)) :=
  (congrArg (fun z => ((localWeight j).mul (coefficient localWeight m C)).mul z)
    ((congrArg sign (dot_join (hits (E (hd m)) j) (degree m (tail E) C) x)).trans
      (signAdd _ _))).trans (Int.mul_mul_mul_comm _ _ _ _)

private theorem expansion (E : System n m) (x : Spin n) :
    Eq (choices m (term E x)) ((power (Int.ofNat 4) m).mul (indicator m E x)) :=
  Nat.rec (motive := fun m => ∀ E : System n m,
      Eq (choices m (term E x)) ((power (Int.ofNat 4) m).mul (indicator m E x)))
    (fun _ => congrArg (fun a => Int.one.mul (sign a)) (dot_zero x))
    (fun m ih E =>
      let a := atom (E (hd m)) x
      let b := (power (Int.ofNat 4) m).mul (indicator m (tail E) x)
      have step (j : Pick) : Eq (choices m (fun C => term E x (cons j C))) (b.mul (a j)) :=
        (choices_congr _ (fun C => (a j).mul (term (tail E) x C)) (factor E x j)).trans
          ((choices_mul (a j) _).trans
            ((congrArg (a j).mul (ih (tail E))).trans (Int.mul_comm _ _)))
      (four_congr _ (fun j => b.mul (a j)) step).trans
        ((four_mul b a).trans ((Int.mul_comm b (four a)).trans
          ((congrArg (fun t => Int.mul t b) (localExpansion (E (hd m)) x)).trans
            (Int.mul_mul_mul_comm _ _ _ _))))) m E

/-- Only even subgraphs contribute. Each occupied clause contributes a minus sign. -/
def summand (E : System n m) (C : ClauseChoice m) : Int :=
  keep (evenDegree E C) (signedWeight m (count m C))

private theorem filter (E : System n m) (C : ClauseChoice m) :
    Eq (spins n (fun x => term E x C)) ((power Int.two n).mul (summand E C)) :=
  let a := signedWeight m (count m C)
  let b := power Int.two n
  have commute (v : Bool) : Eq (a.mul (keep v b)) (b.mul (keep v a)) :=
    Bool.rec ((Int.mul_zero a).trans (Int.mul_zero b).symm) (Int.mul_comm a b) v
  (spins_mul (coefficient localWeight m C) (fun x => sign (dot n (degree m E C) x))).trans
    ((Eq.map₂ Int.mul (coefficient_eq C) (walsh (degree m E C))).trans (commute _))

/-- **Cycle-space duality.** For every incidence table the number of solutions times
four to the number of clauses equals the signed sum over even choices times two to the
number of vertices. No division or choice of a basis for the cycle space is needed. -/
theorem cycleDuality (E : System n m) :
    Eq ((power (Int.ofNat 4) m).mul (solutionCount E))
      ((power Int.two n).mul (choices m (summand E))) :=
  (spins_mul _ (indicator m E)).symm.trans
    ((spins_congr _ (fun x => choices m (term E x)) (fun x => (expansion E x).symm)).trans
      ((interchange (term E)).trans
        ((choices_congr _ (fun C => (power Int.two n).mul (summand E C)) (filter E)).trans
          (choices_mul _ _))))

end Omega.CycleDuality
