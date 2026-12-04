/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaInit.Core

/-!
Omega original.

A pair of distinct source letters specifies which two children a mirror retains.
At every internal node a fresh permutation assigns the four source children to
the four quadrants. A relation on binary addresses is endpoint-closed if each
retained pair retains both of its endpoint loops.
-/

noncomputable section
@[expose] public section

namespace Omega.PrefixMirror

abbrev Digit := Prod Bool Bool

/-- A local bijection from source child letters to target quadrants. -/
structure Label where
  place : Digit → Digit
  read : Digit → Digit
  read_place : ∀ d, Eq (read (place d)) d
  place_read : ∀ q, Eq (place (read q)) q

/-- The two fixed source letters. -/
structure FixedPair where
  first : Digit
  second : Digit
  distinct : Eq first second → False

def Index : Nat → Type := Nat.rec Unit (fun _ tail => Prod Bool tail)

/-- Subtrees are indexed by the output quadrant. Each has its own labeling. -/
def Tree : Nat → Type := Nat.rec Unit (fun _ tail => Prod Label (Digit → tail))

private def diag {A : Type} (x : A) : Prod A A := ⟨x,x⟩

/-- The two occupied quadrants at this node. -/
def firstStep (s : FixedPair) (p : Label) (q : Digit) : Prop :=
  Or (Eq q (p.place s.first)) (Eq q (p.place s.second))

/-- A leaf is retained if each successive quadrant encodes a fixed letter. -/
def Retains (s : FixedPair) : (n : Nat) → Tree n → Index n → Index n → Prop :=
  Nat.rec (motive := fun n => Tree n → Index n → Index n → Prop) (fun _ _ _ => True)
    (fun _ retained t i j =>
      let q : Digit := ⟨i.1,j.1⟩
      And (firstStep s t.1 q) (retained (t.2 q) i.2 j.2))

def EndpointClosed {A : Type} (r : A → A → Prop) : Prop :=
  ∀ i j, r i j → And (r i i) (r j j)

def IsDiagonal {A : Type} (r : A → A → Prop) : Prop :=
  ∀ i j, Iff (r i j) (Eq i j)

private theorem pairEq {A B : Type} {x y : Prod A B}
    (h : Eq x.1 y.1) (k : Eq x.2 y.2) : Eq x y :=
  (congrArg (fun a => Prod.mk a x.2) h).trans (congrArg (Prod.mk y.1) k)

private theorem bitCover (a b : Bool) (ne : Eq a b → False) (x : Bool) :
    Or (Eq x a) (Eq x b) :=
  (Bool.rec (motive := fun a => ∀ b : Bool, (Eq a b → False) →
    ∀ x : Bool, Or (Eq x a) (Eq x b))
    (fun b => Bool.rec (motive := fun b => (Eq Bool.false b → False) →
      ∀ x : Bool, Or (Eq x Bool.false) (Eq x b))
      (fun no => (no rfl).elim)
      (fun _ => Bool.rec (motive := fun x => Or (Eq x Bool.false) (Eq x Bool.true))
        (Or.inl rfl) (Or.inr rfl)) b)
    (fun b => Bool.rec (motive := fun b => (Eq Bool.true b → False) →
      ∀ x : Bool, Or (Eq x Bool.true) (Eq x b))
      (fun _ => Bool.rec (motive := fun x => Or (Eq x Bool.true) (Eq x Bool.false))
        (Or.inr rfl) (Or.inl rfl))
      (fun no => (no rfl).elim) b) a) b ne x

/-- Three positions (an edge and its two loops) fit in two slots only if
the row and column of the edge agree. -/
private theorem sameHeads (a b q : Digit)
    (edge : Or (Eq q a) (Eq q b))
    (hi : Or (Eq (diag q.1) a) (Eq (diag q.1) b))
    (hj : Or (Eq (diag q.2) a) (Eq (diag q.2) b)) : Eq q.1 q.2 :=
  let atI := fun (h : Eq (diag q.1) q) => congrArg Prod.snd h
  let atJ := fun (h : Eq (diag q.2) q) => (congrArg Prod.fst h).symm
  let both := fun (h : Eq (diag q.1) (diag q.2)) => congrArg Prod.fst h
  edge.elim
    (fun e => hi.elim (fun i => atI (i.trans e.symm)) (fun i =>
      hj.elim (fun j => atJ (j.trans e.symm)) (fun j => both (i.trans j.symm))))
    (fun e => hi.elim (fun i =>
      hj.elim (fun j => both (i.trans j.symm)) (fun j => atJ (j.trans e.symm)))
      (fun i => atI (i.trans e.symm)))

private theorem stepDiagonal (s : FixedPair) (p : Label)
    (closed : EndpointClosed (fun i j => firstStep s p ⟨i,j⟩)) :
    IsDiagonal (fun i j => firstStep s p ⟨i,j⟩) :=
  let a := p.place s.first
  let b := p.place s.second
  let eqHeads := fun (q : Digit) (h : firstStep s p q) =>
    sameHeads a b q h (closed q.1 q.2 h).left (closed q.1 q.2 h).right
  have ha : Eq a.1 a.2 := eqHeads a (Or.inl rfl)
  have hb : Eq b.1 b.2 := eqHeads b (Or.inr rfl)
  have ne : Eq a.1 b.1 → False := fun h =>
    s.distinct (((p.read_place _).symm.trans (congrArg p.read
      (pairEq h ((ha.symm.trans h).trans hb)))).trans (p.read_place _))
  fun i j => Iff.intro (eqHeads ⟨i,j⟩) (fun h =>
    (bitCover a.1 b.1 ne i).elim
      (fun k => Or.inl (pairEq k ((h.symm.trans k).trans ha)))
      (fun k => Or.inr (pairEq k ((h.symm.trans k).trans hb))))

private theorem hasLeaf (s : FixedPair) : (n : Nat) → (t : Tree n) →
    Exists (fun i => Exists (fun j => Retains s n t i j)) :=
  Nat.rec (motive := fun n => (t : Tree n) →
      Exists (fun i => Exists (fun j => Retains s n t i j)))
    (fun _ => Exists.intro Unit.unit (Exists.intro Unit.unit True.intro))
    (fun _ ih t =>
      let q := t.1.place s.first
      (ih (t.2 q)).elim fun i ei => ei.elim fun j h =>
        Exists.intro ⟨q.1,i⟩ (Exists.intro ⟨q.2,j⟩ (And.intro (Or.inl rfl) h)))

private theorem closedStep (s : FixedPair) (n : Nat) (t : Tree (Nat.succ n))
    (h : EndpointClosed (Retains s (Nat.succ n) t)) :
    EndpointClosed (fun i j => firstStep s t.1 ⟨i,j⟩) :=
  fun i j chosen => (hasLeaf s n (t.2 ⟨i,j⟩)).elim fun a ea => ea.elim fun b leaf =>
    let loops := h ⟨i,a⟩ ⟨j,b⟩ (And.intro chosen leaf)
    And.intro loops.left.left loops.right.left

private theorem diagonalStep {A : Type} (first : Bool → Bool → Prop)
    (sub : Digit → A → A → Prop)
    (rootDiag : IsDiagonal first) (ih : ∀ i, IsDiagonal (sub (diag i))) :
    IsDiagonal (fun (i j : Prod Bool A) =>
      And (first i.1 j.1) (sub ⟨i.1,j.1⟩ i.2 j.2)) :=
  fun i j => Iff.intro (fun edge =>
    let h := (rootDiag _ _).mp edge.left
    have tail : sub (diag i.1) i.2 j.2 :=
      Eq.subst (motive := fun x => sub ⟨i.1,x⟩ i.2 j.2) h.symm edge.right
    pairEq h ((ih i.1 _ _).mp tail))
    (fun e => Eq.subst (motive := fun k : Prod Bool A =>
      And (first i.1 k.1) (sub ⟨i.1,k.1⟩ i.2 k.2)) e
      (And.intro ((rootDiag _ _).mpr rfl) ((ih i.1 _ _).mpr rfl)))

/-- With arbitrary independent child permutations, endpoint closure forces
the entire diagonal at every finite depth. -/
theorem diagonal_of_endpointClosed (s : FixedPair) : (n : Nat) → (t : Tree n) →
    EndpointClosed (Retains s n t) → IsDiagonal (Retains s n t) :=
  Nat.rec (motive := fun n => (t : Tree n) →
    EndpointClosed (Retains s n t) → IsDiagonal (Retains s n t))
    (fun _ _ i j => Iff.intro (fun _ => (PUnit.eq_punit i).trans (PUnit.eq_punit j).symm)
      (fun _ => True.intro))
    (fun n ih t h =>
      let rootDiag := stepDiagonal s t.1 (closedStep s n t h)
      diagonalStep (fun i j => firstStep s t.1 ⟨i,j⟩)
        (fun q => Retains s n (t.2 q)) rootDiag (fun i =>
          ih (t.2 (diag i)) (fun a b leaf =>
            let loops := h ⟨i,a⟩ ⟨i,b⟩ (And.intro ((rootDiag i i).mpr rfl) leaf)
            And.intro loops.left.right loops.right.right)))

theorem endpointClosed_iff_diagonal (s : FixedPair) (n : Nat) (t : Tree n) :
    Iff (EndpointClosed (Retains s n t)) (IsDiagonal (Retains s n t)) :=
  Iff.intro (diagonal_of_endpointClosed s n t)
    (fun h i j _ => And.intro ((h i i).mpr rfl) ((h j j).mpr rfl))

/-- On a common tree of positive depth, two endpoint-closed mirrors that
retain the same first letter must retain the same second letter as well. -/
theorem unique_partner (s u : FixedPair) (common : Eq s.first u.first)
    (n : Nat) (t : Tree (Nat.succ n))
    (hs : EndpointClosed (Retains s (Nat.succ n) t))
    (hu : EndpointClosed (Retains u (Nat.succ n) t)) : Eq s.second u.second :=
  let p := t.1
  let q := p.place s.second
  have eqBits := ((stepDiagonal s p (closedStep s n t hs)) q.1 q.2).mp (Or.inr rfl)
  have chosen := ((stepDiagonal u p (closedStep u n t hu)) q.1 q.2).mpr eqBits
  let recover := fun {a b : Digit} (h : Eq (p.place a) (p.place b)) =>
    (((p.read_place a).symm).trans (congrArg p.read h)).trans (p.read_place b)
  chosen.elim (fun h => (s.distinct (common.trans (recover h).symm)).elim)
    (fun h => recover h)

/-- The unpermuted tree places each source digit in its own quadrant. -/
def identityTree : (n : Nat) → Tree n :=
  Nat.rec (motive := fun n => Tree n) Unit.unit
    (fun _ tail => ⟨⟨(fun d => d), (fun q => q), (fun _ => rfl), (fun _ => rfl)⟩,
      fun _ => tail⟩)

def diagonalLetters : FixedPair :=
  ⟨⟨Bool.false,Bool.false⟩, ⟨Bool.true,Bool.true⟩, fun h =>
    let impossible : Eq Bool.false Bool.true := congrArg Prod.fst h
    Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b) impossible True.intro⟩

/-- The mirror fixing 00 and 11 attains the diagonal at every depth on one
common labeling, including the single address at depth zero. -/
theorem identityTree_diagonal : (n : Nat) →
    IsDiagonal (Retains diagonalLetters n (identityTree n)) :=
  Nat.rec (motive := fun n => IsDiagonal (Retains diagonalLetters n (identityTree n)))
    (fun i j => Iff.intro (fun _ => (PUnit.eq_punit i).trans (PUnit.eq_punit j).symm)
      (fun _ => True.intro))
    (fun n ih =>
      let p := (identityTree (Nat.succ n)).1
      have root : IsDiagonal (fun i j => firstStep diagonalLetters p ⟨i,j⟩) :=
        fun i j => Iff.intro
          (fun h => h.elim
            (fun e => (congrArg Prod.fst (show Eq (Prod.mk i j) (diag Bool.false) from e)).trans
              (congrArg Prod.snd e).symm)
            (fun e => (congrArg Prod.fst (show Eq (Prod.mk i j) (diag Bool.true) from e)).trans
              (congrArg Prod.snd e).symm))
          (fun e => Bool.rec (motive := fun i => ∀ j : Bool, Eq i j →
              firstStep diagonalLetters p ⟨i,j⟩)
            (fun _ h => Or.inl (pairEq rfl h.symm))
            (fun _ h => Or.inr (pairEq rfl h.symm)) i j e)
      diagonalStep _ (fun _ => Retains diagonalLetters n (identityTree n)) root (fun _ => ih))

end Omega.PrefixMirror
