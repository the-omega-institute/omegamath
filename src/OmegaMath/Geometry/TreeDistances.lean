/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.TwoAnchors

/-!
Omega original.

Squared distances along the edges of a tree with at least three vertices do not show whether two
positions coincide. A tree on the vertices `0, …, n+2` is given by a parent of every vertex except
`0`, with the parent earlier in the numbering. Every finite tree has such a numbering.
-/

noncomputable section

@[expose] public section

namespace Omega.TreeDistances

open Geometry.BargmannGram.Polynomial (Expr)
open TwoAnchors (distance)

/-- The vertices below vertex `2`, found by following parents, among the first `n` vertices. -/
private theorem exists_marks (parent : Nat → Nat) (earlier : ∀ i : Nat, Nat.lt
  (parent i.succ) i.succ)
    (n : Nat) : Exists (fun mark : Nat → Bool =>
      And (Eq (mark 0) .false) (And (Eq (mark 1) .false) (And (Eq (mark 2) .true)
        (∀ i, Nat.lt i n → Eq (mark (parent i.succ.succ.succ)) (mark i.succ.succ.succ))))) :=
  let start : Nat → Bool := fun i => Nat.beq i 2
  Nat.rec (motive := fun n => Exists (fun mark : Nat → Bool =>
      And (Eq (mark 0) .false) (And (Eq (mark 1) .false) (And (Eq (mark 2) .true)
        (∀ i, Nat.lt i n → Eq (mark (parent i.succ.succ.succ)) (mark i.succ.succ.succ))))))
    ⟨start, rfl, rfl, rfl, fun _ h => False.elim (Nat.not_succ_le_zero _ h)⟩
    (fun n ⟨mark, h0, h1, h2, h⟩ =>
      let v := n.succ.succ.succ
      let next : Nat → Bool := fun i => Bool.rec (mark i) (mark (parent v)) (Nat.beq i v)
      have old : ∀ i, Nat.lt i v → Eq (next i) (mark i) := fun i below =>
        have ne : Eq (Nat.beq i v) Bool.false := Bool.rec (motive := fun b =>
          Eq (Nat.beq i v) b → Eq (Nat.beq i v) .false) (fun e => e) (fun e =>
            False.elim (Nat.lt_irrefl v (Eq.subst (motive := fun i => Nat.lt i v)
              (Nat.eq_of_beq_eq_true e) below))) (Nat.beq i v) rfl
        congrArg (fun b : Bool => Bool.rec (motive := fun _ => Bool) (mark i) (mark (parent v)) b)
          ne
      have new : Eq (next v) (mark (parent v)) :=
        congrArg (fun b : Bool => Bool.rec (motive := fun _ => Bool) (mark v) (mark (parent v)) b)
          (Nat.beq_refl v)
      have low : ∀ i, Nat.lt i 3 → Nat.lt i v := fun _ g =>
        Nat.lt_of_lt_of_le g (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ
          (Nat.zero_le n))))
      ⟨next, (old 0 (low 0 (Nat.succ_le_succ (Nat.zero_le 2)))).trans h0,
        (old 1 (low 1 (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))))).trans h1,
        (old 2 (low 2 (Nat.le_refl 3))).trans h2,
        fun i below => (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ below)).elim
          (fun same => Eq.subst (motive := fun i => Eq (next (parent i.succ.succ.succ))
              (next i.succ.succ.succ)) same.symm
            ((old _ (earlier n.succ.succ)).trans new.symm))
          (fun less =>
            have small : Nat.lt i.succ.succ.succ v :=
              Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ less))
            (old _ (Nat.lt_trans (earlier i.succ.succ) small)).trans
              ((h i less).trans (old _ small).symm))⟩) n

/-- Positions that agree with the numbering except that the centre of the first path of length two
is placed between its two ends. -/
private def place (centre : Bool) (i : Nat) : Int :=
  Bool.rec (Nat.rec Int.one (fun k _ => Nat.rec Int.zero (fun k _ => .ofNat k.succ.succ) k) i)
    (.ofNat i) centre

private def fold (mark : Bool) (a : Int) : Int := Bool.rec a ((Int.ofNat 2).sub a) mark

private theorem distance_fold (a b : Int) (m : Bool) :
    Eq (((fold m a).sub (fold m b)).mul ((fold m a).sub (fold m b))) ((a.sub b).mul (a.sub b)) :=
  let x := Expr.var
  let two : Expr := .const (.ofNat 2)
  let d := (two.sub (x 0)).sub (two.sub (x 1))
  Bool.rec (motive := fun m => Eq (((fold m a).sub (fold m b)).mul ((fold m a).sub (fold m b)))
      ((a.sub b).mul (a.sub b))) rfl
    (Expr.certify (NonnegativityCertificate.values (.cons a (.cons b .nil))) (d.mul d)
      (((x 0).sub (x 1)).mul ((x 0).sub (x 1))) rfl) m

private theorem place_injective (centre : Bool) (i j : Nat)
    (h : Eq (place centre i) (place centre j)) : Eq i j :=
  let back : Bool → Int → Nat := fun centre t => Int.rec (fun k => Bool.rec
    (Nat.rec 1 (fun k _ => Nat.rec 0 (fun k _ => k.succ.succ) k) k) k centre) (fun _ => 0) t
  have inverse : ∀ i, Eq (back centre (place centre i)) i := fun i =>
    Bool.rec (motive := fun c => Eq (back c (place c i)) i)
      (Nat.casesOn (motive := fun i => Eq (back .false (place .false i)) i) i rfl
        (fun k => Nat.casesOn (motive := fun k => Eq (back .false (place .false k.succ)) k.succ) k
          rfl (fun _ => rfl))) rfl centre
  (inverse i).symm.trans ((congrArg (back centre) h).trans (inverse j))

/-- For every tree with at least three vertices there are integer positions, one family without
repetition and one with a repetition, with the same squared distance along every edge. -/
theorem edges_do_not_detect_repetition (n : Nat) (parent : Nat → Nat)
    (earlier : ∀ i : Nat, Nat.lt (parent i.succ) i.succ) :
    Exists (fun s : Nat → Int => Exists (fun t : Nat → Int =>
      And (∀ i j, Eq (s i) (s j) → Eq i j)
        (And (Exists (fun i => Exists (fun j => And (And (Nat.lt i 3) (Nat.lt j 3))
            (And (Not (Eq i j)) (Eq (t i) (t j))))))
          (∀ i, Nat.lt i n.succ.succ →
            Eq (distance s i.succ (parent i.succ)) (distance t i.succ (parent i.succ)))))) :=
  match exists_marks parent earlier n with
  | ⟨mark, h0, h1, h2, h⟩ =>
    have at_zero : Eq (parent 1) 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ (earlier 0))
    let t := fun (centre : Bool) (i : Nat) => fold (mark i) (place centre i)
    have value : ∀ (c m : Bool) (i : Nat), Eq (mark i) m → Eq (t c i) (fold m (place c i)) :=
      fun c _ i e => congrArg (fun m => fold m (place c i)) e
    have rest : ∀ (c : Bool) (i : Nat), Nat.lt i n → Eq
        (distance (place c) i.succ.succ.succ (parent i.succ.succ.succ))
        (distance (t c) i.succ.succ.succ (parent i.succ.succ.succ)) := fun c i below =>
      have e := value c _ (parent i.succ.succ.succ) (h i below)
      (distance_fold (place c i.succ.succ.succ) (place c (parent i.succ.succ.succ))
        (mark i.succ.succ.succ)).symm.trans (congrArg (fun u : Int =>
          ((t c i.succ.succ.succ).sub u).mul ((t c i.succ.succ.succ).sub u)) e.symm)
    have build : ∀ c : Bool,
        Eq (distance (place c) 2 (parent 2)) (distance (t c) 2 (parent 2)) →
        (∀ i, Nat.lt i n.succ.succ →
          Eq (distance (place c) i.succ (parent i.succ)) (distance (t c) i.succ (parent i.succ))) :=
      fun c second i => Nat.casesOn (motive := fun i => Nat.lt i n.succ.succ →
          Eq (distance (place c) i.succ (parent i.succ)) (distance (t c) i.succ (parent i.succ))) i
        (fun _ => Eq.subst (motive := fun p => Eq (distance (place c) 1 p) (distance (t c) 1 p))
          at_zero.symm (Eq.map₂ (fun a b : Int => (a.sub b).mul (a.sub b)) (value c _ 1 h1).symm
            (value c _ 0 h0).symm))
        (fun i => Nat.casesOn (motive := fun i => Nat.lt i.succ n.succ.succ →
            Eq (distance (place c) i.succ.succ (parent i.succ.succ))
              (distance (t c) i.succ.succ (parent i.succ.succ))) i (fun _ => second)
          (fun i below => rest c i (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ below))))
    have below2 : Nat.lt 2 3 := Nat.le_refl 3
    have below1 : Nat.lt 1 3 := Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le 1))
    have below0 : Nat.lt 0 3 := Nat.succ_le_succ (Nat.zero_le 2)
    (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ (earlier 1))).elim
      (fun one =>
        have same : Eq (distance (place .true) 2 1) (((fold .true (place .true 2)).sub
            (fold .false (place .true 1))).mul ((fold .true (place .true 2)).sub
              (fold .false (place .true 1)))) := rfl
        have second : Eq (distance (place .true) 2 (parent 2)) (distance (t .true) 2 (parent 2)) :=
          Eq.subst (motive := fun p => Eq (distance (place .true) 2 p) (distance (t .true) 2 p))
            one.symm (same.trans (Eq.map₂ (fun a b : Int => (a.sub b).mul (a.sub b))
              (value .true _ 2 h2).symm (value .true _ 1 h1).symm))
        ⟨place .true, t .true, place_injective .true,
          ⟨0, 2, ⟨below0, below2⟩, (fun e => Nat.succ_ne_zero 1 e.symm),
            (value .true _ 0 h0).trans (value .true _ 2 h2).symm⟩, build .true second⟩)
      (fun zero =>
        have zero : Eq (parent 2) 0 := Nat.eq_zero_of_le_zero (Nat.le_of_succ_le_succ zero)
        have same : Eq (distance (place .false) 2 0) (((fold .true (place .false 2)).sub
            (fold .false (place .false 0))).mul ((fold .true (place .false 2)).sub
              (fold .false (place .false 0)))) := rfl
        have second : Eq (distance (place .false) 2 (parent 2))
            (distance (t .false) 2 (parent 2)) :=
          Eq.subst (motive := fun p => Eq (distance (place .false) 2 p) (distance (t .false) 2 p))
            zero.symm (same.trans (Eq.map₂ (fun a b : Int => (a.sub b).mul (a.sub b))
              (value .false _ 2 h2).symm (value .false _ 0 h0).symm))
        ⟨place .false, t .false, place_injective .false,
          ⟨1, 2, ⟨below1, below2⟩, (fun e => Nat.succ_ne_zero 0 (Nat.succ.inj e).symm),
            (value .false _ 1 h1).trans (value .false _ 2 h2).symm⟩, build .false second⟩)

end Omega.TreeDistances
