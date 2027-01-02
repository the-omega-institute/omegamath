/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Complete
public import OmegaMath.Data.Pigeonhole

/-!
Omega original.

The number of different real roots of a polynomial with rational coefficients. A root list consists
of real roots, no two of them equal, such that every real root equals one of them. Any two root
lists have the same length, and for a polynomial `q` with `u q + v q' = 1` the roots of the computed
intervals form one. Hence the number of intervals is the number of different real roots.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt lt_iff_not_le)
open RatioInterval (point)
open RatioInterval.Sequence (IsDyadic Overlap)

/-! ### Two lists -/

/-- The entry with the given number, counted from zero, and `d` beyond the end. -/
private def entry {A : Type u} (d : A) (Y : List A) : Nat → A :=
  List.rec (motive := fun _ => Nat → A) (fun _ => d)
    (fun a _ next i => Nat.rec (motive := fun _ => A) a (fun i _ => next i) i) Y

private theorem entry_mem {A : Type u} (d : A) (Y : List A) :
    ∀ i, Nat.lt i Y.length → List.Mem (entry d Y i) Y :=
  List.rec (motive := fun Y => ∀ i, Nat.lt i Y.length → List.Mem (entry d Y i) Y)
    (fun i l => False.elim (Nat.not_succ_le_zero i l))
    (fun a Y ih i => Nat.rec (motive := fun i => Nat.lt i (List.cons a Y).length →
        List.Mem (entry d (List.cons a Y) i) (List.cons a Y))
      (fun _ => List.Mem.head Y)
      (fun i _ l => List.Mem.tail a (ih i (Nat.le_of_succ_le_succ l))) i) Y

private theorem entry_pairwise {A : Type u} {S : A → A → Prop} (d : A) {Y : List A}
    (h : List.Pairwise S Y) :
    ∀ i j, Nat.lt i j → Nat.lt j Y.length → S (entry d Y i) (entry d Y j) :=
  List.Pairwise.rec (motive := fun Y _ => ∀ i j, Nat.lt i j → Nat.lt j Y.length →
      S (entry d Y i) (entry d Y j))
    (fun _ j _ l => False.elim (Nat.not_succ_le_zero j l))
    (fun {a Y} first _ ih i j => Nat.rec (motive := fun j => Nat.lt i j →
        Nat.lt j (List.cons a Y).length →
        S (entry d (List.cons a Y) i) (entry d (List.cons a Y) j))
      (fun l _ => False.elim (Nat.not_succ_le_zero i l))
      (fun j _ => Nat.rec (motive := fun i => Nat.lt i j.succ →
          Nat.lt j.succ (List.cons a Y).length →
          S (entry d (List.cons a Y) i) (entry d (List.cons a Y) j.succ))
        (fun _ m => first _ (entry_mem d Y j (Nat.le_of_succ_le_succ m)))
        (fun i _ l m => ih i j (Nat.le_of_succ_le_succ l) (Nat.le_of_succ_le_succ m)) i) j) h

/-- If every member of `Y` is related to some member of `X`, and no two members of `Y` at different
places are related to the same member of `X`, then `Y` is at most as long as `X`. -/
theorem length_le_of_cover {A : Type u} {B : Type v} {R : A → B → Prop} {S : A → A → Prop} (d : A)
    {X : List B} {Y : List A}
    (cover : ∀ y, List.Mem y Y → Exists (fun b => And (List.Mem b X) (R y b)))
    (apart : List.Pairwise S Y)
    (clash : ∀ y z b, List.Mem b X → R y b → R z b → Not (S y z)) : Nat.le Y.length X.length :=
  (Nat.lt_or_ge X.length Y.length).elim
    (fun l => False.elim ((Pigeonhole.exists_shared X (fun i b => R (entry d Y i) b)
      (fun i hi => cover _ (entry_mem d Y i (Nat.lt_of_le_of_lt hi l)))).elim (fun i h =>
        h.elim (fun j h => h.elim (fun b h => clash _ _ b h.right.right.left
          h.right.right.right.left h.right.right.right.right
          (entry_pairwise d apart i j h.left (Nat.lt_of_le_of_lt h.right.left l)))))))
    (fun l => l)

private theorem pairwise_map {A : Type u} {B : Type v} {R : A → A → Prop} {S : B → B → Prop}
    (f : A → B) {L : List A} (h : List.Pairwise R L) :
    (∀ a b, List.Mem a L → List.Mem b L → R a b → S (f a) (f b)) →
      List.Pairwise S (List.map f L) :=
  List.Pairwise.rec (motive := fun L _ =>
      (∀ a b, List.Mem a L → List.Mem b L → R a b → S (f a) (f b)) →
        List.Pairwise S (List.map f L))
    (fun _ => List.Pairwise.nil)
    (fun {a L} first _ ih g => List.Pairwise.cons
      (fun _ m => (List.mem_map.mp m).elim (fun c hc =>
        Eq.subst (motive := fun t => S (f a) t) hc.right
          (g a c (List.Mem.head L) (List.Mem.tail a hc.left) (first c hc.left))))
      (ih (fun c d mc md => g c d (List.Mem.tail a mc) (List.Mem.tail a md)))) h

/-! ### Root lists -/

/-- The members of `X` are real roots of `p`, no two of them are equal as real numbers, and every
real root of `p` equals one of them. -/
structure IsRootList (p : List FiniteRatio) (X : List (Nat → RatioInterval)) : Prop where
  root : ∀ x, List.Mem x X → IsRoot p x
  distinct : List.Pairwise (fun x y => Not (Overlap x y)) X
  complete : ∀ x, IsRoot p x → Exists (fun y => And (List.Mem y X) (Overlap x y))

/-- Any list of real roots of `p` no two of which are equal is at most as long as a root list. -/
theorem IsRootList.length_le {p : List FiniteRatio} {X Y : List (Nat → RatioInterval)}
    (h : IsRootList p X) (root : ∀ x, List.Mem x Y → IsRoot p x)
    (distinct : List.Pairwise (fun x y => Not (Overlap x y)) Y) : Nat.le Y.length X.length :=
  length_le_of_cover (R := fun x y => And (IsRoot p x) (Overlap x y))
    (fun _ => point FiniteRatio.zero)
    (fun y m => (h.complete y (root y m)).elim (fun b hb =>
      Exists.intro b (And.intro hb.left (And.intro (root y m) hb.right))))
    distinct
    (fun _ _ b m hy hz apart => apart (RatioInterval.Sequence.overlap_trans
      hy.left.isDyadic.nested (h.root b m).isDyadic.rate hz.left.isDyadic.nested hy.right
      (RatioInterval.Sequence.overlap_symm hz.right)))

/-- The number of different real roots is well defined: two root lists of the same polynomial have
the same length. -/
theorem IsRootList.length_eq {p : List FiniteRatio} {X Y : List (Nat → RatioInterval)}
    (h : IsRootList p X) (g : IsRootList p Y) : Eq X.length Y.length :=
  Nat.le_antisymm (g.length_le h.root h.distinct) (h.length_le g.root g.distinct)

variable {q : List FiniteRatio}

/-- The real roots of `q` found by bisection of the computed intervals, in increasing order. -/
def isolatedRoots (q : List FiniteRatio) (s : Separation q) : List (Nat → RatioInterval) :=
  List.map (rootIn q) (isolate q s)

/-- There are as many computed roots as computed intervals. -/
theorem length_isolatedRoots (q : List FiniteRatio) (s : Separation q) :
    Eq (isolatedRoots q s).length (isolate q s).length := List.length_map _

/-- The computed roots are in strictly increasing order: at every pair of levels the enclosure of an
earlier root lies strictly to the left of that of a later one. -/
theorem isolatedRoots_ascending (q : List FiniteRatio) (s : Separation q) :
    List.Pairwise (fun x y : Nat → RatioInterval => ∀ j k, Lt (x j).upper (y k).lower)
      (isolatedRoots q s) :=
  pairwise_map (rootIn q) (isolate_ascending q s) (fun _ _ m n l => rootIn_apart s m n l)

/-- The computed roots form a root list of `q`. -/
theorem isRootList_isolatedRoots (q : List FiniteRatio) (s : Separation q) :
    IsRootList q (isolatedRoots q s) :=
  IsRootList.mk
    (fun _ m => (List.mem_map.mp m).elim (fun _ h =>
      Eq.subst (motive := fun t => IsRoot q t) h.right (isolate_root_unique s h.left).left.left))
    (pairwise_map (rootIn q) (isolate_ascending q s) (fun _ _ m n l o =>
      lt_iff_not_le.mp (rootIn_apart s m n l Nat.zero Nat.zero) (o Nat.zero).right))
    (fun _ hx => (hx.exists_unique s).elim (fun I hI =>
      Exists.intro (rootIn q I) (And.intro (List.mem_map_of_mem hI.left) hI.right.left)))

/-- **The number of roots.** The number of computed intervals is the length of every root list of
`q`, that is, the number of different real roots. -/
theorem IsRootList.length_eq_isolate {X : List (Nat → RatioInterval)} (h : IsRootList q X)
    (s : Separation q) : Eq X.length (isolate q s).length :=
  (h.length_eq (isRootList_isolatedRoots q s)).trans (length_isolatedRoots q s)

end Omega.RatioPolynomial
