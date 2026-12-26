/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Euclidean.Division
public import OmegaMath.Data.Int
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

Least weights of walks in a finite graph whose edges carry natural numbers.

The labels are found by relaxation. Start from a bound that no useful walk exceeds and lower the
label of the end of an edge as long as the edge allows it. The sum of the labels drops at every
step, so this stops. No walk is searched and edges of weight zero need no special treatment.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability.ArchivePeriod
open Omega

/-- A walk from `start`, with the sum of the weights of its edges. -/
inductive WeightedWalk {V : Type} (edge : V → V → Nat → Prop) (start : V) : Nat → V → Prop
  | nil : WeightedWalk edge start Nat.zero start
  | snoc {n : Nat} {x y : V} {weight : Nat} : WeightedWalk edge start n x → edge x y weight →
      WeightedWalk edge start (n.add weight) y

variable {V : Type} {edge : V → V → Nat → Prop}

/-- Walks can be joined, and their weights add. -/
theorem WeightedWalk.append {x y z : V} {n m : Nat} (first : WeightedWalk edge x n y)
    (last : WeightedWalk edge y m z) : WeightedWalk edge x (n.add m) z :=
  WeightedWalk.rec (motive := fun m z _ => WeightedWalk edge x (n.add m) z) first
    (fun {m _ _ w} _ link ih => Eq.subst (motive := fun t => WeightedWalk edge x t _)
      (Nat.add_assoc n m w) (ih.snoc link)) last

/-- A single edge is a walk. -/
theorem WeightedWalk.single {x y : V} {w : Nat} (link : edge x y w) : WeightedWalk edge x w y :=
  Eq.subst (motive := fun t => WeightedWalk edge x t y) (Nat.zero_add w)
    (WeightedWalk.nil.snoc link)

/-- An integer label that rises by at most the weight along every edge rises by at most the
weight of a walk. -/
theorem WeightedWalk.label_le {value : V → Int}
    (bounded : ∀ x y w, edge x y w → (value y).le ((value x).add (Int.ofNat w)))
    {start finish : V} {n : Nat} (path : WeightedWalk edge start n finish) :
    (value finish).le ((value start).add (Int.ofNat n)) :=
  WeightedWalk.rec (motive := fun n y _ => (value y).le ((value start).add (Int.ofNat n)))
    (Int.le_of_eq (Int.add_zero (value start)).symm)
    (fun {n x y w} _ link ih => Int.le_trans (bounded x y w link)
      (Eq.subst (motive := ((value x).add (Int.ofNat w)).le)
        (Int.add_assoc (value start) (Int.ofNat n) (Int.ofNat w))
        (Int.add_le_add_right ih (Int.ofNat w)))) path

private def total (d : V → Nat) (all : List V) : Nat :=
  List.rec (motive := fun _ => Nat) Nat.zero (fun v _ rest => (d v).add rest) all

private theorem total_le {d e : V → Nat} (below : ∀ v, Nat.le (e v) (d v)) (all : List V) :
    Nat.le (total e all) (total d all) :=
  List.rec (motive := fun all => Nat.le (total e all) (total d all)) (Nat.le_refl Nat.zero)
    (fun v _ ih => Nat.add_le_add (below v) ih) all

private theorem total_lt {d e : V → Nat} (below : ∀ v, Nat.le (e v) (d v)) {y : V}
    (strict : Nat.lt (e y) (d y)) {all : List V} (inside : List.Mem y all) :
    Nat.lt (total e all) (total d all) :=
  List.Mem.rec (motive := fun all _ => Nat.lt (total e all) (total d all))
    (fun rest => Nat.add_lt_add_of_lt_of_le strict (total_le below rest))
    (fun v _ _ ih => Nat.add_lt_add_of_le_of_lt (below v) ih) inside

/-- The labels allow no further step: no edge improves its end. -/
def Stable (edge : V → V → Nat → Prop) (d : V → Nat) : Prop :=
  ∀ x y w, edge x y w → Nat.le (d y) ((d x).add w)

/-- The least weight of a walk from `start` to `finish` exists and is the value at `finish` of
labels that vanish at `start` and rise by at most the weight along every edge.

The vertices lie in a list and can be compared, some walk reaches `finish`, and for given labels
one can find an edge that improves its end or show that there is none. -/
theorem exists_least_walk (same : ∀ a b : V, Decidable (Eq a b)) (all : List V)
    (cover : ∀ v, List.Mem v all)
    (improve : ∀ d : V → Nat, Or (Exists (fun x => Exists (fun y => Exists (fun w =>
      And (edge x y w) (Nat.lt ((d x).add w) (d y)))))) (Stable edge d))
    {start finish : V} {cost : Nat} (connected : WeightedWalk edge start cost finish) :
    Exists (fun d : V → Nat => And (Eq (d start) Nat.zero) (And (Stable edge d)
      (And (WeightedWalk edge start (d finish) finish)
        (∀ n, WeightedWalk edge start n finish → Nat.le (d finish) n)))) :=
  let Valid := fun d : V → Nat => And (Eq (d start) Nat.zero)
    (∀ v, Or (Eq (d v) cost.succ) (WeightedWalk edge start (d v) v))
  have settled : ∀ (size : Nat) (d : V → Nat), Eq (total d all) size →
      (∀ v, Nat.le (d v) cost.succ) → Valid d →
      Exists (fun e : V → Nat => And (Valid e) (Stable edge e)) := fun size =>
    Arithmetic.strongInduction (P := fun size => ∀ d : V → Nat, Eq (total d all) size →
        (∀ v, Nat.le (d v) cost.succ) → Valid d →
        Exists (fun e : V → Nat => And (Valid e) (Stable edge e)))
      (fun _ ih d hsize high valid => (improve d).elim
        (fun found => found.elim (fun x hx => hx.elim (fun y hy => hy.elim (fun w hw =>
          let c := (d x).add w
          let e := fun v => @dite Nat (Eq v y) (same v y) (fun _ => c) (fun _ => d v)
          have atY : ∀ {v}, Eq v y → Eq (e v) c := fun h => dite_eq_left h
          have off : ∀ {v}, Not (Eq v y) → Eq (e v) (d v) := fun h => dite_eq_right h
          have cases : ∀ v, Or (Eq v y) (Not (Eq v y)) := fun v => @Decidable.em _ (same v y)
          have below : ∀ v, Nat.le (e v) (d v) := fun v => (cases v).elim
            (fun h => Eq.subst (motive := fun t => Nat.le t (d v)) (atY h).symm
              (Eq.subst (motive := fun v => Nat.le c (d v)) h.symm (Nat.le_of_lt hw.right)))
            (fun h => Nat.le_of_eq (off h))
          have reached : WeightedWalk edge start (d x) x := (valid.right x).elim
            (fun h => False.elim (Nat.lt_irrefl (d x) (Nat.lt_of_le_of_lt
              (Nat.le_add_right (d x) w) (Nat.lt_of_lt_of_le hw.right
                (Eq.subst (motive := Nat.le (d y)) h.symm (high y))))))
            (fun h => h)
          have notStart : Not (Eq start y) := fun h => Nat.not_lt_zero c
            (Eq.subst (motive := Nat.lt c)
              ((congrArg d h.symm).trans valid.left) hw.right)
          ih (total e all)
            (Eq.subst (motive := Nat.lt (total e all)) hsize
              (total_lt below (y := y) (Eq.subst (motive := fun t => Nat.lt t (d y))
                (atY rfl).symm hw.right) (cover y)))
            e rfl (fun v => Nat.le_trans (below v) (high v))
            (And.intro ((off notStart).trans valid.left) (fun v => (cases v).elim
              (fun h => Or.inr (Eq.subst (motive := fun t => WeightedWalk edge start t v)
                (atY h).symm (Eq.subst (motive := WeightedWalk edge start c) h.symm
                  (reached.snoc hw.left))))
              (fun h => Eq.subst (motive := fun t =>
                Or (Eq t cost.succ) (WeightedWalk edge start t v)) (off h).symm
                (valid.right v))))))))
        (fun stable => Exists.intro d (And.intro valid stable))) size
  let first := fun v => @dite Nat (Eq v start) (same v start) (fun _ => Nat.zero)
    (fun _ => cost.succ)
  have firstAt : ∀ {v}, Eq v start → Eq (first v) Nat.zero := fun h => dite_eq_left h
  have firstOff : ∀ {v}, Not (Eq v start) → Eq (first v) cost.succ := fun h => dite_eq_right h
  have firstCases : ∀ v, Or (Eq (first v) cost.succ) (WeightedWalk edge start (first v) v) :=
    fun v => (@Decidable.em _ (same v start)).elim
      (fun h => Or.inr (Eq.subst (motive := fun t => WeightedWalk edge start t v)
        (firstAt h).symm (Eq.subst (motive := WeightedWalk edge start Nat.zero) h.symm
          WeightedWalk.nil)))
      (fun h => Or.inl (firstOff h))
  (settled (total first all) first rfl
    (fun v => (@Decidable.em _ (same v start)).elim
      (fun h => Eq.subst (motive := fun t => Nat.le t cost.succ) (firstAt h).symm
        (Nat.zero_le cost.succ))
      (fun h => Nat.le_of_eq (firstOff h)))
    (And.intro (firstAt rfl) firstCases)).elim (fun d hd =>
      have least : ∀ {n v}, WeightedWalk edge start n v → Nat.le (d v) n := fun path =>
        WeightedWalk.rec (motive := fun n v _ => Nat.le (d v) n) (Nat.le_of_eq hd.left.left)
          (fun {_ x y w} _ link ih => Nat.le_trans (hd.right x y w link)
            (Nat.add_le_add_right ih w)) path
      Exists.intro d (And.intro hd.left.left (And.intro hd.right (And.intro
        ((hd.left.right finish).elim
          (fun h => False.elim (Nat.lt_irrefl cost
            (Eq.subst (motive := fun t => Nat.le t cost) h (least connected))))
          (fun h => h))
        (fun _ path => least path)))))

/-- **The least walk weight is the largest rise of admissible labels.** Under the same conditions
there is a least weight of a walk, no admissible integer label rises by more, and one label rises
by exactly this much. -/
theorem exact_directed_gap (same : ∀ a b : V, Decidable (Eq a b)) (all : List V)
    (cover : ∀ v, List.Mem v all)
    (improve : ∀ d : V → Nat, Or (Exists (fun x => Exists (fun y => Exists (fun w =>
      And (edge x y w) (Nat.lt ((d x).add w) (d y)))))) (Stable edge d))
    {start finish : V} {cost : Nat} (connected : WeightedWalk edge start cost finish) :
    Exists (fun least : Nat => And (WeightedWalk edge start least finish)
      (And (∀ n, WeightedWalk edge start n finish → Nat.le least n)
      (And (∀ value : V → Int, (∀ x y w, edge x y w →
          (value y).le ((value x).add (Int.ofNat w))) →
          (value finish).le ((value start).add (Int.ofNat least)))
        (Exists (fun value : V → Int => And (∀ x y w, edge x y w →
          (value y).le ((value x).add (Int.ofNat w)))
          (Eq (value finish) ((value start).add (Int.ofNat least)))))))) :=
  (exists_least_walk same all cover improve connected).elim (fun d hd =>
    Exists.intro (d finish) (And.intro hd.right.right.left (And.intro hd.right.right.right
      (And.intro (fun _ bounded => hd.right.right.left.label_le bounded)
        (Exists.intro (fun v => Int.ofNat (d v)) (And.intro
          (fun x y w link => Int.ofNat_le.mpr (hd.right.left x y w link))
          ((congrArg Int.ofNat (Nat.zero_add (d finish)).symm).trans
            (congrArg (fun t : Nat => Int.ofNat (t.add (d finish))) hd.left.symm))))))))

end Omega.Computability.ArchivePeriod
