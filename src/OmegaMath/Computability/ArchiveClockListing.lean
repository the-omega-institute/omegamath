/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Computability.ArchiveClockRecovery
public import OmegaInit.Data.List.Pairwise
import all OmegaMath.Computability.ArchiveClockApproximation

/-! Omega original.

Membership in a list and lists without repetition, in terms of the entry at each position. The
facts about images and joined lists are proved here by induction, because the corresponding
theorems of the official core library depend on quotients.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u v
variable {X : Type u}

/-- An element is in the list exactly when it is the entry at some position. -/
theorem archiveStartAt_mem_iff (x : X) (l : List X) :
    Iff (List.Mem x l) (Exists (fun i => Eq (archiveStartAt l i) (Option.some x))) :=
  List.rec (motive := fun l => Iff (List.Mem x l)
      (Exists (fun i => Eq (archiveStartAt l i) (Option.some x))))
    (Iff.intro (fun no => False.elim (List.not_mem_nil no))
      (fun h => h.elim fun _ no => False.elim (noReplayAtMissingStart x no)))
    (fun y rest ih => Iff.intro
      (fun h => (List.mem_cons.mp h).elim
        (fun here => Exists.intro Nat.zero (congrArg Option.some here.symm))
        (fun later => (ih.mp later).elim fun i hi => Exists.intro i.succ hi))
      (fun h => h.elim fun i => Nat.casesOn (motive := fun i =>
          Eq (archiveStartAt (List.cons y rest) i) (Option.some x) →
            List.Mem x (List.cons y rest)) i
        (fun here => List.mem_cons.mpr (Or.inl
          (congrArg (fun o : Option X => o.getD x) here).symm))
        (fun i hi => List.mem_cons.mpr (Or.inr (ih.mpr (Exists.intro i hi)))))) l

/-- A position that carries an entry is below the length of the list. -/
theorem archiveStartAt_lt_length {x : X} (l : List X) : ∀ i,
    Eq (archiveStartAt l i) (Option.some x) → Nat.lt i l.length :=
  List.rec (motive := fun l => ∀ i, Eq (archiveStartAt l i) (Option.some x) → Nat.lt i l.length)
    (fun _ no => False.elim (noReplayAtMissingStart x no))
    (fun y rest ih i => Nat.casesOn (motive := fun i =>
        Eq (archiveStartAt (List.cons y rest) i) (Option.some x) →
          Nat.lt i (List.cons y rest).length) i
      (fun _ => Nat.succ_pos rest.length) (fun i hi => Nat.succ_lt_succ (ih i hi))) l

/-- A list has no repetition exactly when every element stands at one position only. -/
theorem archiveStartAt_nodup_iff (l : List X) :
    Iff l.Nodup (∀ i j x, Eq (archiveStartAt l i) (Option.some x) →
      Eq (archiveStartAt l j) (Option.some x) → Eq i j) :=
  List.rec (motive := fun l => Iff l.Nodup (∀ i j x, Eq (archiveStartAt l i) (Option.some x) →
      Eq (archiveStartAt l j) (Option.some x) → Eq i j))
    (Iff.intro (fun _ _ _ x no => False.elim (noReplayAtMissingStart x no))
      (fun _ => List.nodup_nil))
    (fun y rest ih =>
      let At := fun (i : Nat) (x : X) => Eq (archiveStartAt (List.cons y rest) i) (Option.some x)
      have headOnly (fresh : Not (List.Mem y rest)) (j : Nat) (x : X) (h0 : At Nat.zero x)
          (hj : At j.succ x) : False :=
        fresh ((archiveStartAt_mem_iff y rest).mpr (Exists.intro j
          (Eq.subst (motive := fun z => Eq (archiveStartAt rest j) (Option.some z))
            (congrArg (fun o : Option X => o.getD x) h0).symm hj)))
      Iff.intro
        (fun once i j x =>
          let parts := List.nodup_cons.mp once
          Nat.casesOn (motive := fun i => At i x → At j x → Eq i j) i
            (fun h0 => Nat.casesOn (motive := fun j => At j x → Eq Nat.zero j) j (fun _ => rfl)
              (fun j hj => False.elim (headOnly parts.left j x h0 hj)))
            (fun i hi => Nat.casesOn (motive := fun j => At j x → Eq i.succ j) j
              (fun h0 => False.elim (headOnly parts.left i x h0 hi))
              (fun j hj => congrArg Nat.succ (ih.mp parts.right i j x hi hj))))
        (fun once => List.nodup_cons.mpr (And.intro
          (fun again => ((archiveStartAt_mem_iff y rest).mp again).elim fun j hj =>
            Nat.succ_ne_zero j (once Nat.zero j.succ y rfl hj).symm)
          (ih.mpr (fun i j x hi hj => congrArg Nat.pred (once i.succ j.succ x hi hj)))))) l

/-- The entries of an image are the images of the entries. -/
theorem listMap_mem_iff {Y : Type v} {f : X → Y} {y : Y} {l : List X} : Iff
    (List.Mem y (List.map f l)) (Exists (fun x => And (List.Mem x l) (Eq (f x) y))) :=
  List.rec (motive := fun l => Iff (List.Mem y (List.map f l))
      (Exists (fun x => And (List.Mem x l) (Eq (f x) y))))
    (Iff.intro (fun no => False.elim (List.not_mem_nil no))
      (fun h => h.elim fun _ no => False.elim (List.not_mem_nil no.left)))
    (fun z _ ih => Iff.intro
      (fun h => (List.mem_cons.mp h).elim
        (fun here => Exists.intro z (And.intro (List.mem_cons.mpr (Or.inl rfl)) here.symm))
        (fun later => (ih.mp later).elim fun x hx => Exists.intro x
          (And.intro (List.mem_cons.mpr (Or.inr hx.left)) hx.right)))
      (fun h => h.elim fun x hx => List.mem_cons.mpr ((List.mem_cons.mp hx.left).elim
        (fun here => Or.inl (hx.right.symm.trans (congrArg f here)))
        (fun later => Or.inr (ih.mpr (Exists.intro x (And.intro later hx.right))))))) l

/-- An injective image of a list without repetition has no repetition. -/
theorem listMap_nodup {Y : Type v} {f : X → Y} (injective : ∀ x y, Eq (f x) (f y) → Eq x y)
    {l : List X} (once : l.Nodup) : (List.map f l).Nodup :=
  List.rec (motive := fun l => l.Nodup → (List.map f l).Nodup) (fun _ => List.nodup_nil)
    (fun x _ ih once =>
      let parts := List.nodup_cons.mp once
      List.nodup_cons.mpr (And.intro
        (fun again => (listMap_mem_iff.mp again).elim fun y hy => parts.left
          (Eq.subst (motive := fun z => List.Mem z _) (injective y x hy.right) hy.left))
        (ih parts.right))) l once

/-- Two lists without repetition and without a common entry can be joined. -/
theorem listAppend_nodup {l r : List X} (left : l.Nodup) (right : r.Nodup)
    (apart : ∀ x, List.Mem x l → ∀ y, List.Mem y r → Not (Eq x y)) : (l.append r).Nodup :=
  List.rec (motive := fun l => l.Nodup → (∀ x, List.Mem x l → ∀ y, List.Mem y r → Not (Eq x y)) →
      (l.append r).Nodup) (fun _ _ => right)
    (fun x _ ih once apart =>
      let parts := List.nodup_cons.mp once
      List.nodup_cons.mpr (And.intro
        (fun again => (List.mem_append.mp again).elim parts.left
          (fun later => apart x (List.mem_cons.mpr (Or.inl rfl)) x later rfl))
        (ih parts.right (fun y hy => apart y (List.mem_cons.mpr (Or.inr hy)))))) l left apart

end Omega.Computability
