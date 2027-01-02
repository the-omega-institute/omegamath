/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaInit.Data.List.Pairwise
public import OmegaMath.Data.Pigeonhole

/-! Omega original.

Every element of a list carries a sequence. If for every `d < m` two entries first differ at
position `d`, and no two entries of `kept` are separated by these splits, the list has at least `m`
entries more than `kept`.
-/

noncomputable section
@[expose] public section

namespace Omega
open Omega
universe u v

/-- The sequences of `x` and `y` agree below position `d` and differ there. -/
def FirstDifferenceAt {S : Type u} {V : Type v} (code : S → Nat → V) (d : Nat) (x y : S) : Prop :=
  And (∀ i, Nat.lt i d → Eq (code x i) (code y i)) (Not (Eq (code x d) (code y d)))

/-- A list without repetition is at most as long as a list that contains its entries. -/
private theorem length_le_of_nodup {S : Type u} {kept l : List S} (once : kept.Nodup)
    (within : ∀ x, List.Mem x kept → List.Mem x l) : Nat.le kept.length l.length :=
  have different : Pigeonhole.PairwiseNot Eq kept :=
    List.rec (motive := fun kept => kept.Nodup → Pigeonhole.PairwiseNot Eq kept)
      (fun _ => True.intro)
      (fun _ _ ih once =>
        let parts := List.nodup_cons.mp once
        And.intro (fun _ hb same => parts.left (Eq.subst (motive := fun x => List.Mem x _)
          same.symm hb)) (ih parts.right)) kept once
  Pigeonhole.length_le_of_pairwiseNot (fun _ _ _ left right => left.trans right.symm) different
    (fun x hx => Exists.intro x (And.intro (within x hx) rfl))

private theorem dropOne {S : Type u} {V : Type v} (code : S → Nat → V) {kept : List S} {m : Nat}
    (ih : ∀ l : List S, (∀ x, List.Mem x kept → List.Mem x l) →
      (∀ d, Nat.lt d m → Exists (fun x => Exists (fun y => And (List.Mem x l) (And (List.Mem y l)
        (And (FirstDifferenceAt code d x y) (∀ z w, List.Mem z kept → List.Mem w kept →
          (∀ i, Nat.le i d → Eq (code z i) (code x i)) →
          (∀ i, Nat.le i d → Eq (code w i) (code y i)) → False)))))) →
      Nat.le (m.add kept.length) l.length)
    {l : List S} (within : ∀ x, List.Mem x kept → List.Mem x l)
    (pairs : ∀ d, Nat.lt d m → Exists (fun x => Exists (fun y => And (List.Mem x l)
      (And (List.Mem y l) (And (FirstDifferenceAt code d x y) (∀ z w, List.Mem z kept →
        List.Mem w kept → (∀ i, Nat.le i d → Eq (code z i) (code x i)) →
        (∀ i, Nat.le i d → Eq (code w i) (code y i)) → False))))))
    {x y : S} (hx : List.Mem x l) (hy : List.Mem y l) (first : FirstDifferenceAt code m x y)
    (free : Not (List.Mem y kept)) : Nat.le (m.succ.add kept.length) l.length :=
  (List.append_of_mem hy).elim fun before hb => hb.elim fun after parts =>
  let shorter := before.append after
  have size : Eq l.length shorter.length.succ :=
    (congrArg List.length parts).trans (List.length_append.trans
      (congrArg Nat.succ List.length_append.symm))
  have keep (a : S) (ha : List.Mem a l) : Or (Eq a y) (List.Mem a shorter) :=
    (List.mem_append.mp (Eq.subst (motive := List.Mem a) parts ha)).elim
      (fun h => Or.inr (List.mem_append.mpr (Or.inl h)))
      (fun h => (List.mem_cons.mp h).elim Or.inl
        (fun h => Or.inr (List.mem_append.mpr (Or.inr h))))
  have stays : List.Mem x shorter := (keep x hx).elim
    (fun same => False.elim (first.right (congrArg (fun a => code a m) same))) (fun h => h)
  -- `y` is left out, and below position `m` its sequence agrees with the one of `x`
  have replace (a : S) (ha : List.Mem a l) : Exists (fun b : S => And (List.Mem b shorter)
      (∀ i, Nat.lt i m → Eq (code b i) (code a i))) :=
    (keep a ha).elim
      (fun same => Exists.intro x (And.intro stays (fun i hi =>
        (first.left i hi).trans (congrArg (fun b => code b i) same.symm))))
      (fun h => Exists.intro a (And.intro h (fun _ _ => rfl)))
  have smaller : Nat.le (m.add kept.length) shorter.length := ih shorter
    (fun z hz => (keep z (within z hz)).elim
      (fun same => False.elim (free (Eq.subst (motive := fun z => List.Mem z kept) same hz)))
      (fun h => h))
    (fun d hd => (pairs d hd).elim fun a ha => ha.elim fun b h =>
      (replace a h.left).elim fun a' ha' => (replace b h.right.left).elim fun b' hb' =>
      have below {i : Nat} (hi : Nat.le i d) : Nat.lt i m := Nat.le_trans (Nat.succ_le_succ hi) hd
      Exists.intro a' (Exists.intro b' (And.intro ha'.left (And.intro hb'.left (And.intro
        (And.intro
          (fun i hi => (ha'.right i (below (Nat.le_of_lt hi))).trans
            ((h.right.right.left.left i hi).trans (hb'.right i (below (Nat.le_of_lt hi))).symm))
          (fun same => h.right.right.left.right ((ha'.right d hd).symm.trans
            (same.trans (hb'.right d hd)))))
        (fun z w hz hw toLeft toRight => h.right.right.right z w hz hw
          (fun i hi => (toLeft i hi).trans (ha'.right i (below hi)))
          (fun i hi => (toRight i hi).trans (hb'.right i (below hi)))))))))
  Eq.subst (motive := Nat.le (m.succ.add kept.length)) size.symm
    (Nat.le_trans (Nat.le_of_eq (Nat.succ_add m kept.length)) (Nat.succ_le_succ smaller))

/-- Let `kept` be entries of the list `l`, without repetition. For every `d < m` let two entries of
    `l` first differ at position `d`, in a way in which no two entries in `kept` do. Then `l` has
    at least `m` entries more than `kept`. -/
theorem length_of_first_differences {S : Type u} {V : Type v} (code : S → Nat → V) {kept : List S}
    (once : kept.Nodup) (m : Nat) : ∀ l : List S, (∀ x, List.Mem x kept → List.Mem x l) →
      (∀ d, Nat.lt d m → Exists (fun x => Exists (fun y => And (List.Mem x l) (And (List.Mem y l)
        (And (FirstDifferenceAt code d x y) (∀ z w, List.Mem z kept → List.Mem w kept →
          (∀ i, Nat.le i d → Eq (code z i) (code x i)) →
          (∀ i, Nat.le i d → Eq (code w i) (code y i)) → False)))))) →
      Nat.le (m.add kept.length) l.length :=
  Nat.rec (motive := fun m => ∀ l : List S, (∀ x, List.Mem x kept → List.Mem x l) →
      (∀ d, Nat.lt d m → Exists (fun x => Exists (fun y => And (List.Mem x l) (And (List.Mem y l)
        (And (FirstDifferenceAt code d x y) (∀ z w, List.Mem z kept → List.Mem w kept →
          (∀ i, Nat.le i d → Eq (code z i) (code x i)) →
          (∀ i, Nat.le i d → Eq (code w i) (code y i)) → False)))))) →
      Nat.le (m.add kept.length) l.length)
    (fun _ within _ => Nat.le_trans (Nat.le_of_eq (Nat.zero_add kept.length))
      (length_le_of_nodup once within))
    (fun m ih l within pairs => (pairs m (Nat.le_refl _)).elim fun x hx => hx.elim fun y h =>
      have others := fun d (hd : Nat.lt d m) => pairs d (Nat.le.step hd)
      have first := h.right.right.left
      (Nat.lt_or_ge l.length (m.succ.add kept.length)).elim
        -- one of the two entries is not in `kept` and can be left out
        (fun short =>
          have noY := fun free => Nat.not_le_of_lt short
            (dropOne code ih within others h.left h.right.left first free)
          have noX := fun free => Nat.not_le_of_lt short
            (dropOne code ih within others h.right.left h.left
              (And.intro (fun i hi => (first.left i hi).symm) (fun same => first.right same.symm))
              free)
          False.elim (noX (fun hx => noY (fun hy => h.right.right.right x y hx hy
            (fun _ _ => rfl) (fun _ _ => rfl)))))
        (fun enough => enough)) m

end Omega
