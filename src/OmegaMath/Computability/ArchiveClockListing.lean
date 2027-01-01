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

Membership in a list and lists without repetition, in terms of the entry at each position.
-/

noncomputable section
@[expose] public section

namespace Omega.Computability
open Omega
universe u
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

end Omega.Computability
