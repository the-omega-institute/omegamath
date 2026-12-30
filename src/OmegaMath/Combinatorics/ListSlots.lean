/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.List.Count
public import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Bool
import all OmegaInit.Core
import all OmegaInit.Prelude

/-! Omega original.

A Boolean mask splits a list into two ordered subsequences. Filling the slots
is inverse to this split for matching lengths and element classifications.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Omega.ListSlots
open Omega

universe u
variable {α : Type u}

-- The compiler uses this implementation from importing modules.
public def Internal.fillSlotsImpl (mask : List Bool) : List α → List α → List α :=
  List.foldr (fun bit (later : List α → List α → List α) core free =>
    Bool.casesOn (motive := fun _ => List α) bit
      (List.casesOn (motive := fun _ => List α) free .nil
        (fun x xs => .cons x (later core xs)))
      (List.casesOn (motive := fun _ => List α) core .nil
        (fun x xs => .cons x (later xs free)))) (fun _ _ => .nil) mask

@[expose] public section

set_option backward.match.sparseCases false in
/-- Consume one entry from the indicated ordered list at each slot. -/
@[implemented_by Internal.fillSlotsImpl]
noncomputable def fillSlots : (mask : List Bool) → List α → List α → List α
  | .cons .true mask, .cons x core, free => .cons x (fillSlots mask core free)
  | .cons .false mask, core, .cons x free => .cons x (fillSlots mask core free)
  | _, _, _ => .nil

-- The two definitions also agree when a requested list runs out or has unused entries.
private theorem fillSlots_eq_impl (mask : List Bool) (core free : List α) :
    Eq (fillSlots mask core free) (Internal.fillSlotsImpl mask core free) :=
  let agree := fun (m : List Bool) (c f : List α) =>
    Eq (fillSlots m c f) (Internal.fillSlotsImpl m c f)
  let law := fun m => ∀ c f, agree m c f
  List.rec (motive := law) (fun _ _ => rfl)
    (fun bit ms ih => Bool.rec (motive := fun b => law (.cons b ms))
      (fun c f => List.casesOn (motive := fun l => agree (.cons .false ms) c l)
        f rfl (fun x xs => congrArg (List.cons x) (ih c xs)))
      (fun c f => List.casesOn (motive := fun l => agree (.cons .true ms) l f)
        c rfl (fun x xs => congrArg (List.cons x) (ih xs f)))
      bit) mask core free

private theorem split_cons (p : α → Bool) (x : α) (xs : List α) :
    let yes := xs.filter p
    let no := xs.filter (fun a => Bool.not (p a))
    And (Eq (p x) Bool.true →
        And (Eq (List.filter p (.cons x xs)) (.cons x yes))
          (Eq (List.filter (fun a => Bool.not (p a)) (.cons x xs)) no))
      (Eq (p x) Bool.false →
        And (Eq (List.filter p (.cons x xs)) yes)
          (Eq (List.filter (fun a => Bool.not (p a)) (.cons x xs)) (.cons x no))) :=
  ⟨fun h => ⟨List.filter_cons_of_pos h,
      List.filter_cons_of_neg (fun yes => Bool.false_ne_true ((congrArg Bool.not h).symm.trans yes))⟩,
    fun h => ⟨List.filter_cons_of_neg (fun yes => Bool.false_ne_true (h.symm.trans yes)),
      List.filter_cons_of_pos (congrArg Bool.not h)⟩⟩

theorem fillSlots_partition (marked : α → Bool) (xs : List α) :
    Eq (fillSlots (xs.map marked) (xs.filter marked) (xs.filter (fun a => Bool.not (marked a)))) xs :=
  let law := fun s : List α => Eq (fillSlots (s.map marked) (s.filter marked)
    (s.filter (fun a => Bool.not (marked a)))) s
  List.rec (motive := law) rfl (fun x rest ih =>
    have add : ∀ {b : Bool} {core free : List α}, Eq (marked x) b →
        Eq (List.filter marked (.cons x rest)) core →
        Eq (List.filter (fun a => Bool.not (marked a)) (.cons x rest)) free →
        Eq (fillSlots (.cons b (rest.map marked)) core free) (.cons x rest) → law (.cons x rest) :=
      fun {b core _} bit hc hf step =>
        Eq.subst (motive := fun a => Eq (fillSlots (.cons a (rest.map marked)) _ _) _) bit.symm
          (Eq.subst (motive := fun c => Eq (fillSlots (.cons b (rest.map marked)) c _) _) hc.symm
            (Eq.subst (motive := fun f => Eq (fillSlots (.cons b (rest.map marked)) core f) _) hf.symm step))
    Bool.rec (motive := fun b => Eq (marked x) b → law (.cons x rest))
      (fun h => have e := (split_cons marked x rest).right h
                add h e.left e.right (congrArg (List.cons x) ih))
      (fun h => have e := (split_cons marked x rest).left h
                add h e.left e.right (congrArg (List.cons x) ih))
      (marked x) rfl) xs

theorem partition_fillSlots (marked : α → Bool) (mask : List Bool)
    (core free : List α)
    (hc : Eq core.length (mask.countP id))
    (hf : Eq free.length (mask.countP Bool.not))
    (hcore : ∀ x, Membership.mem core x → Eq (marked x) Bool.true)
    (hfree : ∀ x, Membership.mem free x → Eq (marked x) Bool.false) :
    let xs := fillSlots mask core free
    And (Eq (xs.map marked) mask) (And (Eq (xs.filter marked) core)
      (Eq (xs.filter (fun a => Bool.not (marked a))) free)) :=
  let goal := fun (ms : List Bool) (c f : List α) =>
    let xs := fillSlots ms c f
    And (Eq (xs.map marked) ms) (And (Eq (xs.filter marked) c)
      (Eq (xs.filter (fun a => Bool.not (marked a))) f))
  let law := fun ms => ∀ c f : List α, Eq c.length (List.countP id ms) →
    Eq f.length (List.countP Bool.not ms) →
    (∀ x, List.Mem x c → Eq (marked x) Bool.true) →
    (∀ x, List.Mem x f → Eq (marked x) Bool.false) → goal ms c f
  have nonempty : ∀ {xs : List α} {k : Nat} {P : List α → Prop}, Eq xs.length k.succ →
      (∀ x ys, Eq ys.length k → P (.cons x ys)) → P xs :=
    fun {xs k P} len step =>
      List.rec (motive := fun ys => Eq ys.length k.succ → P ys)
        (fun h => False.elim (Nat.succ_ne_zero _ h.symm))
        (fun x ys _ h => step x ys (Nat.succ.inj h)) xs len
  List.rec (motive := law)
    (fun _ _ c f _ _ => ⟨rfl, (List.length_eq_zero_iff.mp (c.trans List.countP_nil)).symm,
      (List.length_eq_zero_iff.mp (f.trans List.countP_nil)).symm⟩)
    (fun bit ms ih => Bool.rec (motive := fun b => law (.cons b ms))
      (fun c f a b yes no =>
        nonempty (P := fun l => (∀ x, List.Mem x l → Eq (marked x) Bool.false) →
          goal (.cons .false ms) c l) (k := ms.countP Bool.not) (xs := f)
          (b.trans (List.countP_cons_of_pos rfl)) (fun x ys len ok =>
            have head := ok x (.head _)
            have tail := ih c ys (a.trans (List.countP_cons_of_neg Bool.false_ne_true)) len yes
              (fun y h => ok y (.tail x h))
            have split := (split_cons marked x (fillSlots ms c ys)).right head
            ⟨(congrArg (fun b => List.cons b _) head).trans (congrArg (List.cons .false) tail.left),
              split.left.trans tail.right.left,
              split.right.trans (congrArg (List.cons x) tail.right.right)⟩) no)
      (fun c f a b yes no =>
        nonempty (P := fun l => (∀ x, List.Mem x l → Eq (marked x) Bool.true) →
          goal (.cons .true ms) l f) (k := ms.countP id) (xs := c)
          (a.trans (List.countP_cons_of_pos rfl)) (fun x ys len ok =>
            have head := ok x (.head _)
            have tail := ih ys f len (b.trans (List.countP_cons_of_neg Bool.false_ne_true))
              (fun y h => ok y (.tail x h)) no
            have split := (split_cons marked x (fillSlots ms ys f)).left head
            ⟨(congrArg (fun b => List.cons b _) head).trans (congrArg (List.cons .true) tail.left),
              split.left.trans (congrArg (List.cons x) tail.right.left),
              split.right.trans tail.right.right⟩) yes)
      bit) mask core free hc hf hcore hfree

theorem partition_length (marked : α → Bool) (xs : List α) :
    Eq xs.length ((xs.filter marked).length.add (xs.filter (fun a => Bool.not (marked a))).length) :=
  have h : Eq xs.length ((xs.countP marked).add (xs.countP (fun a => Bool.not (marked a)))) :=
    List.length_eq_countP_add_countP marked
  h.trans ((congrArg (fun n => n.add (xs.countP (fun a => Bool.not (marked a))))
    (List.countP_eq_length_filter (p := marked) (l := xs))).trans
      (congrArg (Nat.add _) List.countP_eq_length_filter))

theorem partition_weight (marked : α → Bool) (weight : α → Nat) (xs : List α) :
    Eq (xs.map weight).sum (((xs.filter marked).map weight).sum.add
      ((xs.filter (fun a => Bool.not (marked a))).map weight).sum) :=
  let total := fun s : List α => (s.map weight).sum
  let law := fun s : List α => Eq (total s) ((total (s.filter marked)).add
    (total (s.filter (fun a => Bool.not (marked a)))))
  List.rec (motive := law) rfl (fun x rest ih =>
    let a := total (rest.filter marked)
    let b := total (rest.filter (fun i => Bool.not (marked i)))
    have add : ∀ {c f : List α}, Eq (List.filter marked (.cons x rest)) c →
        Eq (List.filter (fun i => Bool.not (marked i)) (.cons x rest)) f →
        Eq ((weight x).add (a.add b)) ((total c).add (total f)) → law (.cons x rest) :=
      fun {_ f} hc hf h => (congrArg (Nat.add (weight x)) ih).trans (h.trans
        ((congrArg (fun s => (total s).add (total f)) hc.symm).trans
          (congrArg (fun s => (total _).add (total s)) hf.symm)))
    Bool.rec (motive := fun b => Eq (marked x) b → law (.cons x rest))
      (fun h => have e := (split_cons marked x rest).right h
                add e.left e.right (Nat.add_left_comm _ a b))
      (fun h => have e := (split_cons marked x rest).left h
                add e.left e.right (Nat.add_assoc _ a b).symm)
      (marked x) rfl) xs

theorem marked_slot_count (marked : α → Bool) (xs : List α) :
    Eq ((xs.map marked).countP id) (xs.filter marked).length :=
  List.countP_map.trans List.countP_eq_length_filter

end

end Omega.ListSlots
