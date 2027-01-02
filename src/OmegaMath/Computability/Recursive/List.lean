/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.List.Basic
public import OmegaMath.Computability.Recursive.Arithmetic

/-!
Omega original.

Codes of finite lists, and recursion over a list on codes. The value of a recursion over a list is
computed along its final segments, from the empty one to the whole list, so one recursion over the
natural numbers is enough.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing
open Coding (nat)

namespace Coding

/-- Read a list with at most `fuel` entries from its code. -/
def decodeList {X : Type u} (c : Coding X) (fuel : Nat) : Nat → List X :=
  Nat.rec (motive := fun _ => Nat → List X) (fun _ => List.nil)
    (fun _ rest n => Nat.rec (motive := fun _ => List X) List.nil
      (fun m _ => List.cons (c.decode (left m)) (rest (right m))) n) fuel

/-- The code of the empty list is zero, and the code of a longer list is the successor of the number
of the pair of codes of its first entry and of the rest. -/
def list {X : Type u} (c : Coding X) : Coding (List X) :=
  let code : List X → Nat := fun l => List.rec (motive := fun _ => Nat) Nat.zero
    (fun a _ n => (pair (c.code a) n).succ) l
  ⟨code, fun n => c.decodeList n n, fun l =>
    have general : ∀ l fuel, Nat.le (code l) fuel → Eq (c.decodeList fuel (code l)) l := fun l =>
      List.rec (motive := fun l => ∀ fuel, Nat.le (code l) fuel →
          Eq (c.decodeList fuel (code l)) l)
        (fun fuel _ => Nat.rec (motive := fun fuel =>
          Eq (c.decodeList fuel Nat.zero) List.nil) rfl (fun _ _ => rfl) fuel)
        (fun a l ih fuel => Nat.rec (motive := fun fuel => Nat.le (code (List.cons a l)) fuel →
            Eq (c.decodeList fuel (code (List.cons a l))) (List.cons a l))
          (fun le => False.elim (Nat.not_succ_le_zero _ le))
          (fun fuel _ le => Eq.map₂ List.cons
            ((congrArg c.decode (left_pair (c.code a) (code l))).trans (c.decode_code a))
            ((congrArg (c.decodeList fuel) (right_pair (c.code a) (code l))).trans
              (ih fuel (Nat.le_trans (le_pair (c.code a) (code l)).right
                (Nat.le_of_succ_le_succ le))))) fuel) l
    general l (code l) (Nat.le_refl _)⟩

/-- Every natural number is the code of a list, if this holds for the entries. -/
theorem bijective_list {X : Type u} {c : Coding X} (hc : c.Bijective) : c.list.Bijective :=
  have general : ∀ fuel n, Nat.le n fuel → Eq (c.list.code (c.decodeList fuel n)) n := fun fuel =>
    Nat.rec (motive := fun fuel => ∀ n, Nat.le n fuel →
        Eq (c.list.code (c.decodeList fuel n)) n)
      (fun n le => (Nat.le_antisymm le (Nat.zero_le n)).symm)
      (fun fuel ih n => Nat.rec (motive := fun n => Nat.le n fuel.succ →
          Eq (c.list.code (c.decodeList fuel.succ n)) n) (fun _ => rfl)
        (fun n _ le => congrArg Nat.succ ((Eq.map₂ pair (hc (left n))
          (ih (right n) (Nat.le_trans (components_le n).right (Nat.le_of_succ_le_succ le)))).trans
          (pair_unpair n))) n) fuel
  fun n => general n n (Nat.le_refl n)

end Coding

/-- The first entry of a list and the rest, or `none` for the empty list. -/
private def uncons {X : Type u} (l : List X) : Option (Prod X (List X)) :=
  List.rec (motive := fun _ => Option (Prod X (List X))) Option.none
    (fun a l _ => Option.some (Prod.mk a l)) l

/-- A list without its first `n` entries. -/
private def final {X : Type u} (l : List X) (n : Nat) : List X :=
  Nat.rec (motive := fun _ => List X) l (fun _ m => List.tail m) n

private theorem final_cons {X : Type u} (a : X) (l : List X) (n : Nat) :
    Eq (final (List.cons a l) n.succ) (final l n) :=
  Nat.rec (motive := fun n => Eq (final (List.cons a l) n.succ) (final l n)) rfl
    (fun _ ih => congrArg List.tail ih) n

/-- Nothing is left of a list after as many steps as its code. -/
private theorem final_of_code_le {X : Type u} (c : Coding X) (l : List X) :
    ∀ n, Nat.le (c.list.code l) n → Eq (final l n) List.nil :=
  List.rec (motive := fun l => ∀ n, Nat.le (c.list.code l) n → Eq (final l n) List.nil)
    (fun n _ => Nat.rec (motive := fun n => Eq (final List.nil n) List.nil) rfl
      (fun _ ih => congrArg List.tail ih) n)
    (fun a l ih n => Nat.rec (motive := fun n => Nat.le (c.list.code (List.cons a l)) n →
        Eq (final (List.cons a l) n) List.nil)
      (fun le => False.elim (Nat.not_succ_le_zero _ le))
      (fun n _ le => (final_cons a l n).trans (ih n (Nat.le_trans
        (le_pair (c.code a) (c.list.code l)).right (Nat.le_of_succ_le_succ le)))) n) l

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {Z : Type w}
variable {c : Coding X} {d : Coding Y} {e : Coding Z}
include h

/-- A list with a computable first entry and a computable rest is computable. -/
theorem cons {a : X → Y} {l : X → List Y} (ha : Computable C c d a)
    (hl : Computable C c d.list l) : Computable C c d.list (fun x => List.cons (a x) (l x)) :=
  h.some (h.prodMk ha hl)

omit h in
/-- Taking the first entry off a computable list is computable. -/
private theorem computable_uncons {l : X → List Y} (hl : Computable C c d.list l) :
    Computable C c (d.prod d.list).option (fun x => Computability.uncons (l x)) :=
  hl.elim (fun u hu => Exists.intro u (And.intro hu.left (fun x => (hu.right x).trans
    (List.rec (motive := fun l => Eq (d.list.code l)
      ((d.prod d.list).option.code (Computability.uncons l))) rfl (fun _ _ _ => rfl) (l x)))))

/-- A computable list without its first entry is computable. -/
theorem tail {l : X → List Y} (hl : Computable C c d.list l) :
    Computable C c d.list (fun x => List.tail (l x)) :=
  (h.optionCases (s := fun p : Prod X (Prod Y (List Y)) => p.snd.snd)
    (h.constant c d.list List.nil) (h.snd (h.snd (h.identity _))) (computable_uncons hl)).congr
    (fun x => List.rec (motive := fun m => Eq (Option.rec (motive := fun _ => List Y) List.nil
      (fun q => q.snd) (Computability.uncons m)) (List.tail m)) rfl
      (fun _ _ _ => rfl) (l x))

/-- **Recursion over a list with parameters.** The value at the empty list and the step may depend
on a common argument, and the step also on the first entry, the rest of the list and the value at
the rest. -/
theorem listRec {a : X → Z} {s : Prod X (Prod Y (Prod (List Y) Z)) → Z} {l : X → List Y}
    (ha : Computable C c e a) (hs : Computable C (c.prod (d.prod (d.list.prod e))) e s)
    (hl : Computable C c d.list l) :
    Computable C c e (fun x => List.rec (motive := fun _ => Z) (a x)
      (fun b m y => s (Prod.mk x (Prod.mk b (Prod.mk m y)))) (l x)) :=
  let value : X → List Y → Z := fun x m => List.rec (motive := fun _ => Z) (a x)
    (fun b m y => s (Prod.mk x (Prod.mk b (Prod.mk m y)))) m
  let size : X → Nat := fun x => d.list.code (l x)
  -- one step: the value at the final segment after `k` entries from the value one entry later
  let step : Prod X (Prod Nat Z) → Z := fun p =>
    Option.rec (motive := fun _ => Z) (a p.fst)
      (fun q => s (Prod.mk p.fst (Prod.mk q.fst (Prod.mk q.snd p.snd.snd))))
      (Computability.uncons (final (l p.fst) ((size p.fst).sub p.snd.fst.succ)))
  have hsize : Computable C c nat size :=
    hl.elim (fun u hu => Exists.intro u hu)
  have i := h.identity (c.prod (nat.prod e))
  have x := h.fst i
  have hfinal : Computable C (c.prod (nat.prod e)) d.list
      (fun p => final (l p.fst) ((size p.fst).sub p.snd.fst.succ)) :=
    h.natRec (s := fun p => List.tail p.snd.snd) (h.compose hl x)
      (h.tail (h.snd (h.snd (h.identity _))))
      (h.natSub (h.compose hsize x) (h.natSucc (h.fst (h.snd i))))
  have j := h.identity ((c.prod (nat.prod e)).prod (d.prod d.list))
  have args := h.prodMk (h.fst (h.fst j)) (h.prodMk (h.fst (h.snd j))
    (h.prodMk (h.snd (h.snd j)) (h.snd (h.snd (h.fst j)))))
  have hstep : Computable C (c.prod (nat.prod e)) e step :=
    h.optionCases (s := fun p => s (Prod.mk p.fst.fst (Prod.mk p.snd.fst
        (Prod.mk p.snd.snd p.fst.snd.snd))))
      (h.compose ha x)
      (h.compose hs args) (computable_uncons hfinal)
  (h.natRec ha hstep hsize).congr (fun x =>
    let run : Nat → Z := fun n => Nat.rec (motive := fun _ => Z) (a x)
      (fun k y => step (Prod.mk x (Prod.mk k y))) n
    have unfold : ∀ m : List Y, Eq (Option.rec (motive := fun _ => Z) (a x)
        (fun q => s (Prod.mk x (Prod.mk q.fst (Prod.mk q.snd (value x (List.tail m))))))
        (Computability.uncons m)) (value x m) := fun m =>
      List.rec (motive := fun m => Eq (Option.rec (motive := fun _ => Z) (a x)
        (fun q => s (Prod.mk x (Prod.mk q.fst (Prod.mk q.snd (value x (List.tail m))))))
        (Computability.uncons m)) (value x m)) rfl (fun _ _ _ => rfl) m
    have along : ∀ k n, Eq (k.add n) (size x) → Eq (run k) (value x (final (l x) n)) := fun k =>
      Nat.rec (motive := fun k => ∀ n, Eq (k.add n) (size x) →
          Eq (run k) (value x (final (l x) n)))
        (fun n e => (congrArg (value x) (final_of_code_le d (l x) n
          (Nat.le_of_eq (e.symm.trans (Nat.zero_add n))))).symm)
        (fun k ih n e =>
          have before : Eq (run k) (value x (List.tail (final (l x) n))) :=
            ih n.succ ((Nat.succ_add k n).symm.trans e)
          have index : Eq ((size x).sub k.succ) n :=
            (congrArg (fun t : Nat => t.sub k.succ) e.symm).trans (Nat.add_sub_cancel_left k.succ n)
          (Eq.map₂ (fun n y => Option.rec (motive := fun _ => Z) (a x)
            (fun q => s (Prod.mk x (Prod.mk q.fst (Prod.mk q.snd y))))
            (Computability.uncons (final (l x) n))) index before).trans
            (unfold (final (l x) n))) k
    along (size x) Nat.zero (Nat.add_zero _))

end RecursionClosed

end Omega.Computability
