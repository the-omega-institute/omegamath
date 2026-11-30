/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro,
  Kim Morrison
-/
module
prelude
import all OmegaInit.Data.List.BasicAux
public import OmegaInit.Data.List.Control
public import OmegaInit.BinderPredicates
import OmegaInit.Grind.Annotated
import OmegaInit.Data.Option.Lemmas
import OmegaInit.TacticsExtra
import OmegaInit.Grind.Util
import OmegaInit.Data.Fin.Basic
public import OmegaInit.Data.Option.Instances
public import OmegaInit.Data.BEq
import OmegaInit.Control.Id
import OmegaInit.Data.Option.Basic
import OmegaInit.Data.Nat.Internal.Linear
public import OmegaInit.Core
import all OmegaInit.Data.List.Control
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.List.BasicAux
import OmegaInit.PropLemmas
import OmegaInit.SimpLemmas
import OmegaInit.Data.Bool

port_proof List.exists_cons_of_ne_nil
port_proof List.head?_singleton by_reflexivity
port_proof List.tailD_eq_tail?
port_proof List.tail_eq_tailD by_reflexivity
port_proof absurd.congr_simp by_reflexivity
port_proof List.headD.eq_1 by_reflexivity
port_proof List.headD.eq_2 by_reflexivity

@[expose] public section

namespace Omega.List

theorem reverse_singleton {α : Type u_1} {a : α} :
    Eq (reverse (cons a nil)) (cons a nil) := Omega.rfl

theorem reverse_append {α : Type u_1} {as bs : List α} :
    Eq (reverse (List.append as bs)) (List.append (reverse bs) (reverse as)) :=
  List.rec (motive := fun xs => Eq (reverse (List.append xs bs)) (List.append (reverse bs) (reverse xs)))
    (append_nil (reverse bs)).symm
    (fun a xs ih => (reverse_cons (a := a) (as := List.append xs bs)).trans
      ((congrArg (fun zs => List.append zs (cons a nil)) ih).trans
        ((append_assoc (reverse bs) (reverse xs) (cons a nil)).trans
          (congrArg (List.append (reverse bs)) (reverse_cons (a := a) (as := xs)).symm)))) as

theorem reverse_concat {α : Type u_1} {l : List α} {a : α} :
    Eq (reverse (List.append l (cons a nil))) (cons a (reverse l)) := reverse_append

theorem reverse_reverse {α : Type u_1} (as : List α) : Eq (reverse (reverse as)) as :=
  List.rec (motive := fun xs => Eq (reverse (reverse xs)) xs) Omega.rfl
    (fun a xs ih => (congrArg reverse (reverse_cons (a := a) (as := xs))).trans
      (reverse_concat.trans (congrArg (cons a) ih))) as

theorem reverse_eq_iff {α : Type u_1} {as bs : List α} :
    Iff (Eq (reverse as) bs) (Eq as (reverse bs)) :=
  Iff.intro (fun h => (reverse_reverse as).symm.trans (congrArg reverse h))
    (fun h => (congrArg reverse h).trans (reverse_reverse bs))

theorem reverse_inj {α : Type u_1} {xs ys : List α} :
    Iff (Eq (reverse xs) (reverse ys)) (Eq xs ys) :=
  Iff.intro (fun h => (reverse_eq_iff.mp h).trans (reverse_reverse ys)) (congrArg reverse)

theorem reverse_eq_nil_iff {α : Type u_1} {xs : List α} :
    Iff (Eq (reverse xs) nil) (Eq xs nil) := reverse_eq_iff

theorem reverse_ne_nil_iff {α : Type u_1} {xs : List α} :
    Iff (Ne (reverse xs) nil) (Ne xs nil) :=
  Iff.intro (fun h e => h (reverse_eq_nil_iff.mpr e)) (fun h e => h (reverse_eq_nil_iff.mp e))

theorem reverse_eq_cons_iff {α : Type u_1} {xs : List α} {a : α} {ys : List α} :
    Iff (Eq (reverse xs) (cons a ys)) (Eq xs (List.append (reverse ys) (cons a nil))) :=
  Iff.intro (fun h => (reverse_eq_iff.mp h).trans reverse_cons)
    (fun h => reverse_eq_iff.mpr (h.trans reverse_cons.symm))

theorem reverse_eq_append_iff {α : Type u_1} {xs ys zs : List α} :
    Iff (Eq (reverse xs) (List.append ys zs)) (Eq xs (List.append (reverse zs) (reverse ys))) :=
  Iff.intro (fun h => (reverse_eq_iff.mp h).trans reverse_append)
    (fun h => reverse_eq_iff.mpr (h.trans reverse_append.symm))

theorem length_reverse {α : Type u_1} {as : List α} : Eq (length (reverse as)) (length as) :=
  List.rec (motive := fun xs => Eq (length (reverse xs)) (length xs)) Omega.rfl
    (fun a xs ih => (congrArg length (reverse_cons (a := a) (as := xs))).trans
      (length_append.trans ((Nat.add_one (length (reverse xs))).trans (congrArg Nat.succ ih)))) as

theorem length_map {α : Type u_1} {β : Type u_2} {as : List α} (f : α → β) : Eq (length (map f as)) (length as) :=
  List.rec (motive := fun xs => Eq (length (map f xs)) (length xs)) Omega.rfl
    (fun _ _ ih => congrArg Nat.succ ih) as

theorem isEmpty_map {α : Type u_1} {β : Type u_2} {l : List α} {f : α → β} : Eq (isEmpty (map f l)) (isEmpty l) :=
  List.casesOn (motive := fun xs => Eq (isEmpty (map f xs)) (isEmpty xs))
    l Omega.rfl (fun _ _ => Omega.rfl)

theorem map_id'' {α : Type u_1} {f : α → α} (h : ∀ x, Eq (f x) x) (l : List α) : Eq (map f l) l :=
  List.rec (motive := fun xs => Eq (map f xs) xs) Omega.rfl
    (fun x xs ih => (congrArg (cons (f x)) ih).trans (congrArg (fun a => cons a xs) (h x))) l

theorem map_id {α : Type u_1} (l : List α) : Eq (map id l) l := map_id'' (fun _ => Omega.rfl) l

theorem map_append {α : Type u_1} {β : Type u_2} {f : α → β} {l₁ l₂ : List α} :
    Eq (map f (List.append l₁ l₂)) (List.append (map f l₁) (map f l₂)) :=
  List.rec (motive := fun xs => Eq (map f (List.append xs l₂)) (List.append (map f xs) (map f l₂)))
    Omega.rfl (fun a _ ih => congrArg (cons (f a)) ih) l₁

theorem map_map {β : Type u_1} {γ : Type u_2} {α : Type u_3} {g : β → γ} {f : α → β} {l : List α} :
    Eq (map g (map f l)) (map (fun a => g (f a)) l) :=
  List.rec (motive := fun xs => Eq (map g (map f xs)) (map (fun a => g (f a)) xs)) Omega.rfl
    (fun a _ ih => congrArg (cons (g (f a))) ih) l

theorem map_concat {α : Type u_1} {β : Type u_2} {f : α → β} {a : α} {l : List α} :
    Eq (map f (concat l a)) (concat (map f l) (f a)) :=
  List.rec (motive := fun xs => Eq (map f (concat xs a)) (concat (map f xs) (f a)))
    Omega.rfl (fun x _ ih => congrArg (cons (f x)) ih) l

theorem map_reverse {α : Type u_1} {β : Type u_2} {f : α → β} {l : List α} :
    Eq (map f (reverse l)) (reverse (map f l)) :=
  List.rec (motive := fun xs => Eq (map f (reverse xs)) (reverse (map f xs))) Omega.rfl
    (fun a xs ih => (congrArg (map f) (reverse_cons (a := a) (as := xs))).trans
      (map_append.trans ((congrArg (fun ys => List.append ys (cons (f a) nil)) ih).trans reverse_cons.symm))) l

theorem flatten_append {α : Type u_1} {L₁ L₂ : List (List α)} :
    Eq (flatten (List.append L₁ L₂)) (List.append (flatten L₁) (flatten L₂)) :=
  List.rec (motive := fun xs => Eq (flatten (List.append xs L₂)) (List.append (flatten xs) (flatten L₂)))
    Omega.rfl (fun l ls ih => (congrArg (List.append l) ih).trans (append_assoc l (flatten ls) (flatten L₂)).symm) L₁

theorem map_flatten {α : Type u_1} {β : Type u_2} {f : α → β} {L : List (List α)} :
    Eq (map f (flatten L)) (flatten (map (map f) L)) :=
  List.rec (motive := fun ls => Eq (map f (flatten ls)) (flatten (map (map f) ls)))
    Omega.rfl (fun xs _ ih => map_append.trans (congrArg (List.append (map f xs)) ih)) L

theorem flatMap_id {α : Type u_1} {L : List (List α)} : Eq (flatMap id L) (flatten L) :=
  congrArg flatten (map_id L)

theorem flatMap_assoc {α : Type u_1} {β : Type u_2} {γ : Type u_3} {l : List α} {f : α → List β} {g : β → List γ} :
    Eq (flatMap g (flatMap f l)) (flatMap (fun x => flatMap g (f x)) l) :=
  List.rec (motive := fun xs => Eq (flatMap g (flatMap f xs)) (flatMap (fun x => flatMap g (f x)) xs))
    Omega.rfl (fun a _ ih => flatMap_append.trans (congrArg (List.append (flatMap g (f a))) ih)) l

theorem map_flatMap {β : Type u_1} {γ : Type u_2} {α : Type u_3} {f : β → γ} {g : α → List β} {l : List α} :
    Eq (map f (flatMap g l)) (flatMap (fun a => map f (g a)) l) :=
  List.rec (motive := fun xs => Eq (map f (flatMap g xs)) (flatMap (fun a => map f (g a)) xs))
    Omega.rfl (fun a _ ih => map_append.trans (congrArg (List.append (map f (g a))) ih)) l

theorem flatMap_map {α : Type u_1} {β : Type u_2} {γ : Type u_3} (f : α → β) (g : β → List γ) (l : List α) :
    Eq (flatMap g (map f l)) (flatMap (fun a => g (f a)) l) := congrArg flatten map_map

theorem foldl_append {α : Type u_1} {β : Type u_2} {f : β → α → β} {b : β} {l l' : List α} :
    Eq (foldl f b (List.append l l')) (foldl f (foldl f b l) l') :=
  List.rec (motive := fun xs => ∀ acc, Eq (foldl f acc (List.append xs l')) (foldl f (foldl f acc xs) l'))
    (fun _ => Omega.rfl) (fun a _ ih acc => ih (f acc a)) l b

theorem foldr_append {α : Type u_1} {β : Type u_2} {f : α → β → β} {b : β} {l l' : List α} :
    Eq (foldr f b (List.append l l')) (foldr f (foldr f b l') l) :=
  List.rec (motive := fun xs => Eq (foldr f b (List.append xs l')) (foldr f (foldr f b l') xs))
    Omega.rfl (fun a _ ih => congrArg (f a) ih) l

theorem cons_ne_nil {α : Type u_1} (a : α) (l : List α) : Ne (cons a l) nil :=
  fun h => Bool.ne_true_of_eq_false Omega.rfl (congrArg isEmpty h)

theorem cons_inj_right {α : Type u_1} (a : α) {l l' : List α} :
    Iff (Eq (cons a l) (cons a l')) (Eq l l') :=
  Iff.intro (congrArg tail) (congrArg (cons a))

theorem cons_eq_cons {α : Type u_1} {a b : α} {l l' : List α} :
    Iff (Eq (cons a l) (cons b l')) (And (Eq a b) (Eq l l')) :=
  Iff.intro (fun h => And.intro (congrArg (fun xs => headD xs a) h) (congrArg tail h))
    (fun h => (congrArg (fun x => cons x l) h.left).trans (congrArg (cons b) h.right))

theorem singleton_inj {α : Type u_1} {a b : α} : Iff (Eq (cons a nil) (cons b nil)) (Eq a b) :=
  Iff.intro (fun h => (cons_eq_cons.mp h).left) (congrArg (fun x => cons x nil))

theorem append_right_inj {α : Type u_1} {t₁ t₂ : List α} (s : List α) :
    Iff (Eq (List.append s t₁) (List.append s t₂)) (Eq t₁ t₂) :=
  List.rec (motive := fun xs => Iff (Eq (List.append xs t₁) (List.append xs t₂)) (Eq t₁ t₂))
    Iff.rfl (fun a _ ih => Iff.intro (fun h => ih.mp ((cons_inj_right a).mp h))
      (fun h => congrArg (cons a) (ih.mpr h))) s

theorem append_left_inj {α : Type u_1} {s₁ s₂ : List α} (t : List α) :
    Iff (Eq (List.append s₁ t) (List.append s₂ t)) (Eq s₁ s₂) :=
  Iff.intro (fun h => reverse_inj.mp ((append_right_inj (reverse t)).mp
    (reverse_append.symm.trans ((congrArg reverse h).trans reverse_append))))
    (congrArg (fun xs => List.append xs t))

end Omega.List

port_proof List.map_id' using Omega.List.map_id
port_proof List.map_singleton by_reflexivity
port_proof List.flatMap_id' using Omega.List.flatMap_id
port_proof List.flatMap_def by_reflexivity
port_proof List.concat_nil by_reflexivity
port_proof List.concat_cons by_reflexivity

namespace Omega.List

theorem append_eq_nil_iff : Iff (Eq (List.append p q) nil) (And (Eq p nil) (Eq q nil)) :=
  List.casesOn (motive := fun xs => Iff (Eq (List.append xs q) nil) (And (Eq xs nil) (Eq q nil)))
    p (Iff.intro (fun h => And.intro Omega.rfl h) (fun h => h.right))
    (fun a xs => Iff.intro (fun h => False.elim (cons_ne_nil a (List.append xs q) h))
      (fun h => False.elim (cons_ne_nil a xs h.left)))

theorem nil_eq_append_iff : Iff (Eq nil (List.append a b)) (And (Eq a nil) (Eq b nil)) :=
  Iff.intro (fun h => append_eq_nil_iff.mp h.symm) (fun h => (append_eq_nil_iff.mpr h).symm)

theorem eq_nil_of_append_eq_nil {α : Type u_1} {l₁ l₂ : List α} (h : Eq (List.append l₁ l₂) nil) :
    And (Eq l₁ nil) (Eq l₂ nil) := append_eq_nil_iff.mp h

theorem append_ne_nil_of_left_ne_nil {α : Type u_1} {s : List α} (h : Ne s nil) (t : List α) :
    Ne (List.append s t) nil := fun e => h (append_eq_nil_iff.mp e).left

theorem append_ne_nil_of_right_ne_nil {α : Type u_1} {t : List α} (s : List α) :
    Ne t nil → Ne (List.append s t) nil := fun h e => h (append_eq_nil_iff.mp e).right

theorem concat_ne_nil {α : Type u_1} (a : α) (l : List α) : Ne (List.append l (cons a nil)) nil :=
  append_ne_nil_of_right_ne_nil l (cons_ne_nil a nil)

theorem append_right_eq_self {α : Type u_1} {xs ys : List α} :
    Iff (Eq (List.append xs ys) xs) (Eq ys nil) :=
  Iff.intro (fun h => (append_right_inj xs).mp (h.trans (append_nil xs).symm))
    (fun h => (congrArg (List.append xs) h).trans (append_nil xs))

theorem self_eq_append_right {α : Type u_1} {xs ys : List α} :
    Iff (Eq xs (List.append xs ys)) (Eq ys nil) :=
  Iff.intro (fun h => append_right_eq_self.mp h.symm) (fun h => (append_right_eq_self.mpr h).symm)

theorem append_left_eq_self {α : Type u_1} {xs ys : List α} :
    Iff (Eq (List.append xs ys) ys) (Eq xs nil) :=
  Iff.intro (fun h => (append_left_inj ys).mp (h.trans (nil_append ys).symm))
    (fun h => (congrArg (fun l => List.append l ys) h).trans (nil_append ys))

theorem self_eq_append_left {α : Type u_1} {xs ys : List α} :
    Iff (Eq ys (List.append xs ys)) (Eq xs nil) :=
  Iff.intro (fun h => append_left_eq_self.mp h.symm) (fun h => (append_left_eq_self.mpr h).symm)

theorem eq_nil_of_length_eq_zero : Eq (length l) Nat.zero → Eq l nil :=
  List.casesOn (motive := fun xs => Eq (length xs) Nat.zero → Eq xs nil) l
    (fun _ => Omega.rfl) (fun _ xs h => False.elim (Nat.succ_ne_zero (length xs) h))

theorem length_eq_zero_iff : Iff (Eq (length l) Nat.zero) (Eq l nil) :=
  Iff.intro eq_nil_of_length_eq_zero (congrArg length)

theorem isEmpty_iff {α : Type u_1} {l : List α} : Iff (Eq (isEmpty l) Bool.true) (Eq l nil) :=
  List.casesOn (motive := fun xs => Iff (Eq (isEmpty xs) Bool.true) (Eq xs nil)) l
    (Iff.intro (fun _ => Omega.rfl) (fun _ => Omega.rfl))
    (fun a xs => Iff.intro (fun h => False.elim (Bool.ne_true_of_eq_false Omega.rfl h))
      (fun h => False.elim (cons_ne_nil a xs h)))

theorem isEmpty_eq_false_iff {α : Type u_1} {l : List α} : Iff (Eq (isEmpty l) Bool.false) (Ne l nil) :=
  Iff.intro (fun h e => Bool.ne_true_of_eq_false h (isEmpty_iff.mpr e))
    (fun h => Bool.eq_false_of_ne_true (fun e => h (isEmpty_iff.mp e)))

theorem isEmpty_iff_length_eq_zero {α : Type u_1} {l : List α} :
    Iff (Eq (isEmpty l) Bool.true) (Eq (length l) Nat.zero) :=
  Iff.intro (fun h => length_eq_zero_iff.mpr (isEmpty_iff.mp h))
    (fun h => isEmpty_iff.mpr (length_eq_zero_iff.mp h))

theorem reverseAux_reverseAux_nil {α : Type u_1} {as bs : List α} :
    Eq (reverseAux (reverseAux as bs) nil) (reverseAux bs as) :=
  reverseAux_reverseAux.trans (congrArg (reverseAux bs) (reverse_reverse as))

theorem head_eq_of_cons_eq (H : Eq (cons h₁ t₁) (cons h₂ t₂)) : Eq h₁ h₂ := (cons_eq_cons.mp H).left

theorem tail_eq_of_cons_eq (H : Eq (cons h₁ t₁) (cons h₂ t₂)) : Eq t₁ t₂ := (cons_eq_cons.mp H).right

theorem filter_cons_of_pos {α : Type u_1} {p : α → Bool} {a : α} {l : List α} (pa : Eq (p a) Bool.true) :
    Eq (filter p (cons a l)) (cons a (filter p l)) :=
  congrArg (fun bit => Bool.rec (motive := fun _ => List α) (filter p l) (cons a (filter p l)) bit) pa

theorem filter_cons_of_neg {α : Type u_1} {p : α → Bool} {a : α} {l : List α} (pa : Not (Eq (p a) Bool.true)) :
    Eq (filter p (cons a l)) (filter p l) :=
  congrArg (fun bit => Bool.rec (motive := fun _ => List α) (filter p l) (cons a (filter p l)) bit)
    (Bool.eq_false_of_ne_true pa)

/- Open: List.filterMap_eq_filter asks for equality of the two functions before a
list is supplied. The pinned public bodies of filterMap and filter recurse with
different steps. The pointwise agreement follows by list induction and a Boolean
case split, as in OmegaChecks.InitPort.Alternatives.List.filterGuard.
List.filterMap_some_fun, List.map_id_fun, List.map_id_fun' and List.map_const_fun
also compare whole functions. The pinned proofs use funext. List.filterMap_some
and List.map_id give the first two computations on an arbitrary input list. -/
theorem filterMap_cons_some {α : Type u_1} {β : Type u_2} {f : α → Option β} {a : α} {l : List α} {b : β}
    (h : Eq (f a) (Option.some b)) : Eq (filterMap f (cons a l)) (cons b (filterMap f l)) :=
  congrArg (fun o => Option.casesOn (motive := fun _ => List β) o (filterMap f l) (fun x => cons x (filterMap f l))) h

theorem filterMap_cons_none {α : Type u_1} {β : Type u_2} {f : α → Option β} {a : α} {l : List α}
    (h : Eq (f a) Option.none) : Eq (filterMap f (cons a l)) (filterMap f l) :=
  congrArg (fun o => Option.casesOn (motive := fun _ => List β) o (filterMap f l) (fun x => cons x (filterMap f l))) h

theorem filterMap_some {α : Type u_1} {l : List α} : Eq (filterMap Option.some l) l :=
  List.rec (motive := fun xs => Eq (filterMap Option.some xs) xs) Omega.rfl (fun a _ ih => congrArg (cons a) ih) l

end Omega.List

namespace Omega.List

theorem not_mem_nil {α : Type u_1} {a : α} : Not (Mem a nil) :=
  fun h => Mem.rec (motive := fun xs _ => List.casesOn (motive := fun _ => Prop) xs False (fun _ _ => True))
    (fun _ => True.intro) (fun _ {_} _ _ => True.intro) h

theorem mem_cons : Iff ((fun xs x => Mem x xs) (cons b l) a) (Or (Eq a b) (Mem a l)) :=
  Iff.intro (fun h => Mem.rec (motive := fun xs _ =>
    List.casesOn (motive := fun _ => Prop) xs False (fun b ys => Or (Eq a b) (Mem a ys)))
    (fun _ => Or.inl Omega.rfl) (fun _ {_} prev _ => Or.inr prev) h)
    (fun h => h.elim (fun e => Eq.subst (motive := fun x => Mem a (cons x l)) e (Mem.head l))
      (Mem.tail b))

theorem eq_or_mem_of_mem_cons {α : Type u_1} {a b : α} {l : List α} :
    Mem a (cons b l) → Or (Eq a b) (Mem a l) := mem_cons.mp

theorem mem_cons_self {α : Type u_1} {a : α} {l : List α} : Mem a (cons a l) := Mem.head l

theorem mem_cons_of_mem {α : Type u_1} (y : α) {a : α} {l : List α} : Mem a l → Mem a (cons y l) := Mem.tail y

set_option relaxedAutoImplicit true in
theorem mem_append_cons_self : (fun xs x => Mem x xs) (List.append xs (cons a ys)) a := mem_append_right xs mem_cons_self

theorem mem_concat_self {α : Type u_1} {xs : List α} {a : α} : Mem a (List.append xs (cons a nil)) :=
  mem_append_right xs mem_cons_self

theorem mem_append {α : Type u_1} {a : α} {s t : List α} : Iff (Mem a (List.append s t)) (Or (Mem a s) (Mem a t)) :=
  Iff.intro (List.rec (motive := fun xs => Mem a (List.append xs t) → Or (Mem a xs) (Mem a t))
    (fun h => Or.inr h) (fun b _ ih h => (mem_cons.mp h).elim
      (fun e => Or.inl (mem_cons.mpr (Or.inl e)))
      (fun tailMem => (ih tailMem).elim (fun hm => Or.inl (Mem.tail b hm)) Or.inr)) s)
    (fun h => h.elim (mem_append_left t) (mem_append_right s))

theorem mem_singleton {α : Type u_1} {a b : α} : Iff (Mem a (cons b nil)) (Eq a b) :=
  Iff.intro (fun h => (mem_cons.mp h).elim id (fun hm => False.elim (not_mem_nil hm)))
    (fun e => mem_cons.mpr (Or.inl e))

theorem mem_reverse {α : Type u_1} {x : α} {as : List α} : Iff (Mem x (reverse as)) (Mem x as) :=
  List.rec (motive := fun xs => Iff (Mem x (reverse xs)) (Mem x xs)) Iff.rfl
    (fun a xs ih =>
      have transport := reverse_cons (a := a) (as := xs)
      Iff.intro (fun h => (mem_append.mp (Eq.subst (motive := Mem x) transport h)).elim
        (fun hm => Mem.tail a (ih.mp hm)) (fun hm => mem_cons.mpr (Or.inl (mem_singleton.mp hm))))
        (fun h => Eq.subst (motive := Mem x) transport.symm (mem_append.mpr
          ((mem_cons.mp h).elim (fun e => Or.inr (mem_singleton.mpr e)) (fun hm => Or.inl (ih.mpr hm)))))) as

end Omega.List

namespace Omega.List

theorem mem_map {α : Type u_1} {β : Type u_2} {b : β} {f : α → β} {l : List α} :
    Iff (Mem b (map f l)) (Exists (fun a => And (Mem a l) (Eq (f a) b))) :=
  List.rec (motive := fun xs => Iff (Mem b (map f xs)) (Exists (fun a => And (Mem a xs) (Eq (f a) b))))
    (Iff.intro (fun h => False.elim (not_mem_nil h))
      (fun h => h.elim (fun _ hm => False.elim (not_mem_nil hm.left))))
    (fun x xs ih => Iff.intro
      (fun h => (mem_cons.mp h).elim
        (fun e => Exists.intro x (And.intro (Mem.head xs) e.symm))
        (fun hm => (ih.mp hm).elim (fun a ha => Exists.intro a (And.intro (Mem.tail x ha.left) ha.right))))
      (fun h => h.elim (fun a ha => (mem_cons.mp ha.left).elim
        (fun e => mem_cons.mpr (Or.inl (ha.right.symm.trans (congrArg f e))))
        (fun hm => Mem.tail (f x) (ih.mpr (Exists.intro a (And.intro hm ha.right))))))) l

theorem mem_map_of_mem {α : Type u_1} {β : Type u_2} {l : List α} {a : α} {f : α → β} (h : Mem a l) :
    Mem (f a) (map f l) := mem_map.mpr (Exists.intro a (And.intro h Omega.rfl))

theorem mem_flatten {α : Type u_1} {a : α} {L : List (List α)} :
    Iff (Mem a (flatten L)) (Exists (fun l => And (Mem l L) (Mem a l))) :=
  List.rec (motive := fun xs => Iff (Mem a (flatten xs)) (Exists (fun l => And (Mem l xs) (Mem a l))))
    (Iff.intro (fun h => False.elim (not_mem_nil h))
      (fun h => h.elim (fun _ hm => False.elim (not_mem_nil hm.left))))
    (fun xs ls ih => Iff.intro
      (fun h => (mem_append.mp h).elim (fun hm => Exists.intro xs (And.intro (Mem.head ls) hm))
        (fun hm => (ih.mp hm).elim (fun l hl => Exists.intro l (And.intro (Mem.tail xs hl.left) hl.right))))
      (fun h => h.elim (fun l hl => mem_append.mpr ((mem_cons.mp hl.left).elim
        (fun e => Or.inl (Eq.subst (motive := Mem a) e hl.right))
        (fun hm => Or.inr (ih.mpr (Exists.intro l (And.intro hm hl.right)))))))) L

theorem mem_flatMap {α : Type u_1} {β : Type u_2} {f : α → List β} {b : β} {l : List α} :
    Iff (Mem b (flatMap f l)) (Exists (fun a => And (Mem a l) (Mem b (f a)))) :=
  Iff.intro (fun h => (mem_flatten.mp h).elim (fun _ hxs =>
    (mem_map.mp hxs.left).elim (fun a ha => Exists.intro a
      (And.intro ha.left (Eq.subst (motive := Mem b) ha.right.symm hxs.right)))))
    (fun h => h.elim (fun a ha => mem_flatten.mpr
      (Exists.intro (f a) (And.intro (mem_map_of_mem ha.left) ha.right))))

theorem mem_flatMap_of_mem {β : Type u_1} {α : Type u_2} {b : β} {l : List α} {f : α → List β} {a : α}
    (al : Mem a l) (h : Mem b (f a)) : Mem b (flatMap f l) :=
  mem_flatMap.mpr (Exists.intro a (And.intro al h))

theorem foldr_cons_nil {α : Type u_1} {l : List α} : Eq (foldr cons nil l) l :=
  List.rec (motive := fun xs => Eq (foldr cons nil xs) xs) Omega.rfl (fun a _ ih => congrArg (cons a) ih) l

theorem foldr_map {α₁ : Type u_1} {α₂ : Type u_2} {β : Type u_3} {f : α₁ → α₂} {g : α₂ → β → β}
    {l : List α₁} {init : β} : Eq (foldr g init (map f l)) (foldr (fun x y => g (f x) y) init l) :=
  List.rec (motive := fun xs => Eq (foldr g init (map f xs)) (foldr (fun x y => g (f x) y) init xs))
    Omega.rfl (fun a _ ih => congrArg (g (f a)) ih) l

theorem foldl_map {β₁ : Type u_1} {β₂ : Type u_2} {α : Type u_3} {f : β₁ → β₂} {g : α → β₂ → α}
    {l : List β₁} {init : α} : Eq (foldl g init (map f l)) (foldl (fun x y => g x (f y)) init l) :=
  List.rec (motive := fun xs => ∀ acc, Eq (foldl g acc (map f xs)) (foldl (fun x y => g x (f y)) acc xs))
    (fun _ => Omega.rfl) (fun a _ ih acc => ih (g acc (f a))) l init

theorem foldr_flatten {α : Type u_1} {β : Type u_2} {f : α → β → β} {b : β} {L : List (List α)} :
    Eq (foldr f b (flatten L)) (foldr (fun l acc => foldr f acc l) b L) :=
  List.rec (motive := fun ls => Eq (foldr f b (flatten ls)) (foldr (fun l acc => foldr f acc l) b ls))
    Omega.rfl (fun l _ ih => foldr_append.trans (congrArg (fun acc => foldr f acc l) ih)) L

theorem foldl_flatten {β : Type u_1} {α : Type u_2} {f : β → α → β} {b : β} {L : List (List α)} :
    Eq (foldl f b (flatten L)) (foldl (fun acc l => foldl f acc l) b L) :=
  List.rec (motive := fun ls => ∀ acc, Eq (foldl f acc (flatten ls)) (foldl (fun acc l => foldl f acc l) acc ls))
    (fun _ => Omega.rfl) (fun l _ ih acc => foldl_append.trans (ih (foldl f acc l))) L b

theorem foldr_flatMap {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : α → List β} {g : β → γ → γ}
    {l : List α} {init : γ} : Eq (foldr g init (flatMap f l)) (foldr (fun x acc => foldr g acc (f x)) init l) :=
  foldr_flatten.trans foldr_map

theorem foldl_flatMap {α : Type u_1} {β : Type u_2} {γ : Type u_3} {f : α → List β} {g : γ → β → γ}
    {l : List α} {init : γ} : Eq (foldl g init (flatMap f l)) (foldl (fun acc x => foldl g acc (f x)) init l) :=
  foldl_flatten.trans foldl_map

theorem replicate_succ' : Eq (replicate (Nat.succ n) a) (List.append (replicate n a) (cons a nil)) :=
  Nat.rec (motive := fun i => Eq (replicate (Nat.succ i) a) (List.append (replicate i a) (cons a nil)))
    Omega.rfl (fun _ ih => congrArg (cons a) ih) n

theorem reverse_replicate {α : Type u_1} {n : Nat} {a : α} : Eq (reverse (replicate n a)) (replicate n a) :=
  Nat.rec (motive := fun i => Eq (reverse (replicate i a)) (replicate i a)) Omega.rfl
    (fun i ih => reverse_cons.trans ((congrArg (fun xs => List.append xs (cons a nil)) ih).trans
      (replicate_succ' (n := i) (a := a)).symm)) n

theorem replicate_append_replicate : Eq (List.append (replicate n a) (replicate m a)) (replicate (Nat.add n m) a) :=
  Nat.rec (motive := fun i => Eq (List.append (replicate i a) (replicate m a)) (replicate (Nat.add i m) a))
    (congrArg (fun k => replicate k a) (Nat.zero_add m).symm)
    (fun i ih => (congrArg (cons a) ih).trans (congrArg (fun k => replicate k a) (Nat.succ_add i m).symm)) n

theorem map_replicate : Eq ((replicate n a).map f) (replicate n (f a)) :=
  Nat.rec (motive := fun i => Eq (map f (replicate i a)) (replicate i (f a))) Omega.rfl
    (fun _ ih => congrArg (cons (f a)) ih) n

end Omega.List

namespace Omega.List

theorem filter_append {α : Type u_1} {p : α → Bool} (l₁ l₂ : List α) :
    Eq (filter p (List.append l₁ l₂)) (List.append (filter p l₁) (filter p l₂)) :=
  List.rec (motive := fun xs => Eq (filter p (List.append xs l₂)) (List.append (filter p xs) (filter p l₂)))
    Omega.rfl (fun a xs ih =>
      let keep := fun bit xs => Bool.rec (motive := fun _ => List α) xs (cons a xs) bit
      Bool.rec (motive := fun bit => Eq (keep bit (filter p (List.append xs l₂)))
        (List.append (keep bit (filter p xs)) (filter p l₂))) ih (congrArg (cons a) ih) (p a)) l₁

theorem filterMap_append {α : Type u_1} {β : Type u_2} {l l' : List α} {f : α → Option β} :
    Eq (filterMap f (List.append l l')) (List.append (filterMap f l) (filterMap f l')) :=
  List.rec (motive := fun xs => Eq (filterMap f (List.append xs l')) (List.append (filterMap f xs) (filterMap f l')))
    Omega.rfl (fun a xs ih =>
      let prepend := fun (o : Option β) ys => Option.casesOn (motive := fun _ => List β) o ys (fun b => cons b ys)
      Option.casesOn (motive := fun o => Eq (prepend o (filterMap f (List.append xs l')))
        (List.append (prepend o (filterMap f xs)) (filterMap f l'))) (f a) ih (fun b => congrArg (cons b) ih)) l

theorem length_filter_le {α : Type u_1} (p : α → Bool) (l : List α) : Nat.le (length (filter p l)) (length l) :=
  List.rec (motive := fun xs => Nat.le (length (filter p xs)) (length xs)) (Nat.le_refl Nat.zero)
    (fun a xs ih => Bool.rec (motive := fun bit => Nat.le (length (Bool.rec (motive := fun _ => List α)
      (filter p xs) (cons a (filter p xs)) bit)) (Nat.succ (length xs)))
      (Nat.le.step ih) (Nat.succ_le_succ ih) (p a)) l

theorem length_filterMap_le {α : Type u_1} {β : Type u_2} (f : α → Option β) (l : List α) :
    Nat.le (length (filterMap f l)) (length l) :=
  List.rec (motive := fun xs => Nat.le (length (filterMap f xs)) (length xs)) (Nat.le_refl Nat.zero)
    (fun a xs ih => Option.casesOn (motive := fun o => Nat.le (length (Option.casesOn (motive := fun _ => List β)
      o (filterMap f xs) (fun b => cons b (filterMap f xs)))) (Nat.succ (length xs))) (f a)
      (Nat.le.step ih) (fun _ => Nat.succ_le_succ ih)) l

theorem filterMap_flatten {α : Type u_1} {β : Type u_2} {f : α → Option β} {L : List (List α)} :
    Eq (filterMap f (flatten L)) (flatten (map (filterMap f) L)) :=
  List.rec (motive := fun ls => Eq (filterMap f (flatten ls)) (flatten (map (filterMap f) ls))) Omega.rfl
    (fun xs _ ih => filterMap_append.trans (congrArg (List.append (filterMap f xs)) ih)) L

theorem filter_flatten {α : Type u_1} {p : α → Bool} {L : List (List α)} :
    Eq (filter p (flatten L)) (flatten (map (filter p) L)) :=
  List.rec (motive := fun ls => Eq (filter p (flatten ls)) (flatten (map (filter p) ls))) Omega.rfl
    (fun xs ls ih => (filter_append xs (flatten ls)).trans (congrArg (List.append (filter p xs)) ih)) L

theorem exists_mem_of_ne_nil {α : Type u_1} (l : List α) (h : Ne l nil) : Exists (fun x => Mem x l) :=
  List.casesOn (motive := fun xs => Ne xs nil → Exists (fun x => Mem x xs)) l
    (fun e => False.elim (e Omega.rfl)) (fun a xs _ => Exists.intro a (Mem.head xs)) h

theorem length_pos_of_mem {α : Type u_1} {a : α} {l : List α} : Mem a l → Nat.lt Nat.zero (length l) :=
  List.casesOn (motive := fun xs => Mem a xs → Nat.lt Nat.zero (length xs)) l
    (fun h => False.elim (not_mem_nil h)) (fun _ xs _ => Nat.succ_le_succ (Nat.zero_le (length xs)))

theorem length_pos_iff {α : Type u_1} {l : List α} : Iff (Nat.lt Nat.zero (length l)) (Ne l nil) :=
  List.casesOn (motive := fun xs => Iff (Nat.lt Nat.zero (length xs)) (Ne xs nil)) l
    (Iff.intro (fun h => False.elim (Nat.not_succ_le_zero Nat.zero h))
      (fun h => False.elim (h Omega.rfl)))
    (fun a xs => Iff.intro (fun _ => cons_ne_nil a xs) (fun _ => Nat.succ_le_succ (Nat.zero_le (length xs))))

theorem length_pos_iff_exists_mem {α : Type u_1} {l : List α} :
    Iff (Nat.lt Nat.zero (length l)) (Exists (fun a => Mem a l)) :=
  Iff.intro (fun h => exists_mem_of_ne_nil l (length_pos_iff.mp h))
    (fun h => h.elim (fun _ hm => length_pos_of_mem hm))

theorem length_eq_one_iff {α : Type u_1} {l : List α} :
    Iff (Eq (length l) (Nat.succ Nat.zero)) (Exists (fun a => Eq l (cons a nil))) :=
  Iff.intro (List.casesOn (motive := fun xs => Eq (length xs) (Nat.succ Nat.zero) →
      Exists (fun a => Eq xs (cons a nil))) l
    (fun e => False.elim (Nat.succ_ne_zero Nat.zero e.symm))
    (fun a _ h => Exists.intro a (congrArg (cons a) (eq_nil_of_length_eq_zero (Nat.succ.inj h)))))
    (fun h => h.elim (fun _ e => congrArg length e))

end Omega.List

public section
namespace Omega.absurd
export _root_.absurd (congr_simp)
end Omega.absurd

/- Open: List.eq_append_cons_of_mem returns the first occurrence and excludes
the element from the preceding prefix. On [b, a] it distinguishes a = b from
a ≠ b. List.eq_or_ne_mem_of_mem makes the same distinction directly for
membership of a in b :: [a]. This rule is equivalent to equality cases
(FiniteMembership.listMemberIffEqualityCases). In ForkFrame.firstOccurrenceCountermodel,
the second entry at the root becomes equal to the first at a later world, so the
prefix selected at the root cannot keep the requested element absent.
List.eq_replicate_or_eq_replicate_append_cons and List.replicateRecOn
make the same distinction on [a, b]. Their exact converse constructions for
any element type with equality cases are in OmegaChecks.InitBoundaries.FiniteMembership.
List.isEqv_eq identifies the boolean test's truth proposition with list equality.
The comparison gives a zero-axiom logical equivalence pointwise. Equality of
those proposition types is equivalent to cross-type normalization of list
equalities together with its empty/empty and empty/singleton values on PUnit
(ContainerEquality.listComparisonNormalizationIff). -/

port_alternative_proof List.mem_filter from OmegaChecks.InitPort.Alternatives.List
port_alternative_proof List.filter_reverse from OmegaChecks.InitPort.Alternatives.List
port_proof List.forall_mem_cons by_constructive_casts
port_definition List.filter_filter._f by_constructive_casts
port_proof List.filter_filter by_constructive_casts

port_proof List.filter_cons by_constructive_casts
port_proof List.length_filter_eq_length_iff by_constructive_casts
port_definition List.filter_congr._f by_constructive_casts
port_proof List.filter_congr by_constructive_casts
port_alternative_proof List.mem_replicate from OmegaChecks.InitPort.Alternatives.List
port_proof List.eq_of_mem_replicate by_constructive_casts
port_definition List.eq_replicate_of_mem._f by_constructive_casts
port_proof List.eq_replicate_of_mem by_constructive_casts
port_proof List.eq_replicate_iff by_constructive_casts

port_definition List.filter_sublist._f by_constructive_casts
port_proof List.filter_sublist by_constructive_casts

port_proof List.any_map by_constructive_casts
port_proof List.all_map by_constructive_casts
port_proof List.any_append by_constructive_casts
port_proof List.all_append by_constructive_casts

port_proof List.cons_ne_self by_constructive_casts
port_proof List.ne_cons_self by_constructive_casts

namespace Omega.List

private theorem proveProdAppend {α : Type u} [Mul α] [One α]
    [unit : Std.LawfulLeftIdentity (Mul.mul : α → α → α) One.one]
    [assoc : Std.Associative (Mul.mul : α → α → α)] {l₁ l₂ : List α} :
    Eq (prod (List.append l₁ l₂)) (Mul.mul (prod l₁) (prod l₂)) :=
  List.rec (motive := fun xs => Eq (prod (List.append xs l₂)) (Mul.mul (prod xs) (prod l₂)))
    (unit.left_id (prod l₂)).symm
    (fun a xs ih => (congrArg (Mul.mul a) ih).trans (assoc.assoc a (prod xs) (prod l₂)).symm) l₁

private theorem proveProdSingleton {α : Type u} [Mul α] [One α]
    [unit : Std.LawfulRightIdentity (Mul.mul : α → α → α) One.one] {x : α} :
    Eq (prod (cons x nil)) x := unit.right_id x

end Omega.List

port_proof List.prod_append using Omega.List.proveProdAppend
port_proof List.prod_singleton using Omega.List.proveProdSingleton

namespace Omega.List

private theorem proveProdReverse {α : Type u} [One α] [Mul α]
    [assoc : Std.Associative (Mul.mul : α → α → α)]
    [comm : Std.Commutative (Mul.mul : α → α → α)]
    [unit : Std.LawfulLeftIdentity (Mul.mul : α → α → α) One.one] (xs : List α) :
    Eq (prod (reverse xs)) (prod xs) :=
  List.rec (motive := fun ys => Eq (prod (reverse ys)) (prod ys)) Omega.rfl
    (fun a ys ih => (congrArg prod (reverse_cons (a := a) (as := ys))).trans
      (prod_append.trans ((congrArg (Mul.mul (prod (reverse ys)))
        ((comm.comm a One.one).trans (unit.left_id a))).trans
          ((comm.comm (prod (reverse ys)) a).trans (congrArg (Mul.mul a) ih))))) xs

end Omega.List

port_proof List.prod_reverse using Omega.List.proveProdReverse

port_proof List.cons_beq_cons by_reflexivity

port_proof List.foldrM.eq_1 by_reflexivity
port_proof List.foldlM_reverse by_reflexivity
port_proof List.filterMap_reverse by_constructive_casts

port_proof List.nil_eq by_constructive_casts
port_private_declaration List.ext_getElem?.match_1_1
port_definition List.ext_getElem?._f by_constructive_casts
port_proof List.ext_getElem? by_constructive_casts
port_proof List.getElem_set_ne._proof_1 by_constructive_casts
port_private_declaration List.getElem_set_ne.match_1_1
port_definition List.getElem_set_ne._f by_constructive_casts
port_proof List.getElem_set_ne by_constructive_casts
port_private_declaration List.getElem_set_self.match_1_1
port_definition List.getElem_set_self._f by_constructive_casts
port_proof List.getElem_set_self by_constructive_casts
port_private_declaration List.getElem?_reverse'.match_1_1
port_proof List.getElem?_append_left by_constructive_casts
port_definition List.getElem?_reverse'._f by_constructive_casts
port_proof List.getElem?_reverse' by_constructive_casts

port_alternative_proof List.ext_getElem from OmegaChecks.InitPort.Alternatives.Extract
port_proof List.getElem?_reverse by_constructive_casts
port_proof List.getElem_reverse._proof_1 by_constructive_casts
port_proof List.getElem_reverse by_constructive_casts
port_definition List.getElem?_map._f by_constructive_casts
port_proof List.getElem?_map by_constructive_casts
port_proof List.getElem_map by_constructive_casts

port_proof List.length_tail by_constructive_casts
port_proof List.replace_of_not_mem by_constructive_rules

namespace Omega.List

private theorem elemMem {α : Type u} [BEq α] [LawfulBEq α] {a : α} {as : List α} :
    Iff (Eq (elem a as) Bool.true) (Mem a as) :=
  Iff.intro mem_of_elem_eq_true elem_eq_true_of_mem

port_proof List.elem_iff using elemMem

private theorem containsDecideMem {α : Type u} [BEq α] [LawfulBEq α] (a : α) (as : List α) :
    Eq (contains as a) (@Decidable.decide (Mem a as) (instDecidableMemOfLawfulBEq a as)) :=
  Bool.eq_iff_iff.mpr (Iff.intro
    (fun h => @decide_eq_true (Mem a as) (instDecidableMemOfLawfulBEq a as) (elem_iff.mp h))
    (fun h => elem_iff.mpr (@of_decide_eq_true (Mem a as) (instDecidableMemOfLawfulBEq a as) h)))

port_proof List.contains_eq_mem using containsDecideMem

end Omega.List

port_proof List.getElem?_nil by_reflexivity

port_proof List.forall_mem_nil by_constructive_casts

port_proof List.forall_mem_map by_constructive_rules

port_proof List.forall_mem_ne by_constructive_rules

port_proof List.getD_eq_getElem?_getD by_constructive_rules

port_alternative_proof List.mem_filterMap from OmegaChecks.InitPort.Alternatives.List

port_definition List.getElem_of_mem._f by_constructive_casts
port_proof List.getElem_of_mem by_constructive_rules
port_proof List.mem_iff_getElem by_constructive_rules

port_proof List.getElem_replicate by_constructive_rules

port_proof List.mem_singleton_self by_constructive_rules
port_proof List.append_of_mem by_constructive_rules

port_proof List.ne_nil_of_mem by_constructive_rules

namespace Omega.List

private theorem proveSumAppend {α : Type u} [Add α] [Zero α]
    [unit : Std.LawfulLeftIdentity (Add.add : α → α → α) Zero.zero]
    [assoc : Std.Associative (Add.add : α → α → α)] {l₁ l₂ : List α} :
    Eq (sum (List.append l₁ l₂)) (Add.add (sum l₁) (sum l₂)) :=
  List.rec (motive := fun xs => Eq (sum (List.append xs l₂)) (Add.add (sum xs) (sum l₂)))
    (unit.left_id (sum l₂)).symm
    (fun a xs ih => (congrArg (Add.add a) ih).trans (assoc.assoc a (sum xs) (sum l₂)).symm) l₁

private theorem proveSumSingleton {α : Type u} [Add α] [Zero α]
    [unit : Std.LawfulRightIdentity (Add.add : α → α → α) Zero.zero] {x : α} :
    Eq (sum (cons x nil)) x := unit.right_id x

end Omega.List

port_proof List.sum_append using Omega.List.proveSumAppend
port_proof List.sum_singleton using Omega.List.proveSumSingleton

namespace Omega.List

private theorem proveSumReverse {α : Type u} [Zero α] [Add α]
    [assoc : Std.Associative (Add.add : α → α → α)]
    [comm : Std.Commutative (Add.add : α → α → α)]
    [unit : Std.LawfulLeftIdentity (Add.add : α → α → α) Zero.zero] (xs : List α) :
    Eq (sum (reverse xs)) (sum xs) :=
  List.rec (motive := fun ys => Eq (sum (reverse ys)) (sum ys)) Omega.rfl
    (fun a ys ih => (congrArg sum (reverse_cons (a := a) (as := ys))).trans
      (sum_append.trans ((congrArg (Add.add (sum (reverse ys)))
        ((comm.comm a Zero.zero).trans (unit.left_id a))).trans
          ((comm.comm (sum (reverse ys)) a).trans (congrArg (Add.add a) ih))))) xs

end Omega.List

port_proof List.sum_reverse using Omega.List.proveSumReverse

port_proof List.getElem_of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_of_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_one._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_getElem_of_length_eq_one.match_1_1 by_constructive_rules
port_proof List.eq_getElem_of_length_eq_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.singleton_append by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.foldl_assoc.match_1_1 by_constructive_rules keeping_private_names
port_proof List.foldl_assoc._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intercalate_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intercalate_singleton by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.splitAt.go.eq_2 by_reflexivity with_pinned_visibility
port_proof List.splitAt_go by_constructive_rules with_pinned_visibility

port_proof List.getElem?_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.getElem_append._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_two._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_two._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_getElem_of_length_eq_two.match_1_1 by_constructive_rules keeping_private_names
port_proof List.eq_getElem_of_length_eq_two by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_four._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_getElem_of_length_eq_three.match_1_1 by_constructive_rules keeping_private_names
port_proof List.eq_getElem_of_length_eq_three._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_three._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_three._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_three by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_four._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_four._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_getElem_of_length_eq_four.match_1_1 by_constructive_rules keeping_private_names
port_proof List.eq_getElem_of_length_eq_four._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_getElem_of_length_eq_four by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.append_eq_append_iff from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.length_dropLast.match_1_1 by_constructive_rules keeping_private_names
port_proof List.length_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem_dropLast.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem_dropLast._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_tail._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem?_eq_some_iff.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.getElem?_eq_some_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof List.getElem?_eq_some_iff._f by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_iff_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.any_eq_true from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.elem_eq_contains by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.filter.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.contains_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_concat_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_set_ne by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.getElem?_append_right.match_1_1 by_constructive_rules keeping_private_names
port_definition List.getElem?_append_right._f by_constructive_casts with_pinned_visibility
port_proof List.getElem?_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_append by_constructive_rules

port_proof List.getElem?_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_set_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_eq_of_length_le by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.append_inj.match_1_1 by_constructive_rules keeping_private_names
port_definition List.append_inj._f by_constructive_casts with_pinned_visibility
port_proof List.append_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_singleton_inj by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.getLast?_eq_some_getLast.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_eq_some_getLast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast_eq_getElem.match_1 by_constructive_rules keeping_private_names
port_proof List.getLast_eq_getElem._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast_eq_getElem.match_1_1 by_constructive_rules keeping_private_names
port_definition List.getLast_eq_getElem._f by_constructive_casts with_pinned_visibility
port_proof List.getLast_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_eq_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.getLast?_eq_getElem?.match_1_3 by_constructive_rules keeping_private_names
port_proof List.getLast?_eq_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_concat by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.map_eq_nil_iff.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.map_eq_nil_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof List.map_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_congr_left by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.foldl_hom by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.foldl_reverse from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.mem_iff_append.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_iff_append by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.replicate_succ_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replicate_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.foldl_eq_apply_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.prod_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.sum_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.head?_eq_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.head?_eq_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.append_eq_cons_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof List.append_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.cons_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_eq_getElem?_get._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_eq_getElem?_get by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.head?_eq_some_head.match_1_1 by_constructive_rules keeping_private_names
port_proof List.head?_eq_some_head by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_eq_iff_head?_eq_some from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.get_mem.match_1_1 by_constructive_rules keeping_private_names
port_definition List.get_mem._f keeping_private_names with_pinned_visibility
port_proof List.get_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_iff_get.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_iff_get by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_eq_iff_getLast?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.map_inj_right from OmegaChecks.InitPort.Alternatives.ListAttach by_constructive_rules keeping_private_names

port_alternative_proof List.eq_nil_iff_forall_not_mem from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names

port_alternative_proof List.foldl_eq_foldlM from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names

port_private_declaration List.ne_nil_of_length_pos.match_1_1 by_constructive_rules keeping_private_names
port_proof List.ne_nil_of_length_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.exists_of_mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_set by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.reverseAux_eq using Omega.List.reverseAux_eq_append

port_proof List.getLast!_eq_getLast?_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast!_of_getLast?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast!_of_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast!_eq_getElem! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_eq_head?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_eq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.all_eq_true from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.head?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findSome?.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.head?_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_zero_eq_head._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_zero_eq_head by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_ne_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_mem_cons_of_ne_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replace_cons_self by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getElem?_replace from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_proof List.length_replace by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_replace._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getElem_replace from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_proof List.getElem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem_singleton.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem_singleton by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.ext_getElem_iff by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.all_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_eq_some_iff.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.getLast?_eq_some_iff.match_1_3 by_constructive_rules keeping_private_names
port_proof List.getLast?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.head_append_of_ne_nil.match_1_1 by_constructive_rules keeping_private_names
port_proof List.head_append_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_reverse._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_eq_head_reverse._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_eq_head_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast_mem.match_1_1 by_constructive_rules keeping_private_names
port_definition List.getLast_mem._f keeping_private_names with_pinned_visibility
port_proof List.getLast_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_of_head?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_of_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLast?_map from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.head?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_map by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_of_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_inj' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_inj_right' by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.map_const from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names

port_proof List.all_bne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.and_any_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.and_any_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.filterMap.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.filterMap_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_finite_proof List.getLast?_flatMap from OmegaChecks.InitPort.Alternatives.List with_pinned_visibility
private theorem Omega.List.headPresent {α : Type u_1} {l : Omega.List α} :
    Omega.Iff (Omega.Eq l.head?.isSome Omega.Bool.true) (Omega.Ne l Omega.List.nil) :=
  Omega.List.casesOn (motive := fun l : Omega.List α =>
    Omega.Iff (Omega.Eq l.head?.isSome Omega.Bool.true) (Omega.Ne l Omega.List.nil)) l
    (Omega.Iff.intro (fun h => Omega.False.elim (Omega.Bool.false_ne_true h))
      (fun h => Omega.False.elim (h (Omega.Eq.refl _))))
    (fun a xs => Omega.Iff.intro (fun _ => Omega.List.cons_ne_nil a xs) (fun _ => Omega.Eq.refl _))
port_proof List.isSome_head? using Omega.List.headPresent
port_proof List.getLast?_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_dropLast._simp_1_3 by_constructive_rules keeping_private_names
port_private_declaration List.getLast?_dropLast.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.getLast?_dropLast.match_1_5 by_constructive_rules keeping_private_names
port_proof List.getLast?_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_replicate._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_append_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast_dropLast.match_1 by_constructive_rules keeping_private_names
port_proof List.getLast_dropLast._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_eq_any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.contains_iff_exists_mem_beq from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_proof List.contains_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_iff_flatten_eq.match_1_1 by_constructive_rules keeping_private_names
port_definition List.eq_iff_flatten_eq._f by_constructive_casts with_pinned_visibility
port_proof List.eq_iff_flatten_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.exists_mem_iff_exists_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_singleton' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_eq_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldlM_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.foldlM_pure from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.foldl_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldr_eq_foldrM from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.foldr_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldl_rel from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof List.foldrM_pure from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.foldrM_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.foldr_assoc.match_1_1 by_constructive_rules keeping_private_names
port_definition List.foldr_assoc._f keeping_private_names with_pinned_visibility
port_proof List.foldr_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_eq_apply_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_rel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_iff_forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replicate_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_eq_map by_reflexivity with_pinned_visibility
port_proof List.map_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_set by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_or_eq_of_mem_set.match_1_1 by_constructive_rules keeping_private_names
port_definition List.mem_or_eq_of_mem_set._f keeping_private_names with_pinned_visibility
port_proof List.mem_or_eq_of_mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_all_eq_any_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_any_eq_all_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.or_all_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.or_all_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.dropLast_append_of_ne_nil.match_1_1 by_constructive_rules keeping_private_names
port_definition List.dropLast_append_of_ne_nil._f by_constructive_casts with_pinned_visibility
port_proof List.dropLast_append_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.replace_append_left from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_alternative_proof List.replace_append_right from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_alternative_proof List.replace_append from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_proof List.replace_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replace_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverse_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.set_comm.match_1_1 by_constructive_rules keeping_private_names
port_definition List.set_comm._f by_constructive_casts with_pinned_visibility
port_proof List.set_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.set_append_left from OmegaChecks.InitPort.Alternatives.ListModify by_constructive_rules keeping_private_names
port_alternative_proof List.set_append_right from OmegaChecks.InitPort.Alternatives.ListModify by_constructive_rules keeping_private_names
port_alternative_proof List.set_append from OmegaChecks.InitPort.Alternatives.ListModify by_constructive_rules keeping_private_names
port_proof List.set_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.set_set.match_1_1 by_constructive_rules keeping_private_names
port_definition List.set_set._f by_constructive_casts with_pinned_visibility
port_proof List.set_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_getElem_self by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.IsPrefix.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.IsSuffix.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_bne' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.all_eq_false from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.all_eq_not_any_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.foldl_filterMap.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof List.all_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_insert_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_insert_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.all_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_beq' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_eq_not_all_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.any_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_eq_filterMap_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_eq_flatten_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_inj_left' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.append_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.beq_nil_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nil_beq_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat_beq_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.init_eq_of_concat_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.last_eq_of_concat_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.concat_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.cons_append_fun by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.cons_eq_flatten_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.cons_head_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_iff_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.decide_exists_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.decide_forall_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.decide_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_append_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.dropLast_concat_getLast.match_1_1 by_constructive_rules keeping_private_names
port_definition List.dropLast_concat_getLast._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.dropLast_concat_getLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_cons_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.dropLast_replicate.match_1_1 by_constructive_rules keeping_private_names
port_alternative_definition List.dropLast_replicate._f from OmegaChecks.InitPort.Alternatives.List.Endpoints
port_proof List.dropLast_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.dropLast_cons_self_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem_cons_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.elem_eq_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_nil_iff_length_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_nil_of_map_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_nil_or_concat.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.eq_nil_or_concat.match_1_3 by_constructive_rules keeping_private_names
port_definition List.eq_nil_or_concat._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.eq_nil_or_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eq_of_mem_singleton.match_1_1 by_constructive_rules keeping_private_names
port_proof List.eq_of_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eq_or_mem_of_mem_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_cons_of_length_eq_add_one.match_1_1 by_constructive_rules keeping_private_names
port_proof List.exists_cons_of_length_eq_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_cons_of_length_pos.match_1_1 by_constructive_rules keeping_private_names
port_proof List.exists_cons_of_length_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.exists_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_mem_nil.match_1_1 by_constructive_rules keeping_private_names
port_proof List.exists_mem_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_mem_of_length_eq_add_one.match_1_1 by_constructive_rules keeping_private_names
port_proof List.exists_mem_of_length_eq_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_mem_of_length_pos.match_1_1 by_constructive_rules keeping_private_names
port_proof List.exists_mem_of_length_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.exists_of_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.exists_of_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.ext_get by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.ext_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_none_of_filterMap_eq_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_eq_map' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filterMap_filter from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.filterMap_filterMap from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.filterMap_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_length_eq_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_map by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.filterMap_replicate.match_1 with_native_code keeping_private_names with_pinned_visibility
port_private_declaration List.filterMap_replicate.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.filterMap_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_replicate_of_none by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filterMap_replicate_of_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_eq_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_bne_eq_self_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_eq_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filter_filterMap from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.filter_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.filter_replicate from OmegaChecks.InitPort.Alternatives.Extract by_constructive_rules keeping_private_names
port_proof List.filter_replicate_of_neg by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_replicate_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatMap_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.flatten_filter_not_isEmpty.match_1_1 by_constructive_rules keeping_private_names
port_alternative_definition List.flatten_filter_not_isEmpty._f from OmegaChecks.InitPort.Alternatives.List.Endpoints
port_proof List.flatten_filter_not_isEmpty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_filter_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.flatten_ne_nil_iff from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.flatten_replicate_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_replicate_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_replicate_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.flatten_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.foldlRecOn.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.foldlRecOn._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.foldlRecOn keeping_private_names with_pinned_visibility
port_structural_code List.foldlRecOn on_arg 4 keeping_private_names
port_proof List.foldlRecOn_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldlRecOn_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_eq_foldr_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_flip_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_flip_cons_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldl_flip_cons_eq_append' from OmegaChecks.InitPort.Alternatives.ArrayFold by_constructive_rules keeping_private_names
port_alternative_proof List.foldl_ite_left from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_alternative_proof List.foldl_ite_right from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.foldr.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.foldrM_append from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.foldrM_cons from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_definition List.foldrRecOn.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition List.foldrRecOn._f with_native_code keeping_private_names with_pinned_visibility
port_definition List.foldrRecOn keeping_private_names with_pinned_visibility
port_structural_code List.foldrRecOn on_arg 4 keeping_private_names
port_proof List.foldrRecOn_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldrRecOn_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_cons_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_cons_eq_append' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_eq_foldl_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldr_flip_append_eq_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_ne' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.forall_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getD.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getD_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getD_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getD_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem!_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem!_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem!_eq_getElem?_getD.match_1_2 by_constructive_rules keeping_private_names
port_proof List.getElem!_eq_getElem?_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem!_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem!_of_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem!_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_concat_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_eq_some_getElem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_insert_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_insert_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem?_of_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem?_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getElem?_replace_of_ne from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_proof List.getElem?_replicate_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_set_self' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem?_set' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_append_left'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_append_left' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_append_right'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_append_right' by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.getElem_cons.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof List.getElem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_cons_length._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_cons_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_insert_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_insert_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_le_length_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_length_sub_one_eq_getLast._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_length_sub_one_eq_getLast by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getElem_of_append._proof_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.getElem_of_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getElem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getElem_replace_of_ne from OmegaChecks.InitPort.Alternatives.List.Replace by_constructive_rules keeping_private_names
port_private_declaration List.getElem_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast!.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast!.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast!_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_cons_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_eq_getLast.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_eq_getLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_flatten._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_tail.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_append._proof_2 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.getLast_append._proof_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.getLast_append_left._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLast_append_left from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.getLast_append from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.getLast_append_right._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLast_append_right from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.getLast_concat._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast_concat.match_1_1 by_constructive_rules keeping_private_names
port_alternative_definition List.getLast_concat._f from OmegaChecks.InitPort.Alternatives.List.Endpoints
port_proof List.getLast_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_cons_cons._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_cons_cons._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_filterMap_of_eq_some from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.getLast_filterMap_of_eq_some from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_private_declaration List.getLast_filter_of_pos._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.head_filter_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_filter_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_map._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLast_map from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_private_declaration List.getLast_mem_getLast?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast_mem_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_of_getLast?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_mem_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_of_mem_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLast_replicate from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.getLast_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.ne_nil_of_tail_ne_nil from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_private_declaration List.getLast_tail.match_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_cons_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_cons_succ' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.get_mk_zero.match_1_1 by_constructive_rules keeping_private_names
port_proof List.get_mk_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_concat_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_dropLast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_eq_getLast?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.head?_eq_head.match_1_1 by_constructive_rules keeping_private_names
port_proof List.head?_eq_head by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_replace by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head?_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.headD_eq_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.headD_eq_head?_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.headD_map by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_append._proof_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.head_append from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.head_append_left._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_append_right._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_append_right from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.head_dropLast._proof_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.head_dropLast from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.head_eq_getElem from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.head_eq_getLast_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_map from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_private_declaration List.head_mem_head?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.head_mem_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_of_head?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_mem_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_of_mem_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_replace._proof_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.head_replace by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_replicate from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.head_singleton._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.head_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.one_lt_length_of_tail_ne_nil from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_alternative_proof List.head_tail from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.idRun_foldlM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idRun_foldrM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_append_of_mem_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_append_of_not_mem_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_replicate_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.insert_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intercalate.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intercalate_cons_cons_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.intercalate_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEmpty_eq_false_iff_exists_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEmpty_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEmpty_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.isEqv.match_1.splitter._sparseCasesOn_5 by_constructive_rules keeping_private_names
port_private_declaration List.isEqv.match_1.splitter._sparseCasesOn_4 by_constructive_rules keeping_private_names
port_private_declaration List.isEqv.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.isEqv.match_1.eq_3 by_constructive_rules keeping_private_names
port_proof List.isEqv.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isEqv.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reflBEq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.lawfulBEq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.leftpad_prefix by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.leftpad_suffix by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.length_eq_of_beq.match_1_1 by_constructive_rules keeping_private_names
port_alternative_definition List.length_eq_of_beq._f from OmegaChecks.InitPort.Alternatives.List.Endpoints
port_proof List.length_eq_of_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.length_insert_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.length_pos_iff_exists_cons.match_1_1 by_constructive_rules keeping_private_names
port_proof List.length_pos_iff_exists_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_const' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_cons_iff' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.map_filterMap_of_inv from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules keeping_private_names
port_proof List.map_filterMap_some_eq_filter_map_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_filter_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.map_inj from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.map_tail? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.mem_dite_nil_left from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.mem_dite_nil_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_flatten_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_insert_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_insert_self by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.mem_ite_nil_left from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.mem_ite_nil_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_of_mem_cons_of_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof List.mem_of_mem_cons_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_of_mem_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.ne_of_not_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_mem_of_not_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.ne_and_not_mem_of_not_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.ne_nil_iff_exists_cons.match_1_1 by_constructive_rules keeping_private_names
port_proof List.ne_nil_iff_exists_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.ne_nil_of_length_eq_add_one.match_1_1 by_constructive_rules keeping_private_names
port_proof List.ne_nil_of_length_eq_add_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nil_append_fun by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nil_eq_flatten_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.nil_of_isEmpty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replace_replicate_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replace_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.replicate_beq_replicate from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules keeping_private_names
port_proof List.replicate_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replicate_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverse_eq_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.reverse_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_cons_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.set_tail by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.singleton_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.singleton_eq_flatten_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.some_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.some_getElem_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.splitAt.go.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.splitAt.go.match_1.eq_3 by_constructive_rules keeping_private_names
port_private_declaration List.splitAt.go.match_1.splitter._sparseCasesOn_4 by_constructive_rules keeping_private_names
port_private_declaration List.splitAt.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.splitAt.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.splitAt.go.eq_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.tail?_append_of_ne_nil.match_1_1 by_constructive_rules keeping_private_names
port_proof List.tail?_append_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail_append_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail_eq_tail? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.tail_reverse by_constructive_rules keeping_private_names with_pinned_visibility


port_private_declaration List.intercalate_cons_of_ne_nil.match_1_1 by_constructive_rules keeping_private_names
port_proof List.intercalate_cons_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.ne_nil_iff_length_pos by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.map_filterMap from OmegaChecks.InitPort.Alternatives.ListAttach by_constructive_rules
port_alternative_proof List.filter_eq_append_iff from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules
port_alternative_proof List.append_eq_filter_iff from OmegaChecks.InitPort.Alternatives.ListFilter by_constructive_rules

port_private_declaration List.partition.loop.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.partition.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.tailD_map._simp_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.getLastD_mem_cons.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.eq_replicate_or_eq_replicate_append_cons.match_1_3 by_constructive_rules keeping_private_names
port_proof List.eraseDupsBy.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.reverseAux.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.eraseDupsBy.loop.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDupsBy.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eraseDupsBy_loop_cons.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.eraseDupsBy_loop_cons._unary by_constructive_rules keeping_private_names
port_private_declaration List.eraseDupsBy_loop_cons by_constructive_rules keeping_private_names
port_proof List.eraseDupsBy_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.removeAll.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.partition.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDups_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDups_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.getLast.match_1.splitter by_constructive_rules keeping_private_names
port_private_declaration List.partition_eq_filter_filter.aux.match_1 by_constructive_rules keeping_private_names
port_private_declaration List.partition_eq_filter_filter.aux._f by_constructive_rules keeping_private_names
port_private_declaration List.partition_eq_filter_filter.aux by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop.match_1_12 by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop.match_1_10 by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop.match_1_6 by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop.match_1_8 by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop.match_1_4 by_constructive_rules keeping_private_names
port_private_declaration List.mem_eraseDupsBy_loop by_constructive_rules keeping_private_names
port_proof List.getElem_eq_getD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.removeAll_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_reverseAux.match_1_3 by_constructive_rules keeping_private_names
port_proof List.eraseDupsBy.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.mem_eraseDups by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLastD_eq_getLast? by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.flatten.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.getLast_eq_getLastD by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLast!_cons_eq_getLastD by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.getLastD_map from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_private_declaration List.head!_of_head?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.partition.loop.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLastD_concat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDups.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.partition_eq_filter_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.mem_partition from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.tailD_map from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_private_declaration List.eq_replicate_or_eq_replicate_append_cons.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.mem_reverseAux.match_1_1 by_constructive_rules keeping_private_names
port_alternative_proof List.mem_reverseAux from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_proof List.partition.loop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDupsBy_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.getLastD_mem_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.removeAll_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.eraseDups_append.match_1_1 by_constructive_rules keeping_private_names

port_alternative_proof List.cons_removeAll from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.filterMap_replicate_of_isSome from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.contains_replicate from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.filter_removeAll_filter from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules

port_alternative_proof List.filterMap.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.flatten.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.foldr.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.getLast.eq_1 from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.getLast.eq_def from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_alternative_proof List.head!_eq_getElem! from OmegaChecks.InitPort.Alternatives.List.Endpoints by_constructive_rules
port_proof List.head!_of_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.contains_insert by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.eraseDups_append._unary by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.eraseDups_append by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.eq_nil_of_length_eq_zero
port_grind_pattern List.length_pos_of_mem
port_grind_pattern List.get_eq_getElem
port_grind_pattern List.getElem!_eq_getElem?_getD
port_grind_pattern List.getElem?_nil
port_grind_pattern List.getElem_cons
port_grind_pattern List.getElem?_cons
port_grind_pattern List.getElem?_singleton
port_grind_pattern List.getD_eq_getElem?_getD
port_grind_pattern List.not_mem_nil
port_grind_pattern List.mem_cons
port_grind_pattern List.eq_or_mem_of_mem_cons
port_grind_pattern List.contains_iff_mem
port_grind_pattern List.contains_eq_mem
port_grind_pattern List.contains_cons
port_grind_pattern List.nil_of_isEmpty
port_grind_pattern List.any_eq
port_grind_pattern List.all_eq
port_grind_pattern List.set_nil
port_grind_pattern List.set_cons_zero
port_grind_pattern List.set_cons_succ
port_grind_pattern List.getElem_set
port_grind_pattern List.getElem?_set
port_grind_pattern List.mem_or_eq_of_mem_set
port_grind_pattern List.beq_nil_eq
port_grind_pattern List.nil_beq_eq
port_grind_pattern List.cons_beq_cons
port_grind_pattern List.getLast_eq_getElem
port_grind_pattern List.getLast_cons_cons
port_grind_pattern List.getLastD_eq_getLast?
port_grind_pattern List.getLast_singleton
port_grind_pattern List.getLast?_eq_getElem?
port_grind_pattern List.getLast?_cons
port_grind_pattern List.getLast?_concat
port_grind_pattern List.getLast!_eq_getElem!
port_grind_pattern List.head_eq_getElem
port_grind_pattern List.mem_of_mem_head?
port_grind_pattern List.headD_eq_head?_getD
port_grind_pattern List.tailD_eq_tail?
port_grind_pattern List.length_tail
port_grind_pattern List.getElem_tail
port_grind_pattern List.getElem?_tail
port_grind_pattern List.getLast_tail
port_grind_pattern List.cons_head_tail
port_grind_pattern List.length_map
port_grind_pattern List.getElem?_map
port_grind_pattern List.getElem_map
port_grind_pattern List.mem_map
port_grind_pattern List.getLast?_map
port_grind_pattern List.map_map
port_grind_pattern List.filter_cons
port_grind_pattern List.length_filter_le
port_grind_pattern List.mem_filter
port_grind_pattern List.getElem_filter
port_grind_pattern List.getElem?_filter
port_grind_pattern List.filter_map
port_grind_pattern List.filter_append
port_grind_pattern List.filterMap_some
port_grind_pattern List.length_filterMap_le
port_grind_pattern List.filterMap_filterMap
port_grind_pattern List.map_filterMap
port_grind_pattern List.filterMap_map
port_grind_pattern List.mem_filterMap
port_grind_pattern List.filterMap_append
port_grind_pattern List.forall_none_of_filterMap_eq_nil
port_grind_pattern List.mem_append
port_grind_pattern List.getElem_append
port_grind_pattern List.getElem?_append
port_grind_pattern List.head_append_of_ne_nil
port_grind_pattern List.head_append
port_grind_pattern List.head?_append
port_grind_pattern List.tail?_append
port_grind_pattern List.tail_append
port_grind_pattern List.set_append
port_grind_pattern List.map_append
port_grind_pattern List.sum_append
port_grind_pattern List.sum_singleton
port_grind_pattern List.sum_reverse
port_grind_pattern List.prod_append
port_grind_pattern List.prod_singleton
port_grind_pattern List.prod_reverse
port_grind_pattern List.length_flatten
port_grind_pattern List.flatten_singleton
port_grind_pattern List.map_flatten
port_grind_pattern List.filterMap_flatten
port_grind_pattern List.filter_flatten
port_grind_pattern List.flatten_append
port_grind_pattern List.flatMap_def
port_grind_pattern List.mem_flatMap
port_grind_pattern List.head?_flatMap
port_grind_pattern List.mem_replicate
port_grind_pattern List.eq_of_mem_replicate
port_grind_pattern List.getElem_replicate
port_grind_pattern List.getElem?_replicate
port_grind_pattern List.head?_replicate
port_grind_pattern List.filter_replicate
port_grind_pattern List.length_reverse
port_grind_pattern List.mem_reverse
port_grind_pattern List.getElem?_reverse
port_grind_pattern List.getElem_reverse
port_grind_pattern List.reverse_reverse
port_grind_pattern List.getLast?_reverse
port_grind_pattern List.head?_reverse
port_grind_pattern List.filter_reverse
port_grind_pattern List.filterMap_reverse
port_grind_pattern List.reverse_append
port_grind_pattern List.reverse_concat
port_grind_pattern List.reverse_flatMap
port_grind_pattern List.flatMap_reverse
port_grind_pattern List.reverse_replicate
port_grind_pattern List.foldrM_cons
port_grind_pattern List.foldr_cons_eq_append'
port_grind_pattern List.foldl_append
port_grind_pattern List.foldr_append
port_grind_pattern List.foldl_flatten
port_grind_pattern List.foldr_flatten
port_grind_pattern List.foldl_reverse
port_grind_pattern List.foldr_reverse
port_grind_pattern List.foldlRecOn_nil
port_grind_pattern List.foldlRecOn_cons
port_grind_pattern List.foldrRecOn_nil
port_grind_pattern List.foldrRecOn_cons
port_grind_pattern List.head_reverse
port_grind_pattern List.getLast_reverse
port_grind_pattern List.getLast_append
port_grind_pattern List.getLast?_append
port_grind_pattern List.getLast?_flatMap
port_grind_pattern List.getLast?_flatten
port_grind_pattern List.contains_iff_exists_mem_beq
port_grind_pattern List.contains_map
port_grind_pattern List.contains_filter
port_grind_pattern List.contains_filterMap
port_grind_pattern List.contains_append
port_grind_pattern List.contains_flatten
port_grind_pattern List.contains_reverse
port_grind_pattern List.contains_flatMap
port_grind_pattern List.partition_eq_filter_filter
port_grind_pattern List.mem_partition
port_grind_pattern List.length_dropLast
port_grind_pattern List.getElem_dropLast
port_grind_pattern List.getElem?_dropLast
port_grind_pattern List.map_dropLast
port_grind_pattern List.dropLast_append
port_grind_pattern List.dropLast_concat
port_grind_pattern List.dropLast_replicate
port_grind_pattern List.tail_reverse
port_grind_pattern List.any_append
port_grind_pattern List.all_append
port_grind_pattern List.any_flatten
port_grind_pattern List.all_flatten
port_grind_pattern List.any_flatMap
port_grind_pattern List.all_flatMap
port_grind_pattern List.any_reverse
port_grind_pattern List.all_reverse
port_grind_pattern List.length_replace
port_grind_pattern List.getElem?_replace
port_grind_pattern List.getElem_replace
port_grind_pattern List.replace_append
port_grind_pattern List.replace_take
port_grind_pattern List.insert_nil
port_grind_pattern List.contains_insert
port_grind_pattern List.mem_insert_iff
port_grind_pattern List.length_insert
port_grind_pattern List.length_le_length_insert
port_grind_pattern List.length_insert_pos
port_grind_pattern List.getElem?_insert
port_grind_pattern List.getElem_insert
port_grind_pattern List.insert_append
port_grind_pattern List.insert_replicate_self
port_grind_pattern List.removeAll_nil
port_grind_pattern List.cons_removeAll
port_grind_pattern List.removeAll_cons
port_grind_pattern List.eraseDupsBy_nil
port_grind_pattern List.eraseDupsBy_cons
port_grind_pattern List.eraseDups_nil
port_grind_pattern List.eraseDups_cons
port_grind_pattern List.eraseDups_append
