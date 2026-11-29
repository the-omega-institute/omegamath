/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Order.Lemmas

port_proof List.min?_eq_some_min by_constructive_rules
port_proof List.max?_eq_some_max by_constructive_rules

namespace Omega.List

private theorem foldBounds {α : Type u} (op : α → α → α) (rel : α → α → Prop)
    (refl : ∀ a, rel a a) (trans : ∀ {a b c}, rel a b → rel b c → rel a c)
    (left : ∀ a b, rel (op a b) a) (right : ∀ a b, rel (op a b) b) (xs : List α) :
    ∀ acc, And (rel (foldl op acc xs) acc) (∀ a, Mem a xs → rel (foldl op acc xs) a) :=
  List.rec (motive := fun ys => ∀ z, And (rel (foldl op z ys) z)
      (∀ a, Mem a ys → rel (foldl op z ys) a))
    (fun z => ⟨refl z, fun _ h => False.elim (not_mem_nil h)⟩)
    (fun x _ ih z =>
      let tail := ih (op z x)
      ⟨trans tail.left (left z x), fun a mem => (mem_cons.mp mem).elim
        (fun same => same.symm ▸ trans tail.left (right z x)) (tail.right a)⟩) xs

private theorem minBound {α : Type u} [Min α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderMin α]
    {xs : List α} {a : α} (h : Mem a xs) : LE.le (List.min xs (ne_nil_of_mem h)) a :=
  List.casesOn (motive := fun ys => ∀ (m : Mem a ys), LE.le (List.min ys (ne_nil_of_mem m)) a) xs
    (fun m => False.elim (not_mem_nil m))
    (fun b tail m =>
      let bound := foldBounds Min.min (LE.le) Std.le_refl (Std.le_trans)
        (fun x y => ((Std.LawfulOrderInf.le_min_iff _ _ _).mp (Std.le_refl (Min.min x y))).left)
        (fun x y => ((Std.LawfulOrderInf.le_min_iff _ _ _).mp (Std.le_refl (Min.min x y))).right) tail b
      (mem_cons.mp m).elim (fun same => same.symm ▸ bound.left) (bound.right a)) h

private theorem maxBound {α : Type u} [Max α] [LE α] [Std.IsLinearOrder α] [Std.LawfulOrderMax α]
    {xs : List α} {a : α} (h : Mem a xs) : LE.le a (List.max xs (ne_nil_of_mem h)) :=
  List.casesOn (motive := fun ys => ∀ (m : Mem a ys), LE.le a (List.max ys (ne_nil_of_mem m))) xs
    (fun m => False.elim (not_mem_nil m))
    (fun b tail m =>
      let bound := foldBounds Max.max (fun a b => LE.le b a) Std.le_refl (fun h j => Std.le_trans j h)
        (fun x y => ((Std.LawfulOrderSup.max_le_iff _ _ _).mp (Std.le_refl (Max.max x y))).left)
        (fun x y => ((Std.LawfulOrderSup.max_le_iff _ _ _).mp (Std.le_refl (Max.max x y))).right) tail b
      (mem_cons.mp m).elim (fun same => same.symm ▸ bound.left) (bound.right a)) h

end Omega.List

port_proof List.min_le_of_mem using Omega.List.minBound
port_proof List.le_max_of_mem using Omega.List.maxBound
