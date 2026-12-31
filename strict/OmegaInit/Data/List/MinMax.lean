/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro
-/
module
prelude
import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Subtype.Order
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.List.Pairwise
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.Subtype.Basic
import OmegaInit.PropLemmas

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

port_proof List.isSome_max?_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.max?_le_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof List.max?_le_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.max?_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof List.max?_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.max?_eq_some_iff from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names
port_proof List.min?.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.le_min?_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof List.le_min?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.min?_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof List.min?_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.min?_eq_some_iff from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names
port_proof List.isSome_min?_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_cons by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.foldl_max by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_min by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.isSome_max?_iff from OmegaChecks.InitPort.Alternatives.ListMinMax by_constructive_rules keeping_private_names
port_alternative_proof List.isSome_min?_iff from OmegaChecks.InitPort.Alternatives.ListMinMax by_constructive_rules keeping_private_names
port_proof List.isSome_max?_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isSome_min?_of_ne_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_replicate by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.max_cons_cons._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_cons_cons._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max_singleton by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.min_eq_get_min?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.min_eq_get_min? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.max_eq_get_max?.match_1_1 by_constructive_rules keeping_private_names
port_proof List.max_eq_get_max? by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.foldl_max_eq_max by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl_min_eq_min by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_max? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_min? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.le_min_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_cons' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_eq_some_iff_legacy by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_replicate_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.max_cons.match_1_1 by_constructive_rules keeping_private_names
port_proof List.max_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_cons_cons_nil._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max_cons_cons_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.max_eq_iff from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names
port_proof List.max_le_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.max_replicate from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names
port_proof List.min.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_cons' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_replicate_of_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.min_cons.match_1_1 by_constructive_rules keeping_private_names
port_proof List.min_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_cons_cons._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_cons_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_cons_cons_nil by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.min_eq_iff from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names
port_proof List.min_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.min_replicate from OmegaChecks.InitPort.Alternatives.SequenceExtrema by_constructive_rules keeping_private_names

port_proof List.max?_eq_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_eq_head? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max_eq_head by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min_eq_head by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.max?_attach by_constructive_rules keeping_private_names
port_private_declaration List.min?_attach by_constructive_rules keeping_private_names
port_proof List.max?_eq_max?_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_eq_min?_attach by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.max?_eq_some_iff_subtype by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.min?_eq_some_iff_subtype by_constructive_rules keeping_private_names with_pinned_visibility

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.min?_nil
port_grind_pattern List.min?_singleton
port_grind_pattern List.min?_eq_none_iff
port_grind_pattern List.isSome_min?_iff
port_grind_pattern List.isSome_min?_of_mem
port_grind_pattern List.min?_replicate_of_pos
port_grind_pattern List.min_singleton
port_grind_pattern List.get_min?
port_grind_pattern List.min_mem
port_grind_pattern List.min_le_of_mem
port_grind_pattern List.min_replicate
port_grind_pattern List.max?_nil
port_grind_pattern List.max?_singleton
port_grind_pattern List.max?_eq_none_iff
port_grind_pattern List.isSome_max?_iff
port_grind_pattern List.isSome_max?_of_mem
port_grind_pattern List.max?_replicate_of_pos
port_grind_pattern List.max_singleton
port_grind_pattern List.get_max?
port_grind_pattern List.max_mem
port_grind_pattern List.le_max_of_mem
port_grind_pattern List.max_replicate
