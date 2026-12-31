/-
Copyright (c) 2015 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module
prelude
import OmegaInit.Data.List.Count
import OmegaInit.Data.Bool
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.List.Erase
public import OmegaInit.Data.List.Attach
import all OmegaInit.Data.List.Attach
import OmegaInit.Data.List.Pairwise
import OmegaInit.PropLemmas
import OmegaInit.Data.List.TakeDrop
public import OmegaInit.Data.List.Lemmas

port_proof List.isEmpty.eq_1 by_reflexivity
port_proof List.isEmpty.eq_2 by_reflexivity

@[expose] public section

namespace Omega.List

protected theorem Perm.refl {α : Type u} (l : List α) : Perm l l :=
  List.rec (motive := fun xs => Perm xs xs) .nil (fun a _ ih => Perm.cons a ih) l

end Omega.List

port_proof List.Perm.rfl
port_proof List.Perm.of_eq
port_proof List.Perm.symm
port_proof List.perm_comm
port_proof List.Perm.congr_left
port_proof List.Perm.congr_right
port_proof List.Perm.swap'
port_proof List.Perm.recOnSwap'

namespace Omega.List

theorem Perm.length_eq {α : Type u} {l₁ l₂ : List α} (p : Perm l₁ l₂) : Eq (length l₁) (length l₂) :=
  Perm.rec (motive := fun xs ys _ => Eq (length xs) (length ys)) Omega.rfl
    (fun _ {_ _} _ ih => congrArg Nat.succ ih) (fun _ _ _ => Omega.rfl)
    (fun {_ _ _} _ _ h₁ h₂ => h₁.trans h₂) p

theorem Perm.append_right {α : Type u} {l₁ l₂ : List α} (t₁ : List α) (p : Perm l₁ l₂) :
    Perm (List.append l₁ t₁) (List.append l₂ t₁) :=
  Perm.rec (motive := fun xs ys _ => Perm (List.append xs t₁) (List.append ys t₁)) (Perm.refl t₁)
    (fun x {_ _} _ ih => Perm.cons x ih) (fun x y l => Perm.swap x y (List.append l t₁))
    (fun {_ _ _} _ _ h₁ h₂ => h₁.trans h₂) p

theorem Perm.append_left {α : Type u} {t₁ t₂ : List α} (l : List α) :
    Perm t₁ t₂ → Perm (List.append l t₁) (List.append l t₂) := fun h =>
  List.rec (motive := fun xs => Perm (List.append xs t₁) (List.append xs t₂)) h
    (fun a _ ih => Perm.cons a ih) l

theorem Perm.append {α : Type u} {l₁ l₂ t₁ t₂ : List α} (p₁ : Perm l₁ l₂) (p₂ : Perm t₁ t₂) :
    Perm (List.append l₁ t₁) (List.append l₂ t₂) :=
  (p₁.append_right t₁).trans (p₂.append_left l₂)

theorem Perm.append_cons {α : Type u} (a : α) {l₁ l₂ r₁ r₂ : List α} (p₁ : Perm l₁ l₂) (p₂ : Perm r₁ r₂) :
    Perm (List.append l₁ (List.cons a r₁)) (List.append l₂ (List.cons a r₂)) := p₁.append (p₂.cons a)

theorem perm_middle {α : Type u} {a : α} {l₁ l₂ : List α} :
    Perm (List.append l₁ (cons a l₂)) (cons a (List.append l₁ l₂)) :=
  List.rec (motive := fun xs => Perm (List.append xs (cons a l₂)) (cons a (List.append xs l₂)))
    Perm.rfl (fun b xs ih => (Perm.cons b ih).trans (Perm.swap a b (List.append xs l₂))) l₁

theorem perm_append_singleton {α : Type u} (a : α) (l : List α) : Perm (List.append l (cons a nil)) (cons a l) :=
  perm_middle.trans (Perm.of_eq (congrArg (cons a) (append_nil l)))

theorem perm_append_comm {α : Type u} {l₁ l₂ : List α} : Perm (List.append l₁ l₂) (List.append l₂ l₁) :=
  List.rec (motive := fun xs => Perm (List.append xs l₂) (List.append l₂ xs))
    (Perm.of_eq (append_nil l₂).symm) (fun x _ ih => (Perm.cons x ih).trans perm_middle.symm) l₁

theorem perm_append_comm_assoc {α : Type u} (l₁ l₂ l₃ : List α) :
    Perm (List.append l₁ (List.append l₂ l₃)) (List.append l₂ (List.append l₁ l₃)) :=
  (Perm.of_eq (append_assoc l₁ l₂ l₃).symm).trans
    ((perm_append_comm.append_right l₃).trans (Perm.of_eq (append_assoc l₂ l₁ l₃)))

theorem concat_perm {α : Type u} (l : List α) (a : α) : Perm (concat l a) (cons a l) :=
  (Perm.of_eq concat_eq_append).trans (perm_append_singleton a l)

theorem reverse_perm {α : Type u} (l : List α) : Perm (reverse l) l :=
  List.rec (motive := fun xs => Perm (reverse xs) xs) .nil (fun a xs ih =>
    (Perm.of_eq reverse_cons).trans ((perm_append_singleton a (reverse xs)).trans (Perm.cons a ih))) l

theorem Perm.map {α : Type u} {β : Type v} (f : α → β) {l₁ l₂ : List α} (p : Perm l₁ l₂) :
    Perm (List.map f l₁) (List.map f l₂) :=
  Perm.rec (motive := fun xs ys _ => Perm (List.map f xs) (List.map f ys)) .nil
    (fun x {_ _} _ ih => Perm.cons (f x) ih) (fun x y xs => Perm.swap (f x) (f y) (List.map f xs))
    (fun {_ _ _} _ _ h₁ h₂ => h₁.trans h₂) p

theorem Perm.eq_nil {α : Type u} {l : List α} (p : Perm l List.nil) : Eq l List.nil := eq_nil_of_length_eq_zero p.length_eq

theorem Perm.nil_eq {α : Type u} {l : List α} (p : Perm List.nil l) : Eq List.nil l := p.symm.eq_nil.symm

theorem perm_nil {α : Type u} {l₁ : List α} : Iff (Perm l₁ nil) (Eq l₁ nil) := Iff.intro Perm.eq_nil Perm.of_eq

theorem nil_perm {α : Type u} {l₁ : List α} : Iff (Perm nil l₁) (Eq l₁ nil) :=
  Iff.intro (fun h => h.symm.eq_nil) (fun e => (Perm.of_eq e).symm)

theorem not_perm_nil_cons {α : Type u} (x : α) (l : List α) : Not (Perm nil (cons x l)) :=
  fun h => cons_ne_nil x l h.symm.eq_nil

theorem not_perm_cons_nil {α : Type u} {l : List α} {a : α} : Not (Perm (cons a l) nil) :=
  fun h => cons_ne_nil a l h.eq_nil

end Omega.List

port_proof List.Perm.mem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.subset by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.perm_inv_core by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.cons_inv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.perm_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.perm_append_left_iff.match_1_1 by_constructive_rules keeping_private_names
port_definition List.perm_append_left_iff._f with_native_code keeping_private_names with_pinned_visibility
port_proof List.perm_append_left_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.Perm.drop from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.perm_append_right_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.Perm.take from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_private_declaration List.foldl.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.foldl.eq_def by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof List.Pairwise.perm from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_alternative_proof List.Perm.pairwise_iff from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names

port_alternative_proof List.Perm.eq_of_pairwise from OmegaChecks.InitPort.Alternatives.List.Sort by_constructive_rules keeping_private_names

port_alternative_proof List.Nodup.length_le_of_subset from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_alternative_proof List.Nodup.perm from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_alternative_proof List.Perm.all_eq from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_alternative_proof List.Perm.any_eq from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_private_declaration List.Perm.contains_eq._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.Perm.contains_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.Perm.filter from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.Perm.countP_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.countP_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.count_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.perm_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.perm_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.eq_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.eqv by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.Perm.flatten._simp_1_2 by_constructive_rules keeping_private_names
port_proof List.Perm.flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.flatMap_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.foldl_eq' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.foldr_eq' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.insert by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.isEmpty_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.nodup by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.nodup_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.pairwise by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.Perm.pmap from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.Perm.prod_nat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.rec_heq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.replicate_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.singleton_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.singleton_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.sizeOf_eq_sizeOf by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.sum_nat by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.Perm.unattach by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.Sublist.exists_perm_append.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.Sublist.exists_perm_append.match_1_9 by_constructive_rules keeping_private_names
port_proof List.Sublist.exists_perm_append by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.instTransPerm with_native_code keeping_private_names with_pinned_visibility
port_proof List.cons_append_cons_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.filter_append_perm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.countP_eq_countP_filter_add by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.exists_perm_sublist.match_1_3 by_constructive_rules keeping_private_names
port_private_declaration List.exists_perm_sublist.match_1_7 by_constructive_rules keeping_private_names
port_private_declaration List.exists_perm_sublist.match_1_1 by_constructive_rules keeping_private_names
port_private_declaration List.exists_perm_sublist.match_1_5 by_constructive_rules keeping_private_names
port_proof List.exists_perm_sublist by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.foldl.eq_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.isSetoid with_native_code keeping_private_names with_pinned_visibility
port_proof List.modifyTailIdx.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.perm_cons_append_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.perm_ext_iff_of_nodup from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.perm_insertIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.perm_insert_swap from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.singleton_perm_singleton by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.List.instTransPerm
attribute [instance] Omega.List.isSetoid

port_proof List.Perm.eraseP by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isPerm.eq_1 by_reflexivity exposing_proof with_pinned_visibility
port_proof List.isPerm.eq_2 by_reflexivity exposing_proof with_pinned_visibility

port_private_declaration List.perm_cons_erase.match_1_1 by_constructive_rules keeping_private_names

namespace Omega.List

private theorem permConsErase {α : Type u_1} [inst : BEq α] [LawfulBEq α]
    {a : α} {l : List α} (h : Membership.mem l a) : Perm l (cons a (Omega.List.erase l a)) :=
  perm_cons_erase.match_1_1 (fun _ => Perm l (cons a (Omega.List.erase l a))) (exists_erase_eq h)
    (fun _ _ _ e₁ e₂ => e₂.symm ▸ e₁.symm ▸ perm_middle)

end Omega.List

port_proof List.perm_cons_erase using Omega.List.permConsErase

port_proof List.Perm.erase by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.cons_perm_iff_perm_erase.match_1_1 by_constructive_rules keeping_private_names

namespace Omega.List

private theorem consPermIffPermErase {α : Type u_1} [inst : BEq α] [LawfulBEq α]
    {a : α} {l₁ l₂ : List α} :
    Iff (Perm (cons a l₁) l₂) (And (Membership.mem l₂ a) (Perm l₁ (Omega.List.erase l₂ a))) :=
  Iff.intro
    (fun h =>
      have m := h.subset mem_cons_self
      And.intro m (h.trans (perm_cons_erase m)).cons_inv)
    (fun h =>
      cons_perm_iff_perm_erase.match_1_1 (fun _ => Perm (cons a l₁) l₂) h
        (fun m p => (p.cons a).trans (perm_cons_erase m).symm))

end Omega.List

port_proof List.cons_perm_iff_perm_erase using Omega.List.consPermIffPermErase

port_alternative_proof List.perm_iff_count from OmegaChecks.InitPort.Alternatives.List.Erase by_constructive_rules keeping_private_names
port_proof List.Perm.count by_constructive_rules keeping_private_names with_pinned_visibility

namespace Omega.List

private theorem isPermIff {α : Type u} [BEq α] [LawfulBEq α] {l₁ l₂ : List α} :
    Iff (Eq (isPerm l₁ l₂) Bool.true) (Perm l₁ l₂) := by
  induction l₁ generalizing l₂ with
  | nil =>
    rw [isPerm.eq_1]
    exact isEmpty_iff.trans nil_perm.symm
  | cons a xs ih =>
    rw [isPerm.eq_2]
    exact Bool.and_eq_true_iff.trans
      ((and_congr contains_iff_mem (ih (l₂ := Omega.List.erase l₂ a))).trans
        cons_perm_iff_perm_erase.symm)

end Omega.List

port_proof List.isPerm_iff using Omega.List.isPermIff

port_direct_simp_rules

port_defeq_tags

port_grind_pattern List.Perm.mem_iff
port_grind_pattern List.Perm.append
port_grind_pattern List.Perm.append_cons
port_grind_pattern List.Perm.filterMap
port_grind_pattern List.Perm.map
port_grind_pattern List.Perm.pmap
port_grind_pattern List.Perm.filter
port_grind_pattern List.Perm.erase
port_grind_pattern List.perm_iff_count
port_grind_pattern List.Perm.count
port_grind_pattern List.Perm.insert
port_grind_pattern List.Perm.nodup_iff
port_grind_pattern List.Perm.sum_nat
port_grind_pattern List.Perm.prod_nat
