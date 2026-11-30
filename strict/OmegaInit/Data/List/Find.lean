/-
Copyright (c) 2014 Parikshit Khanna. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Parikshit Khanna, Jeremy Avigad, Leonardo de Moura, Floris van Doorn, Mario Carneiro,
  Kim Morrison, Jannis Limperg
-/
module
prelude
public import OmegaInit.Data.List.Attach
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.Option.Basic
import OmegaInit.Data.Bool
import OmegaInit.SimpLemmas
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Option.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.List.Impl
import OmegaInit.Data.List.Range
import OmegaInit.Data.List.Sublist
import OmegaInit.Data.List.TakeDrop
import OmegaInit.Data.Prod
import OmegaInit.Omega
import OmegaInit.Data.BEq
import OmegaInit.ByCases
import OmegaInit.Data.List.Control
import all OmegaInit.Data.List.Basic
import all OmegaInit.Data.Option.Basic

namespace Omega.List

private theorem findPos {α : Type u} {p : α → Bool} {a : α} {l : List α}
    (h : Eq (p a) Bool.true) : Eq (find? p (cons a l)) (Option.some a) :=
  (find?_cons (a := a) (as := l) (p := p)).trans
    (congrArg (fun value => filter.match_1 (fun _ => Option α) value
      (fun _ => Option.some a) (fun _ => find? p l)) h)

private theorem findNeg {α : Type u} {p : α → Bool} {a : α} {l : List α}
    (h : Not (Eq (p a) Bool.true)) : Eq (find? p (cons a l)) (find? p l) :=
  (find?_cons (a := a) (as := l) (p := p)).trans
    (congrArg (fun value => filter.match_1 (fun _ => Option α) value
      (fun _ => Option.some a) (fun _ => find? p l)) (Bool.eq_false_of_ne_true h))

private theorem findSomePos {α : Type u} {β : Type v} {f : α → Option β} {a : α} {l : List α}
    (h : Eq (Option.isSome (f a)) Bool.true) : Eq (findSome? f (cons a l)) (f a) :=
  (findSome?_cons (a := a) (as := l) (f := f)).trans
    (Option.casesOn (motive := fun value => Eq value.isSome Bool.true →
      Eq (findSome?.match_1 (fun _ => Option β) value Option.some (fun _ => findSome? f l)) value)
      (f a) (fun impossible => False.elim (Bool.false_ne_true (Option.isSome_none.symm.trans impossible)))
      (fun _ _ => Omega.rfl) h)

private theorem findSomeNeg {α : Type u} {β : Type v} {f : α → Option β} {a : α} {l : List α}
    (h : Eq (Option.isNone (f a)) Bool.true) : Eq (findSome? f (cons a l)) (findSome? f l) :=
  (findSome?_cons (a := a) (as := l) (f := f)).trans
    (Option.casesOn (motive := fun value => Eq value.isNone Bool.true →
      Eq (findSome?.match_1 (fun _ => Option β) value Option.some (fun _ => findSome? f l)) (findSome? f l))
      (f a) (fun _ => Omega.rfl)
      (fun _ impossible => False.elim (Bool.false_ne_true (Option.isNone_some.symm.trans impossible))) h)

end Omega.List

port_proof List.find?_cons_of_pos using Omega.List.findPos
port_proof List.find?_cons_of_neg using Omega.List.findNeg
port_proof List.findSome?_cons_of_isSome using Omega.List.findSomePos
port_proof List.findSome?_cons_of_isNone using Omega.List.findSomeNeg
port_proof List.idxOf?_nil by_reflexivity
port_proof List.finIdxOf?_nil by_reflexivity
port_proof List.findIdx?_nil by_reflexivity
port_proof List.findFinIdx?_nil by_reflexivity

port_alternative_proof List.findSome?_guard from OmegaChecks.InitPort.Alternatives.MonadicLists

/- Open. List.isNone_idxOf? would turn logically equivalent nonmembership
statements for two different lists and element types into equal propositions
(ContainerEquality.ofListSearch). The Boolean index search itself is executable. -/

port_private_declaration List.findIdx?_go_succ by_constructive_rules keeping_private_names
port_private_declaration List.findIdx?_go_eq keeping_private_names from OmegaChecks.InitPort.Alternatives.List
port_alternative_proof List.findIdx?_cons from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_private_declaration List.findFinIdx?.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.findFinIdx?.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findFinIdx?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findIdx.go.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.findIdx?.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_go_eq_map_findFinIdx?_go_val._unary by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_go_eq_map_findFinIdx?_go_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_eq_map_findFinIdx?_val by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.idxOf?_cons from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.finIdxOf?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idxOf?_eq_map_finIdxOf?_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx.go.eq_def by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findIdx_cons.findIdx_go_succ._f by_constructive_rules keeping_private_names
port_private_declaration List.findIdx_cons.findIdx_go_succ keeping_private_names from OmegaChecks.InitPort.Alternatives.List
port_proof List.findIdx_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idxOf_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx_eq_getD_findIdx? from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.idxOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_proof List.idxOf_cons_self by_constructive_rules keeping_private_names with_pinned_visibility

port_private_declaration List.filter.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.find?_eq_none by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_eq_some_iff_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_some_iff_findIdx_eq from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.findIdx_le_findIdx from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names

port_alternative_proof List.head?_filter from OmegaChecks.InitPort.Alternatives.ArrayFind by_constructive_rules keeping_private_names
port_private_declaration List.getLast?_filter._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_filter by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.filterMap.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.head?_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getLast?_filterMap._simp_1_1 by_constructive_rules keeping_private_names
port_proof List.getLast?_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findSome?.match_1.splitter by_constructive_rules keeping_private_names
port_proof List.exists_of_findSome?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_eq_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_lt_length_of_exists by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_le_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.not_of_lt_findIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_none_iff from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.findFinIdx?_eq_none_iff from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.finIdxOf?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_of_getElem?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.le_findIdx_of_not by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.findIdx_eq.match_1_1 by_constructive_rules keeping_private_names
port_proof List.findIdx_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_some_iff_getElem from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.findFinIdx?_eq_some_iff._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findFinIdx?_eq_some_iff from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.finIdxOf?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.find?_eq_bind_findIdx?_getElem? from OmegaChecks.InitPort.Alternatives.ArrayFind by_constructive_rules keeping_private_names
port_proof List.find?_eq_getElem?_findIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findFinIdx?_cons from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.find?_eq_map_findFinIdx?_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.find?_filter from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.find?_filterMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findSome?_eq_some_iff from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.find?_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.find?_replicate_of_length_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.find?_replicate_eq_none_iff from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_alternative_proof List.find?_replicate_eq_some_iff from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_private_declaration List.find?_some.match_1_1 by_constructive_rules keeping_private_names
port_definition List.find?_some._f by_constructive_casts with_pinned_visibility
port_proof List.find?_some by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_bind_find?_idxOf? from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.idxOf?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findFinIdx?_singleton._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findFinIdx?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findFinIdx?_subtype._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findFinIdx?_subtype by_constructive_rules keeping_private_names with_pinned_visibility
port_definition List.findIdx?_eq_findSome?_zipIdx.match_1 with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_eq_findSome?_zipIdx from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.findIdx?_eq_fst_find?_zipIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx?_eq_none_of_findIdx?_eq_none by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx_lt_length from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.findIdx?_eq_some_of_exists by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_flatten from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.findIdx?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_isNone from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_alternative_proof List.findIdx?_isSome from OmegaChecks.InitPort.Alternatives.List by_constructive_rules keeping_private_names
port_proof List.findIdx?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx?_subtype from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.findIdx_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.lt_findIdx_of_not by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.lt_findIdx_iff._proof_1 by_constructive_rules keeping_private_names
port_proof List.lt_findIdx_iff._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.lt_findIdx_iff._proof_1_3 by_constructive_rules keeping_private_names
port_private_declaration List.lt_findIdx_iff._proof_1_4 by_constructive_rules keeping_private_names
port_private_declaration List.lt_findIdx_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof List.lt_findIdx_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findIdx_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.findIdx_subtype from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.findSome?_isSome_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.findSome?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.head_filter._proof_1 from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_alternative_proof List.head_filter from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.get_find?_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.get_find?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.idxOf?_eq_none_iff from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_alternative_proof List.idxOf_eq_length from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.idxOf_le_length by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.idxOf_lt_length_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.getElem_idxOf._proof_1_1 by_constructive_rules keeping_private_names
port_proof List.getElem_idxOf by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.idxOf_lt_length_iff from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.finIdxOf?_cons._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.finIdxOf?_cons by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isSome_finIdxOf? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isNone_finIdxOf? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.isNone_findFinIdx? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.isSome_find? from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.isSome_findFinIdx? by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof List.isSome_findSome? from OmegaChecks.InitPort.Alternatives.List.Find by_constructive_rules keeping_private_names
port_proof List.isSome_idxOf? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof List.map_findSome? by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration List.mem_of_find?_eq_some.match_1_1 by_constructive_rules keeping_private_names
port_definition List.mem_of_find?_eq_some._f by_constructive_casts with_pinned_visibility
port_proof List.mem_of_find?_eq_some by_constructive_rules keeping_private_names with_pinned_visibility
