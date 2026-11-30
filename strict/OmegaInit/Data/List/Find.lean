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
