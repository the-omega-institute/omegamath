/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Markus Himmel
-/
module

prelude
public import OmegaInit.Data.String.Slice
public import OmegaInit.Data.String.Search
public import OmegaInit.Data.List.SplitOn.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
public import OmegaInit.Data.String.Lemmas.Pattern.Pred
import OmegaInit.Data.String.Termination
import all OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap
import OmegaInit.Data.String.Lemmas.Pattern.Split.Basic
import OmegaInit.Data.String.Lemmas.Pattern.Pred
import OmegaInit.ByCases
import OmegaInit.Data.String.OrderInstances
import OmegaInit.Data.List.SplitOn.Lemmas
import OmegaInit.Data.String.Lemmas.Order

import all OmegaInit.Data.String.Pattern.Pred
import all OmegaInit.Data.String.Pattern.Basic
import all OmegaInit.Data.Iterators.Consumers.Monadic.Loop
import all OmegaInit.Data.String.Search
import all OmegaInit.Data.String.Slice
import OmegaInit.Data.Iterators.Lemmas.Consumers.Collect
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.String.Lemmas.Basic

port_finite_proof String.Slice.toList_splitToSubslice_bool from OmegaChecks.InitPort.Alternatives.StringTransforms
port_private_finite_proof String.Slice.toList_split_bool._simp_1_1
port_finite_proof String.Slice.toList_split_bool
port_finite_proof String.toList_split_bool
port_finite_proof String.Slice.toList_splitToSubslice_prop from OmegaChecks.InitPort.Alternatives.StringTransforms
port_private_finite_proof String.Slice.toList_split_prop._simp_1_1
port_finite_proof String.Slice.toList_split_prop
port_finite_proof String.toList_split_prop

namespace Omega.String.Slice

private theorem splitNextRefl {s : Omega.String.Slice}
    (curr : s.Pos) (h : Omega.Ne curr s.endPos) : Omega.LE.le (curr.next h) (curr.next h) :=
  Omega.Nat.le_refl _

private theorem splitNextBound {s : Omega.String.Slice}
    (f curr : s.Pos) (le : Omega.LE.le f curr) (h : Omega.Ne curr s.endPos) :
    Omega.LE.le f (curr.next h) := Omega.Nat.le_trans le Pos.le_next

port_proof String.Slice.Pattern.Model.split_bool_eq_internal._proof_2 using Omega.String.Slice.splitNextRefl
port_proof String.Slice.Pattern.Model.split_bool_eq_internal._proof_3 using Omega.String.Slice.splitNextBound

set_option backward.privateInPublic true in
private def splitOnBoolStep {s : Omega.String.Slice} (p : Omega.Char → Omega.Bool) (curr : s.Pos)
    (rec : ∀ next : s.Pos, Omega.LT.lt curr next →
      ∀ first : s.Pos, Omega.LE.le first next → Omega.List s.Subslice)
    (first : s.Pos) (le : Omega.LE.le first curr) : Omega.List s.Subslice :=
  Omega.dite (Omega.Eq curr s.endPos) (fun _ => .cons (s.subslice first curr le) .nil)
    (fun more => Omega.ite (Omega.Eq (p (curr.get more)) Omega.Bool.true)
      (.cons (s.subslice first curr le) (rec (curr.next more) Pos.lt_next _ (Pattern.Model.split_bool_eq_internal._proof_2 curr more)))
      (rec (curr.next more) Pos.lt_next first (Pattern.Model.split_bool_eq_internal._proof_3 first curr le more)))

set_option backward.privateInPublic true in
private noncomputable def splitOnBool (p : Omega.Char → Omega.Bool) {s : Omega.String.Slice}
    (first curr : s.Pos) (le : Omega.LE.le first curr) : Omega.List s.Subslice :=
  Omega.WellFounded.fix (C := fun pos => ∀ f : s.Pos, Omega.LE.le f pos → Omega.List s.Subslice)
    (Pos.wellFounded_gt (s := s))
    (fun curr rec first le =>
      Omega.dite (Omega.Eq curr s.endPos) (fun _ => .cons (s.subslice first curr le) .nil)
        (fun more => Omega.ite (Omega.Eq (p (curr.get more)) Omega.Bool.true)
          (.cons (s.subslice first curr le) (rec (curr.next more) Pos.lt_next _ (Pattern.Model.split_bool_eq_internal._proof_2 curr more)))
          (rec (curr.next more) Pos.lt_next first (Pattern.Model.split_bool_eq_internal._proof_3 first curr le more)))) curr first le

private theorem splitBoolProof {p : Omega.Char → Omega.Bool} {s : Omega.String.Slice}
    (f curr : s.Pos) (hle : Omega.LE.le f curr) :
    Omega.Eq (splitOnBool p f curr hle)
      (Omega.dite (Omega.Eq curr s.endPos) (fun _ => .cons (s.subslice f curr hle) .nil)
        (fun h => Omega.ite (Omega.Eq (p (curr.get h)) Omega.Bool.true)
          (.cons (s.subslice f curr hle) (splitOnBool p (curr.next h) (curr.next h) (Pattern.Model.split_bool_eq_internal._proof_2 curr h)))
          (splitOnBool p f (curr.next h) (Pattern.Model.split_bool_eq_internal._proof_3 f curr hle h)))) :=
  Omega.congrArg (fun g => g f hle)
    (Omega.WellFounded.fix_eq (C := fun pos => ∀ first : s.Pos, Omega.LE.le first pos → Omega.List s.Subslice)
      (Pos.wellFounded_gt (s := s)) (splitOnBoolStep p) curr)

public theorem Pattern.Model.split_bool_eq_internal :
    type_of% (private_decl% @Omega.String.Slice.splitBoolProof) := @splitBoolProof

set_option backward.privateInPublic true in
private noncomputable def splitOnDecidablePred (p : Omega.Char → Prop) [Omega.DecidablePred p]
    {s : Omega.String.Slice} (first curr : s.Pos) (le : Omega.LE.le first curr) : Omega.List s.Subslice :=
  splitOnBool (fun c => Omega.Decidable.decide (p c)) first curr le

private theorem splitDecideProof {p : Omega.Char → Prop} [Omega.DecidablePred p]
    {s : Omega.String.Slice} (f curr : s.Pos) (hle : Omega.LE.le f curr) :
    Omega.Eq (splitOnDecidablePred p f curr hle)
      (splitOnBool (fun c => Omega.Decidable.decide (p c)) f curr hle) := Omega.Eq.refl _

public theorem Pattern.Model.split_eq_split_decide :
    type_of% (private_decl% @Omega.String.Slice.splitDecideProof) := @splitDecideProof

attribute [cbv_eval] Pattern.Model.split_bool_eq_internal Pattern.Model.split_eq_split_decide
end Omega.String.Slice

/- String.toList_split_bool, String.toList_split_prop, String.Slice.toList_split_bool,
String.Slice.toList_split_prop, String.Slice.toList_splitToSubslice_bool and
String.Slice.toList_splitToSubslice_prop use Std.Iter.toList in their original types.
The port uses the supplied finite searcher. An unrestricted collector agreeing on all
finite iterators implies limited omniscience (InitBoundaries.Collector.limitedOmniscienceFromCollector).

String.Slice.Pattern.Model.split_bool_eq_internal and split_eq_split_decide have the
same recursive equations for Boolean and decidable character tests. Their original
types use Model.split on arbitrary pattern models. The unrestricted splitter together
with its positive match equation implies weak excluded middle
(InitInventory.SplitPositive.weakEMOfPositive). -/
