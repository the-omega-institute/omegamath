/-
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Kim Morrison
-/

module
prelude
import all OmegaInit.Data.Array.Basic
import OmegaInit.Data.Range.Polymorphic.Basic
import OmegaInit.Data.Array.Count
import OmegaInit.Data.Array.OfFn
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Bool
import OmegaInit.ByCases
import OmegaInit.Grind.Util
import OmegaInit.Data.List.TakeDrop
public import OmegaInit.Data.List.MapIdx
public import OmegaInit.Data.Vector.Basic
import all OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Array.Nat
import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.List.BasicAux
import OmegaInit.Omega

port_proof Vector.eq_mk by_constructive_casts
port_proof Vector.toArray_inj by_constructive_casts

namespace Omega.Vector

private theorem foldedReplicas {α : Type u} (n m : Nat) (a : α) (k : Nat) :
    Eq (List.foldl Array.append (Array.replicate k a) (List.replicate n (Array.replicate m a)))
      (Array.replicate (Nat.add k (Nat.mul n m)) a) :=
  Nat.rec (motive := fun n => ∀ k,
    Eq (List.foldl Array.append (Array.replicate k a) (List.replicate n (Array.replicate m a)))
      (Array.replicate (Nat.add k (Nat.mul n m)) a))
    (fun k => congrArg (fun z => Array.replicate (Nat.add k z) a) (Nat.zero_mul m).symm)
    (fun j ih k =>
      let combine : Eq ((Array.replicate k a).append (Array.replicate m a)) (Array.replicate (Nat.add k m) a) :=
        Array.ext' (Array.toList_append.trans List.replicate_append_replicate)
      (congrArg (fun v => List.foldl Array.append v (List.replicate j (Array.replicate m a))) combine).trans
        ((ih (Nat.add k m)).trans (congrArg (fun z => Array.replicate z a)
          ((Nat.add_assoc k m _).trans (congrArg (Nat.add k) ((Nat.add_comm m _).trans (Nat.succ_mul j m).symm)))))) n k

private theorem rowsOfOneValue {α : Type u} {β : Type v} (f : α → β) (a : α) (n : Nat) :
    Eq (List.map f (List.replicate n a)) (List.replicate n (f a)) :=
  Nat.rec (motive := fun n => Eq (List.map f (List.replicate n a)) (List.replicate n (f a))) rfl
    (fun _ ih => congrArg (List.cons (f a)) ih) n

private theorem repeatedRows {n m : Nat} {α : Type u} {a : α} :
    Eq (flatten (replicate n (replicate m a))) (replicate (Nat.mul n m) a) :=
    let outer := (replicate n (replicate m a)).toArray
    let mapped := outer.map Vector.toArray
    let expose := (Array.foldl_toList (xs := mapped) (init := Array.empty) Array.append).symm
    let rows := (Array.toList_map (xs := outer) (f := Vector.toArray)).trans
      (rowsOfOneValue Vector.toArray (replicate m a) n)
    toArray_inj.mp ((expose.trans (congrArg (List.foldl Array.append Array.empty) rows)).trans
      ((foldedReplicas n m a 0).trans (congrArg (fun z => Array.replicate z a) (Nat.zero_add _))))

end Omega.Vector

port_proof Vector.flatten_replicate_replicate using Omega.Vector.repeatedRows

namespace Omega.Vector

private theorem singletonRows {n : Nat} {α : Type u} {a : α} :
    Eq (flatten (replicate n (replicate 1 a))) (Vector.cast (Nat.mul_one n).symm (replicate n a)) :=
  toArray_inj.mp ((congrArg Vector.toArray (flatten_replicate_replicate (n := n) (m := 1) (a := a))).trans
    (congrArg (fun k => Array.replicate k a) (Nat.mul_one n)))

private theorem replicateFold {α : Type u} {β : Type v} (f : α → Array β) (n : Nat) (a : α)
    (acc : Array β) :
    Eq (List.foldl (fun ys x => Array.append ys (f x)) acc (List.replicate n a))
      (List.foldl Array.append acc (List.replicate n (f a))) :=
  Nat.rec (motive := fun n => ∀ acc : Array β,
    Eq (List.foldl (fun ys x => Array.append ys (f x)) acc (List.replicate n a))
      (List.foldl Array.append acc (List.replicate n (f a))))
    (fun _ => rfl) (fun _ ih acc => ih (acc.append (f a))) n acc

private theorem mappedReplicas {α : Type u} {β : Type v} {m n : Nat} {a : α} {f : α → Vector β m} :
    Eq ((replicate n a).flatMap f) (flatten (replicate n (f a))) :=
  let source := (replicate n a).toArray
  let target := (replicate n (f a)).toArray
  let lhs := (Array.foldl_toList (xs := source) (init := Array.empty)
    (fun acc a => Array.append acc (f a).toArray)).symm
  let rhs := (Array.foldl_toList (xs := target.map Vector.toArray) (init := Array.empty) Array.append).symm
  let rows := (Array.toList_map (xs := target) (f := Vector.toArray)).trans
    (rowsOfOneValue Vector.toArray (f a) n)
  toArray_inj.mp ((lhs.trans (replicateFold (fun a => (f a).toArray) n a Array.empty)).trans
    (rhs.trans (congrArg (List.foldl Array.append Array.empty) rows)).symm)

end Omega.Vector

port_proof Vector.flatMap_singleton'._proof_1 by_constructive_casts
port_proof Vector.flatten_replicate_singleton using Omega.Vector.singletonRows
port_proof Vector.flatMap_replicate using Omega.Vector.mappedReplicas

namespace Omega.Vector
private theorem quotientBound {m n i : Nat} (h : Nat.lt i (Nat.mul n m)) : Nat.lt (Nat.div i m) n :=
  (Nat.div_lt_iff_lt_mul (Nat.pos_of_lt_mul_left h)).mpr h

private theorem flatMapBound {n m i : Nat} (h : Nat.lt i (Nat.mul n m)) : Nat.lt (Nat.div i m) n :=
  quotientBound h
end Omega.Vector
port_proof Vector.getElem_flatten._proof_1 using Omega.Vector.quotientBound
port_proof Vector.getElem_flatMap._proof_1 using Omega.Vector.flatMapBound
port_alternative_proof Vector.getElem_flatten from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.getElem_flatMap from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.getElem?_flatten from OmegaChecks.InitPort.Alternatives.VectorNested
port_alternative_proof Vector.getElem?_flatMap from OmegaChecks.InitPort.Alternatives.VectorNested

/- `Vector.eq_or_ne_mem_of_mem` applied to the first element of #[a,b]
gives a = b ∨ a ≠ b. Conversely, splitting on a = b gives the membership rule.
`Vector.eq_push_append_of_mem` gives the same split by finding the first a in
#[b,a]. Conversely, the array decomposition gives the two vectors of the
required lengths. FiniteMembership.vectorMemberIffEqualityCases and
FiniteMembership.firstVectorMemberIffEqualityCases prove both equivalences in
OmegaChecks.InitInventory.FiniteCollectionLogic. -/

/- `Vector.isEqv_eq` compares propositions by equality. Its original type
is equivalent to identifying logically equivalent vector equalities across
lawful BEq types in one universe, together with two concrete proposition
equalities. The positive test compares #[none] with itself and the negative
test compares #[none] with #[some PUnit.unit], both as singleton vectors.
ContainerEquality.vectorComparisonNormalizationIff in
OmegaChecks.InitInventory.EqualityNormalization proves both directions. -/

/- The official `Vector.instDecidableExistsVectorSucc` decides existence from a
decision of universal absence. Even for singleton vectors over `PUnit`, a constant
predicate `p ∨ ¬p` would give excluded middle for every proposition. The exact
equivalence at every universe is `nonemptyDeciderIffExcludedMiddle`
in `OmegaChecks.InitInventory.FiniteCollectionLogic`. -/

/- `Vector.allM_toList`, `Vector.findM?_toList` and `Vector.findSomeM?_toList`
each require exactly the corresponding array conversion at the vector law's
universes. Every array projects from a vector of its size. The equivalences are
in `OmegaChecks.InitBoundaries.MonadicTraversal.VectorSearch`. -/

port_alternative_proof Vector.toArray_beq_toArray from OmegaChecks.InitPort.Alternatives.VectorNested

namespace Omega.Vector
private theorem entriesDetermine {α : Type u} {n : Nat} {xs ys : Vector α n}
    (entry : ∀ (i : Nat) (h : Nat.lt i n), Eq
      (@GetElem.getElem _ _ _ _ instGetElemNatLt xs i h)
      (@GetElem.getElem _ _ _ _ instGetElemNatLt ys i h)) : Eq xs ys :=
  toArray_inj.mp (Array.ext (xs.size_toArray.trans ys.size_toArray.symm)
    (fun i hx _ => entry i (Eq.subst (motive := Nat.lt i) xs.size_toArray hx)))
end Omega.Vector
port_proof Vector.ext using Omega.Vector.entriesDetermine
private theorem Omega.Vector.ltArraySize {α : Type u} {n : Omega.Nat} {xs : Omega.Array α}
    {size : Omega.Eq xs.size n} {i : Omega.Nat} (h : Omega.Nat.lt i n) : Omega.Nat.lt i xs.size :=
  Omega.Eq.subst (motive := Omega.Nat.lt i) size.symm h

port_proof Vector.getElem_mk._proof_2 using Omega.Vector.ltArraySize
port_alternative_proof Vector.mk_isEqv_mk from OmegaChecks.InitPort.Alternatives.VectorNested

port_proof Vector.eraseIdx_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.insertIdx_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.insertIdx_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx_mk._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.cast_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_append_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mem_mk.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.mem_mk by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Vector.extract_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_extract._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_extract._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.vector_mk_replicate._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_eq_mk_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_cast._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_cast._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_reverse._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_reverse._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.set_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.set_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_mk._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Vector.prod_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_eq_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldlM_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldlM_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.prod_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.prod_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.prod_reverse._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.prod_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.sum_reverse._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.sum_reverse by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Vector.mem_toList_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eraseIdx_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility

port_alternative_proof Vector.all_congr from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.any_congr from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_map_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_id by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.map_inj_right from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.map_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_push_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_of_back? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.find?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_congr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mem_of_getElem?.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.mem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_eq_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.map_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.map_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdx_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdx_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapIdx_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.back_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.back_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.zipIdx_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_inj._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.append_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_eq_of_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_eq_of_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_eq_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_pop._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_pop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_pop'._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_pop'._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_pop' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_push_eq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_push_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_push_lt._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_push_lt._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_push_lt._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_push_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.push_pop_back._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.push_pop_back by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mem_iff_getElem.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.mem_iff_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_zipWith_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.getElem_zipWith from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.mk_zip_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.unzip_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.unzip_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.count_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_iff_getElem? by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Vector.findSome?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRev?_eq_findSome?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSome?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSome?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.find?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRev?_eq_find?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.countP_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.count_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forIn'_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.cast_rfl by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Array.toVector_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.vector_mk_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.allM_congr from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.allM_eq_not_anyM_not from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules keeping_private_names
port_proof Vector.allM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.allM_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_bne by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.all_bne' from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.all_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_iff_forall by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.all_eq from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.all_eq_true' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.instDecidableForallForallMemOfDecidablePred._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableForallForallMemOfDecidablePred with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Vector.all_eq' from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.all_eq_false from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.all_eq_false' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_eq_not_any_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_eq_true_iff_forall_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.all_flatMap from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_alternative_proof Vector.all_flatten from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.all_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.replicate_succ'._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.replicate_succ'._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_succ' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.all_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.and_any_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.and_any_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.anyM_congr from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.anyM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.anyM_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.anyM_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.any_beq' from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.any_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_iff_exists by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_eq_false by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_eq_false' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_eq_true' by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.instDecidableExistsAndMemOfDecidablePred.match_1 by_constructive_rules keeping_private_names
port_proof Vector.instDecidableExistsAndMemOfDecidablePred._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableExistsAndMemOfDecidablePred with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.any_eq' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.any_eq_not_all_not from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.any_flatMap from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_alternative_proof Vector.any_flatten from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.any_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.any_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_assoc._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.append_assoc._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_assoc_symm._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.append_assoc_symm._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_assoc_symm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_eq_append_iff._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.append_eq_append_iff._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_eq_append_iff._proof_3 by_constructive_rules keeping_private_names
port_proof Vector.append_eq_append_iff._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_eq_append_iff._proof_5 by_constructive_rules keeping_private_names
port_proof Vector.append_eq_append_iff._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_eq_append_iff._proof_7 by_constructive_rules keeping_private_names
port_proof Vector.append_eq_append_iff._proof_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.append_eq_append_iff from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.map_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten_append._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatten_append from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.append_flatten._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.append_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.append_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_left_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.append_reverse._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.append_reverse._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.append_right_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back!_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_eq_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_eq_none_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.back?_eq_some_iff._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.back?_eq_some_iff._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_eq_some_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.back?_flatMap from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatMap_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_id by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.back?_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.back?_isSome by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_append._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_append_of_neZero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.back_eq_getElem._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.back_eq_getElem._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_eq_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.back_pop._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.back_pop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.back_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.cast_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.cast_eq_cast._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.cast_eq_cast._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.cast_eq_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.cast_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_eq_any_beq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_eq_true_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_of_contains_eq_true by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_iff_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableMemOfLawfulBEq with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.contains_eq_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.contains_iff_exists_mem_beq from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.contains_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.contains_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.countP_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.countP_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.count_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.decide_exists_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.decide_forall_mem from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.drop_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.drop_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.empty_append._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.empty_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.empty_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.empty_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_empty_of_size_eq_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.eq_iff_flatten_eq from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_of_mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_of_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eq_replicate_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eraseIdx!.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eraseIdx!_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.eraseIdx.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.exists_mem_empty.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.exists_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_mem_iff_exists_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_eq_nil_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_mem_of_size_pos by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mem_flatMap.match_1_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.mem_flatMap.match_1_4 by_constructive_rules keeping_private_names
port_proof Vector.mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_of_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_of_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_of_mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.exists_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.ext_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.extract_empty._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.extract_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.extract_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.extract_size._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.extract_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.finIdxOf?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.finIdxOf?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.finIdxOf?_toList._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.finIdxOf?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.find?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.find?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findFinIdx?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findFinIdx?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findFinIdx?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findM?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findM?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRev?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRev?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRev?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRevM?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findRevM?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSome?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeM?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeM?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRev?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRev?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRev?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRevM?_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.findSomeRevM?_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.firstM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_append._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_assoc._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatMap_assoc from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatMap_empty._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatMap_id' from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatMap_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_push._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten_singleton._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_singleton' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatMap_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.flatten_flatten._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatten_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatten_push._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatten_push from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatten_replicate_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.flatten_reverse from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.flatten_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldlM_append from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldlM_empty by_reflexivity with_pinned_visibility
port_proof Vector.foldlM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldlM_pure by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldlM_push from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_alternative_proof Vector.foldlM_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldl_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldl_append from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldl_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.foldl_eq_apply_foldr._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.foldrM_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldrM_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.foldl_eq_apply_foldr._simp_1_2 by_constructive_rules keeping_private_names
port_proof Vector.foldl_eq_apply_foldr by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_eq_foldlM by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldr_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_alternative_proof Vector.foldl_eq_foldr_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldl_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldl_flatten from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldl_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldl_rel by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldl_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldl_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldrM_append from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldrM_empty by_reflexivity with_pinned_visibility
port_proof Vector.foldrM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldrM_pure by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldrM_push from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_alternative_proof Vector.foldrM_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldr_add_const by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldr_append from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldr_assoc by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.foldr_eq_apply_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.foldr_eq_apply_foldl._simp_1_2 by_constructive_rules keeping_private_names
port_proof Vector.foldr_eq_apply_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldr_eq_foldl_reverse from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldr_eq_foldrM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.foldr_flatten from OmegaChecks.InitPort.Alternatives.VectorFold by_constructive_rules keeping_private_names
port_proof Vector.foldr_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_map_hom by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.foldr_rel by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forIn'_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forIn_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forM_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_iff_forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.forall_mem_empty.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.forall_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_flatten by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_ne' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_mem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.forall_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getD_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append_left._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append_left._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_eq_none by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.getElem?_eq_none_iff from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.getElem?_eq_some_getElem_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem?_of_mem.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem?_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_push by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.getElem?_push from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.getElem?_push_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.getElem?_replace from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_alternative_proof Vector.getElem?_replace_of_ne from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.getElem?_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_replicate_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_reverse' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set!_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set!_eq_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_setIfInBounds_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set!_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_setIfInBounds_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set!_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_setIfInBounds_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set!_self_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_setIfInBounds_self_of_lt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_set_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_set_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.swap_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.swap_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.swap_mk._proof_3 by_constructive_rules keeping_private_names
port_proof Vector.swap_mk._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swap_mk._proof_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_swap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem?_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append_left'._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append_left'._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_append_left' by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append_right._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append_right._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append_right._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_append_right'._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_append_right'._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_append_right' by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_drop._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_drop._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_eq_getElem?_get._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_eq_getElem?_get by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_eq_getElem_reverse._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_eq_getElem_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_of_append._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_of_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_of_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_of_getElem? by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_push_last by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.getElem_replace from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_alternative_proof Vector.getElem_replace_of_ne from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.getElem_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_setIfInBounds_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_set!_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_set!_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_set_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_swap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_swap_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_swap_of_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_swap_right by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.getElem_take._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.getElem_take._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_toArray._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.length_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_toList._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.getElem_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.idRun_foldlM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.idRun_foldrM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx!.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx!_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.instDecidableForallVectorZero._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.instDecidableForallVectorZero._proof_5 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableForallVectorZero.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.instDecidableForallVectorZero._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.instDecidableForallVectorZero._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableForallVectorZero.match_3 with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.instDecidableForallVectorZero with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition Vector.instDecidableExistsVectorZero from OmegaChecks.InitPort.Alternatives.VectorDecisions
port_definition Vector.instDecidableForallVectorSucc with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.isEqv.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.isPrefixOf.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.replicate_beq_replicate from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_alternative_proof Vector.reflBEq_iff from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.replicate_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.lawfulBEq_iff from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_private_declaration Vector.leftpad_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.leftpad_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.leftpad_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdx_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapIdx_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_congr_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_replicate_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_const by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_const' by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_flatMap._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.map_eq_iff._proof_1_2 by_constructive_rules keeping_private_names
port_proof Vector.map_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_map_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_push_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_eq_singleton_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_id' by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.map_id'' from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_alternative_proof Vector.map_inj from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.map_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.map_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.not_mem_empty.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.not_mem_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.mem_dite_empty_left from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.mem_dite_empty_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_empty_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_flatMap_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_flatten_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_iff_append by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.mem_ite_empty_left from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.mem_ite_empty_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_of_getElem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_of_mem_push_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_of_ne_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_or_eq_of_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_or_eq_of_mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_push_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mem_singleton_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_append_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_beq_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_isPrefixOf_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_zipWith_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mk_zip_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.ne_and_not_mem_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.ne_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.none_eq_getElem?_iff from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.not_all_eq_any_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.not_any_eq_all_not by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.not_mem_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.not_mem_of_not_mem_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.not_mem_push_of_ne_of_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.or_all_distrib_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.or_all_distrib_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.pop_append._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.pop_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.pop_append._proof_3 by_constructive_rules keeping_private_names
port_proof Vector.pop_append._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.pop_append_of_size_ne_zero._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.pop_append_of_size_ne_zero._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.pop_append_of_size_ne_zero._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.pop_append_of_size_ne_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_append by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.prod_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.prod_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.prod_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.prod_eq_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.prod_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.prod_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.prod_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.prod_singleton._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.prod_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_beq_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_inj_left by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_inj_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.push_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.replace_append_left from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.replace_append_right from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.replace_append from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_proof Vector.replace_cast._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.replace_of_not_mem from OmegaChecks.InitPort.Alternatives.Vector by_constructive_rules keeping_private_names
port_alternative_proof Vector.replace_push from OmegaChecks.InitPort.Alternatives.VectorDecisions by_constructive_rules keeping_private_names
port_proof Vector.replace_replicate_ne by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.replace_replicate_self._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.replace_replicate_self._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.replace_replicate_self.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.replace_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replace_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_append_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_succ by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.replicate_zero by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.reverse_append._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.reverse_append._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_eq_append_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_eq_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_eq_push_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_flatMap by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.reverse_flatten from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.reverse_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.reverse_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.rightpad_mk._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.rightpad_mk._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.rightpad_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set!_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBound_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.setIfInBounds_append_right._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.setIfInBounds_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_eq_of_size_le by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_append_left by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.set_append_right._proof_1_1 by_constructive_rules keeping_private_names
port_proof Vector.set_append_right by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_getElem_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_set._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_replicate_self by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.set_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.singleton_def by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.singleton_eq_toVector_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.singleton_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.size_eq_one by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.size_ne_zero_of_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.size_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.size_zero_iff_forall_not_mem by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.some_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.some_getElem_eq_getElem?_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.sum_append._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.sum_append by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.sum_eq_foldl._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.sum_eq_foldl by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.sum_push by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.sum_singleton._simp_1_1 by_constructive_rules keeping_private_names
port_proof Vector.sum_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapAt!_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapAt!_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapAt_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapAt_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapIfInBounds_mk._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapIfInBounds_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swap_comm by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swap_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swap_swap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take_size._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take_size by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_emptyWithCapacity by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_eraseIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_eraseIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_eraseIdx! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_insertIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_insertIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_insertIdx! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_mapFinIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_mapIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_ofFn by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_reverse by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_swap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_swapAt by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_swapAt! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_swapIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_zipIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toArray_zipWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_beq_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_cast by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_drop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_empty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_emptyWithCapacity by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_eraseIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_eraseIdx! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_inj by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_insertIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_insertIdx! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_map by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_mapFinIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_mapIdx by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_ofFn by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_pop by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_push by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_range by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_replicate by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_set by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_set! by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_setIfInBounds by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_singleton by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_swap by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_zip by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.toList_zipWith by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.unzip_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.vector₂_induction.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.vector₂_induction._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.vector₂_induction from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.vector₃_induction._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.vector₃_induction.match_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.vector₃_induction._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Vector.vector₃_induction from OmegaChecks.InitPort.Alternatives.VectorNested by_constructive_rules keeping_private_names
port_proof Vector.zipIdx_mk by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swap.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Array.isPrefixOf.eq_1 by_reflexivity exposing_proof
port_private_declaration Array.eraseIdx!.eq_1 by_reflexivity exposing_proof
port_private_declaration Array.insertIdx!.eq_1 by_reflexivity exposing_proof
attribute [instance 1000] Omega.Vector.instDecidableForallForallMemOfDecidablePred
attribute [instance 1000] Omega.Vector.instDecidableExistsAndMemOfDecidablePred
attribute [instance 1000] Omega.Vector.instDecidableMemOfLawfulBEq
attribute [instance 1000] Omega.Vector.instDecidableForallVectorZero
attribute [instance 1000] Omega.Vector.instDecidableForallVectorSucc
attribute [instance 1000] Omega.Vector.instDecidableExistsVectorZero
port_grind_pattern Vector.foldlM_toArray
port_grind_pattern Vector.foldrM_toArray
port_grind_pattern Vector.foldl_toArray
port_grind_pattern Vector.sum_toArray
port_grind_pattern Vector.prod_toArray
port_grind_pattern Vector.getElem_toArray
port_grind_pattern Vector.getElem?_toArray
port_grind_pattern Vector.toArray_append
port_grind_pattern Vector.toArray_drop
port_grind_pattern Vector.toArray_empty
port_grind_pattern Vector.toArray_emptyWithCapacity
port_grind_pattern Vector.toArray_eraseIdx
port_grind_pattern Vector.toArray_eraseIdx!
port_grind_pattern Vector.toArray_insertIdx
port_grind_pattern Vector.toArray_insertIdx!
port_grind_pattern Vector.toArray_cast
port_grind_pattern Vector.toArray_extract
port_grind_pattern Vector.toArray_map
port_grind_pattern Vector.toArray_mapIdx
port_grind_pattern Vector.toArray_mapFinIdx
port_grind_pattern Vector.toArray_ofFn
port_grind_pattern Vector.toArray_pop
port_grind_pattern Vector.toArray_push
port_grind_pattern Vector.toArray_beq_toArray
port_grind_pattern Vector.toArray_range
port_grind_pattern Vector.toArray_reverse
port_grind_pattern Vector.toArray_set
port_grind_pattern Vector.toArray_set!
port_grind_pattern Vector.toArray_setIfInBounds
port_grind_pattern Vector.toArray_singleton
port_grind_pattern Vector.toArray_swap
port_grind_pattern Vector.toArray_swapIfInBounds
port_grind_pattern Vector.toArray_take
port_grind_pattern Vector.toArray_zipIdx
port_grind_pattern Vector.toArray_zipWith
port_grind_pattern Vector.anyM_toArray
port_grind_pattern Vector.allM_toArray
port_grind_pattern Vector.any_toArray
port_grind_pattern Vector.all_toArray
port_grind_pattern Vector.countP_toArray
port_grind_pattern Vector.count_toArray
port_grind_pattern Vector.replace_toArray
port_grind_pattern Vector.find?_toArray
port_grind_pattern Vector.findSome?_toArray
port_grind_pattern Vector.findRev?_toArray
port_grind_pattern Vector.findSomeRev?_toArray
port_grind_pattern Vector.findM?_toArray
port_grind_pattern Vector.findSomeM?_toArray
port_grind_pattern Vector.findRevM?_toArray
port_grind_pattern Vector.findSomeRevM?_toArray
port_grind_pattern Vector.finIdxOf?_toArray
port_grind_pattern Vector.findFinIdx?_toArray
port_grind_pattern Vector.toArray_replicate
port_ext Omega.Vector.ext
port_grind_ext Omega.Vector.ext
port_grind_pattern Vector.length_toList
port_grind_pattern Vector.toList_toArray
port_grind_pattern Vector.foldlM_toList
port_grind_pattern Vector.foldl_toList
port_grind_pattern Vector.foldrM_toList
port_grind_pattern Vector.foldr_toList
port_grind_pattern Vector.toList_mk
port_grind_pattern Vector.sum_toList
port_grind_pattern Vector.prod_toList
port_grind_pattern Vector.toList_append
port_grind_pattern Vector.toList_zip
port_grind_pattern Vector.replicate_zero
port_grind_pattern Vector.replicate_succ
port_grind_pattern Vector.getElem?_eq_none
port_grind_pattern Vector.getElem_push
port_grind_pattern Vector.getElem?_push
port_grind_pattern Vector.getElem?_singleton
port_grind_pattern Vector.getElem_mem
port_grind_pattern Vector.not_mem_empty
port_grind_pattern Vector.mem_push
port_grind_pattern Vector.mem_or_eq_of_mem_push
port_grind_pattern Vector.any_eq
port_grind_pattern Vector.all_eq
port_grind_pattern Vector.contains_iff_mem
port_grind_pattern Vector.contains_empty
port_grind_pattern Vector.contains_eq_mem
port_grind_pattern Vector.getElem_set
port_grind_pattern Vector.getElem?_set
port_grind_pattern Vector.mem_or_eq_of_mem_set
port_grind_pattern Vector.setIfInBounds_empty
port_grind_pattern Vector.getElem_setIfInBounds
port_grind_pattern Vector.getElem?_setIfInBounds
port_grind_pattern Vector.push_beq_push
port_grind_pattern Vector.back_singleton
port_grind_pattern Vector.back_eq_getElem
port_grind_pattern Vector.back?_empty
port_grind_pattern Vector.back?_eq_getElem?
port_grind_pattern Vector.getElem_map
port_grind_pattern Vector.getElem?_map
port_grind_pattern Vector.map_empty
port_grind_pattern Vector.map_push
port_grind_pattern Vector.mem_map
port_grind_pattern Vector.back?_map
port_grind_pattern Vector.push_append
port_grind_pattern Vector.mem_append
port_grind_pattern Vector.empty_append
port_grind_pattern Vector.append_empty
port_grind_pattern Vector.getElem_append
port_grind_pattern Vector.getElem?_append
port_grind_pattern Vector.append_assoc
port_grind_pattern Vector.append_assoc_symm
port_grind_pattern Vector.set_append
port_grind_pattern Vector.setIfInBounds_append
port_grind_pattern Vector.map_append
port_grind_pattern Vector.flatten_singleton
port_grind_pattern Vector.map_flatten
port_grind_pattern Vector.flatten_append
port_grind_pattern Vector.append_flatten
port_grind_pattern Vector.flatten_push
port_grind_pattern Vector.flatMap_empty
port_grind_pattern Vector.flatMap_push
port_grind_pattern Vector.mem_flatMap
port_grind_pattern Vector.mem_replicate
port_grind_pattern Vector.eq_of_mem_replicate
port_grind_pattern Vector.getElem_replicate
port_grind_pattern Vector.getElem?_replicate
port_grind_pattern Vector.reverse_push
port_grind_pattern Vector.mem_reverse
port_grind_pattern Vector.getElem_reverse
port_grind_pattern Vector.getElem?_reverse
port_grind_pattern Vector.reverse_reverse
port_grind_pattern Vector.reverse_append
port_grind_pattern Vector.append_reverse
port_grind_pattern Vector.reverse_replicate
port_grind_pattern Vector.extract_empty
port_grind_pattern Vector.foldrM_empty
port_grind_pattern Vector.foldlM_push
port_grind_pattern Vector.foldrM_push
port_grind_pattern Vector.foldl_empty
port_grind_pattern Vector.foldr_empty
port_grind_pattern Vector.foldl_push
port_grind_pattern Vector.foldr_push
port_grind_pattern Vector.foldl_append
port_grind_pattern Vector.foldr_append
port_grind_pattern Vector.foldl_flatten
port_grind_pattern Vector.foldr_flatten
port_grind_pattern Vector.foldl_reverse
port_grind_pattern Vector.foldr_reverse
port_grind_pattern Vector.back_append
port_grind_pattern Vector.back?_append
port_grind_pattern Vector.contains_iff_exists_mem_beq
port_grind_pattern Vector.contains_toList
port_grind_pattern Vector.contains_toArray
port_grind_pattern Vector.contains_map
port_grind_pattern Vector.contains_append
port_grind_pattern Vector.contains_flatten
port_grind_pattern Vector.contains_reverse
port_grind_pattern Vector.contains_flatMap
port_grind_pattern Vector.getElem_pop
port_grind_pattern Vector.getElem?_pop
port_grind_pattern Vector.any_append
port_grind_pattern Vector.all_append
port_grind_pattern Vector.any_flatten
port_grind_pattern Vector.all_flatten
port_grind_pattern Vector.any_flatMap
port_grind_pattern Vector.all_flatMap
port_grind_pattern Vector.any_reverse
port_grind_pattern Vector.all_reverse
port_grind_pattern Vector.replace_empty
port_grind_pattern Vector.replace_singleton
port_grind_pattern Vector.getElem?_replace
port_grind_pattern Vector.getElem_replace
port_grind_pattern Vector.replace_append
port_grind_pattern Vector.replace_push
port_grind_pattern Vector.getElem_zipWith
port_grind_pattern Vector.getElem_swap
port_grind_pattern Vector.getElem?_swap
port_grind_pattern Vector.getElem_take
port_grind_pattern Vector.getElem_drop
port_grind_pattern Vector.sum_empty
port_grind_pattern Vector.sum_append
port_grind_pattern Vector.sum_singleton
port_grind_pattern Vector.sum_push
port_grind_pattern Vector.sum_reverse
port_grind_pattern Vector.prod_empty
port_grind_pattern Vector.prod_append
port_grind_pattern Vector.prod_singleton
port_grind_pattern Vector.prod_push
port_grind_pattern Vector.prod_reverse
port_grind_pattern Vector.getElem_set!
port_grind_pattern Vector.getElem?_set!
port_direct_simp_rules
port_defeq_tags

/- Vector.map_id_fun, Vector.map_id_fun' and Vector.map_const_fun remain open
at their function equalities. Their pointwise forms are Vector.map_id,
Vector.map_id' and Vector.map_const. Vector.toArray_mapM remains open for
arbitrary lawful monads. -/
