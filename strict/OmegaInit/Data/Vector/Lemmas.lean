/-
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Kim Morrison
-/

module
prelude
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
