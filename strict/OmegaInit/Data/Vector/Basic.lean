/-
Copyright (c) 2024 Shreyas Srinivas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shreyas Srinivas, François G. Dorais, Kim Morrison
-/

module
prelude
public import OmegaInit.Data.Array.DecidableEq
import OmegaInit.Data.Array.Nat
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.Array.MapIdx
import OmegaInit.Omega
import OmegaInit.Data.Array.InsertIdx
import OmegaInit.Data.Array.Lemmas
import OmegaInit.GetElem
import OmegaInit.Data.Fin.Basic
import OmegaInit.Data.Nat.MinMax
import OmegaInit.Data.Nat.Order
import OmegaInit.Data.Order.Lemmas
import OmegaInit.SimpLemmas

port_native_records Vector
port_definition Vector.size with_native_code with_pinned_visibility
port_definition Vector.noConfusionType
port_definition Vector.noConfusion
port_definition Vector.mk.noConfusion
port_proof Vector.mk.inj
port_proof Array.toVector._proof_1 by_reflexivity
port_definition Array.toVector with_native_code with_pinned_visibility
port_definition Vector.swap._auto_1
port_definition Vector.swap._auto_3
namespace Omega.Vector
private theorem arrayIndexOfBound {α : Type u} {n : Nat} (xs : Vector α n) (i : Nat) (h : Nat.lt i n) :
    Nat.lt i xs.toArray.size := xs.size_toArray.symm ▸ h
end Omega.Vector
port_proof Vector.set._proof_1 using Omega.Vector.arrayIndexOfBound
port_proof Vector.swap._proof_1 by_constructive_casts
port_definition Vector.swap with_native_code with_pinned_visibility
port_definition Vector.toList with_native_code
port_proof Vector.cast._proof_1 by_constructive_casts
port_definition Vector.cast with_native_code
port_proof Vector.get._proof_2
namespace Omega.Vector
private theorem indexInArray {α : Type u} {n : Nat} (xs : Vector α n) (i : Fin n) :
    Nat.lt ((Fin.cast xs.size_toArray.symm i).val) xs.toArray.size :=
  (Fin.cast xs.size_toArray.symm i).isLt
end Omega.Vector
port_proof Vector.get._proof_1 using Omega.Vector.indexInArray
port_definition Vector.get with_native_code
port_definition Vector.instGetElemNatLt with_native_code

port_proof Vector.replicate._proof_1 by_constructive_casts
port_definition Vector.replicate with_native_code

namespace Omega.Vector

private theorem foldSize {α : Type u} {β : Type v} {w : Nat}
    (f : α → Array β) (width : ∀ a, Eq (f a).size w) (xs : List α) (acc : Array β) :
    Eq (List.foldl (fun ys a => Array.append ys (f a)) acc xs).size
      (Nat.add acc.size (Nat.mul xs.length w)) :=
  List.rec (motive := fun xs => ∀ acc : Array β,
    Eq (List.foldl (fun ys a => Array.append ys (f a)) acc xs).size
      (Nat.add acc.size (Nat.mul xs.length w)))
    (fun acc => (congrArg (Nat.add acc.size) (Nat.zero_mul w)).symm)
    (fun a as ih acc => (ih (acc.append (f a))).trans
      ((congrArg (fun k => Nat.add k (Nat.mul as.length w))
          (Array.size_append.trans (congrArg (Nat.add acc.size) (width a)))).trans
        ((Nat.add_assoc acc.size w _).trans
          (congrArg (Nat.add acc.size) ((Nat.add_comm w _).trans (Nat.succ_mul as.length w).symm))))) xs acc

private theorem flatSize {α : Type u} {β : Type v} {w : Nat} (f : α → Vector β w) (xs : Array α) :
    Eq (Array.flatMap (fun a => (f a).toArray) xs).size (Nat.mul xs.size w) :=
  (congrArg Array.size (Array.foldl_toList (init := Array.empty) (xs := xs)
    (fun ys a => Array.append ys (f a).toArray)).symm).trans
    ((foldSize (fun a => (f a).toArray) (fun a => (f a).size_toArray) xs.toList Array.empty).trans
      (Nat.zero_add _))

private theorem mappedFold {α : Type u} {β : Type v} (f : α → Array β) (xs : List α) (acc : Array β) :
    Eq (List.foldl Array.append acc (List.map f xs))
      (List.foldl (fun ys a => Array.append ys (f a)) acc xs) :=
  List.rec (motive := fun xs => ∀ acc : Array β,
    Eq (List.foldl Array.append acc (List.map f xs))
      (List.foldl (fun ys a => Array.append ys (f a)) acc xs))
    (fun _ => rfl) (fun a _ ih acc => ih (acc.append (f a))) xs acc

private theorem flattenedSize {α : Type u} {w n : Nat} (xs : Vector (Vector α w) n) :
    Eq (Array.flatten (xs.toArray.map Vector.toArray)).size (Nat.mul n w) :=
  let a := xs.toArray
  let mapped := a.map Vector.toArray
  let unfoldFold := (Array.foldl_toList (xs := mapped) (init := Array.empty) Array.append).symm
  let distribute := congrArg (List.foldl Array.append Array.empty)
    (Array.toList_map (xs := a) (f := Vector.toArray))
  (congrArg Array.size ((unfoldFold.trans distribute).trans
    (mappedFold Vector.toArray a.toList Array.empty))).trans
    ((foldSize Vector.toArray (fun x => x.size_toArray) a.toList Array.empty).trans
      ((Nat.zero_add _).trans (congrArg (fun z => Nat.mul z w) xs.size_toArray)))

private theorem flatMapSize.{v,u} {α : Type u} {n : Nat} {β : Type v} {m : Nat}
    (xs : Vector α n) (f : α → Vector β m) :
    Eq (Array.flatMap (fun a => (f a).toArray) xs.toArray).size (Nat.mul n m) :=
  (flatSize f xs.toArray).trans (congrArg (fun z => Nat.mul z m) xs.size_toArray)

end Omega.Vector

port_proof Vector.flatten._proof_1 using Omega.Vector.flattenedSize
port_definition Vector.flatten
port_proof Vector.flatMap._proof_1 using Omega.Vector.flatMapSize
port_definition Vector.flatMap

namespace Omega.Vector

private theorem sameArraySizes {α : Type u} {n : Nat} (xs ys : Vector α n) :
    Eq xs.toArray.size ys.toArray.size := xs.size_toArray.trans ys.size_toArray.symm

private theorem vectorSizeBound {α : Type u} {n : Nat} (xs : Vector α n) :
    Nat.le n xs.toArray.size := Nat.le_of_eq xs.size_toArray.symm

end Omega.Vector

port_proof Vector.isEqv._proof_1 using Omega.Vector.sameArraySizes
port_proof Vector.isEqv._proof_2 using Omega.Vector.vectorSizeBound
port_definition Vector.isEqv with_native_code
port_definition Vector.instBEq with_native_code

port_proof Vector.ofFn._proof_1 by_constructive_casts
port_definition Vector.ofFn with_native_code with_pinned_visibility
port_proof Vector.map._proof_1 by_constructive_casts
port_definition Vector.map with_native_code with_pinned_visibility
private theorem vectorAppendSize {α : Type u} {n : Omega.Nat} {m : Omega.Nat}
    (xs : Omega.Vector α n) (ys : Omega.Vector α m) :
    Omega.Eq (Omega.Array.append xs.toArray ys.toArray).size (Omega.Nat.add n m) :=
  Omega.Array.size_append.trans ((Omega.congrArg (fun k => Omega.Nat.add k ys.toArray.size) xs.size_toArray).trans
    (Omega.congrArg (Omega.Nat.add n) ys.size_toArray))

port_proof Vector.append._proof_1 using vectorAppendSize
port_definition Vector.append with_native_code with_pinned_visibility
port_definition Vector.instHAppendHAddNat with_native_code with_pinned_visibility
private theorem vectorPushSize {α : Type u} {n : Omega.Nat} (xs : Omega.Vector α n) (a : α) :
    Omega.Eq (xs.toArray.push a).size (Omega.Nat.succ n) :=
  (Omega.Array.size_push a).trans (Omega.congrArg Omega.Nat.succ xs.size_toArray)

port_proof Vector.push._proof_1 using vectorPushSize
port_definition Vector.push with_native_code with_pinned_visibility
port_proof Vector.reverse._proof_1 by_constructive_casts
port_definition Vector.reverse with_native_code with_pinned_visibility

port_native_records Vector.Mem
port_definition Vector.instMembership with_native_code with_pinned_visibility
port_proof Vector.back._proof_1 by_constructive_casts
port_definition Vector.back with_native_code with_pinned_visibility


port_definition Vector.instLT with_pinned_visibility
port_definition Vector.instLE with_pinned_visibility
port_definition Vector.lex._auto_1
port_alternative_definition Vector.lex from OmegaChecks.InitPort.Alternatives.ArrayLex

port_definition Vector.eraseIdx._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.eraseIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.swapAt._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.eraseIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.insertIdx._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.insertIdx._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.insertIdx with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.mk.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility

port_proof Vector.extract._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.extract with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.cast.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.pop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.pop with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.set._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.set._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.set with_native_code keeping_private_names with_pinned_visibility

/- Open constructor proposition equalities at their pinned types.
Vector.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/

port_definition Vector.prod with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.foldr with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.foldl with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.foldlM with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.sum with_native_code keeping_private_names with_pinned_visibility

port_private_declaration Vector.mem_toArray_iff.match_1_1 by_constructive_rules keeping_private_names
port_proof Vector.mem_toArray_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.drop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.drop with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.drop_eq_cast_extract._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.drop_eq_cast_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.take with_native_code keeping_private_names with_pinned_visibility

port_definition Vector.all with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.any with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.back? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.countP with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.count with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.find? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findSome? with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdx._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.mapFinIdx with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.mapIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.mapIdx with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.zipIdx._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.zipIdx with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.setIfInBounds._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.setIfInBounds with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdxM._proof_7 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdxM._proof_8 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdxM._proof_9 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mapFinIdxM._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.mapFinIdxM._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdxM._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.mapFinIdxM._proof_4 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.mapFinIdxM._proof_5 by_constructive_rules keeping_private_names
port_proof Vector.mapFinIdxM._proof_6 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.mapFinIdxM.map.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.mapFinIdxM.map._f keeping_private_names with_pinned_visibility
port_definition Vector.mapFinIdxM.map keeping_private_names with_pinned_visibility
port_structural_code Vector.mapFinIdxM.map on_arg 8 keeping_private_names
port_definition Vector.mapFinIdxM with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.mapIdxM with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Vector.zipWith._proof_1 from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_definition Vector.zipWith with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Vector.zip._proof_1 from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_definition Vector.zip with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.unzip._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.unzip._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.unzip with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.range'._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.range' with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.range._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.range with_native_code keeping_private_names with_pinned_visibility

port_definition Vector.findFinIdx? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findSomeRev? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findRev? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.finIdxOf? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.contains with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.replace._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.replace with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.instForIn'InferInstanceMembershipOfMonad._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.instForIn'InferInstanceMembershipOfMonad with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.mapM._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go by_constructive_rules keeping_private_names
port_definition Vector.mapM with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.forM with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.instForMOfMonad with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.foldrM with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.mapM.go._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary._proof_4 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary._proof_5 by_constructive_rules keeping_private_names
port_private_declaration Vector.mapM.go._unary.eq_def keeping_private_names from OmegaChecks.InitPort.Alternatives.MonadicLists.Equations
port_private_declaration Vector.mapM.go.eq_def by_constructive_rules keeping_private_names
port_definition Vector.anyM with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findM? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findSomeM? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.allM with_native_code keeping_private_names with_pinned_visibility

port_definition Vector.Vector.repr with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.Vector.instRepr with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.back! with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.cast.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.ctorIdx with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.drop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.elimAsArray.match_1 by_constructive_rules keeping_private_names
port_definition Vector.elimAsArray with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.elimAsList.match_1 by_constructive_rules keeping_private_names
port_definition Vector.elimAsList with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.emptyWithCapacity._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.emptyWithCapacity with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.eraseIdx! with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.extract.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.findRevM? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.findSomeRevM? with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.firstM with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.flatMapM._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go._unary._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go._unary._proof_4 by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go._unary by_constructive_rules keeping_private_names
port_private_declaration Vector.flatMapM.go by_constructive_rules keeping_private_names
port_definition Vector.flatMapM with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.forM_eq_forM by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.getD with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.head with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.insertIdx! with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.instInhabited with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.instNonempty by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.instNonemptyOfNatNat by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.isPrefixOf with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.leftpad._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.leftpad._proof_2 by_constructive_rules keeping_private_names
port_definition Vector.leftpad with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.markLinear._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.markLinear with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.markLinear_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition Vector._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof Vector.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.propagateMark._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.propagateMark with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.propagateMark_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration Vector.rightpad._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Vector.rightpad._proof_2 by_constructive_rules keeping_private_names
port_definition Vector.rightpad with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.set!._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.set! with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.shrink._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.shrink with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.shrink.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.shrink_eq_take by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.singleton._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.singleton with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.swapAt._auto_1 with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.swapAt._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.swapAt with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.swapAt!._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.swapAt! with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.swapIfInBounds._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.swapIfInBounds with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Vector.tail._proof_1 by_constructive_rules keeping_private_names
port_proof Vector.tail._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.tail with_native_code keeping_private_names with_pinned_visibility
port_proof Vector.tail_eq_cast_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.take_eq_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Vector.uget._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Vector.uget with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.unexpandMk with_native_code keeping_private_names with_pinned_visibility
port_definition Vector.«term#v[_,]» with_native_code keeping_private_names with_pinned_visibility
port_proof instDecidableEqVector.decEq._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instDecidableEqVector.decEq._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof instDecidableEqVector.decEq._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition instDecidableEqVector.decEq.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqVector.decEq with_native_code keeping_private_names with_pinned_visibility
port_definition instDecidableEqVector with_native_code keeping_private_names with_pinned_visibility
attribute [instance] Omega.Vector._sizeOf_inst
attribute [instance] Omega.instDecidableEqVector
attribute [instance] Omega.Vector.Vector.instRepr
attribute [instance] Omega.Vector.instNonemptyOfNatNat
attribute [instance] Omega.Vector.instNonempty
attribute [instance] Omega.Vector.instInhabited
attribute [instance] Omega.Vector.instGetElemNatLt
attribute [instance] Omega.Vector.instMembership
attribute [instance] Omega.Vector.instHAppendHAddNat
attribute [instance] Omega.Vector.instBEq
attribute [instance] Omega.Vector.instForIn'InferInstanceMembershipOfMonad
attribute [instance] Omega.Vector.instForMOfMonad
attribute [instance] Omega.Vector.instLT
attribute [instance] Omega.Vector.instLE
port_grind_pattern Vector.mk.sizeOf_spec
port_grind_pattern Vector.size_toArray
port_grind_pattern Vector.markLinear_eq
port_grind_pattern Vector.propagateMark_eq
port_direct_simp_rules
port_defeq_tags

/- Vector.mk.injEq remains open at its pinned equality of propositions. -/
