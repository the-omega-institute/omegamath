/-
Copyright (c) 2018 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.List.Basic
public import OmegaInit.Data.List.ToArrayImpl
import all OmegaInit.Data.List.ToArrayImpl
public import OmegaInit.Data.Repr
import OmegaInit.Data.Format.Basic
public import OmegaInit.Control.Id
public import OmegaInit.Control.Do
import all OmegaInit.Data.Nat.Bitwise.Basic
public import OmegaInit.GetElem
public import OmegaInit.WF
public import OmegaInit.Data.Nat.Basic
public import OmegaInit.Data.Array.Set
public import OmegaInit.Data.UInt.BasicAux

noncomputable section

@[expose] public section

namespace Omega.Array

theorem ext' {α : Type u} {xs ys : Array α} (h : Eq (Array.toList xs) (Array.toList ys)) :
    Eq xs ys := congrArg Array.mk h

theorem size_push {α : Type u} {xs : Array α} (v : α) :
    Eq (Array.size (Array.push xs v)) (Nat.add (Array.size xs) (Nat.succ Nat.zero)) :=
  List.length_concat.trans (Nat.add_one (Array.size xs)).symm

@[no_expose] def eraseIdxIfInBounds {α : Type u} (xs : Array α) (i : Nat) : Array α :=
  Array.mk (List.eraseIdx (Array.toList xs) i)

attribute [irreducible] Array.eraseIdxIfInBounds

end Omega.Array

port_proof Array.toArray_toList by_reflexivity
port_proof Array.emptyWithCapacity_eq by_reflexivity
port_proof Array.mkEmpty_eq by_reflexivity
port_proof List.toList_toArray by_reflexivity
port_proof List.size_toArray by_reflexivity
port_proof Array.size_eq_length_toList by_reflexivity
port_definition Array.instEmptyCollection with_native_code keeping_private_names with_pinned_visibility

port_definition Array.markLinear
port_proof Array.markLinear_eq by_reflexivity
port_definition Array.propagateMark
attribute [never_extract] Omega.Array.markLinear Omega.Array.propagateMark
port_proof Array.propagateMark_eq by_reflexivity

port_proof Array.isEqv._proof_1
public theorem Omega.Array.foldlM.loop._proof_1 {α : Type u} (as : Omega.Array α) (stop : Omega.Nat)
    (h : Omega.Nat.le stop (Omega.Array.size as)) (j : Omega.Nat) (hlt : Omega.Nat.lt j stop) :
    Omega.Nat.lt j (Omega.Array.size as) := Omega.Nat.lt_of_lt_of_le hlt h

port_definition Array.foldlM.loop.match_1
port_definition Array.foldlM.loop._f
port_definition Array.foldlM.loop
port_structural_code Array.foldlM.loop on_arg 9
port_definition Array.foldlM with_native_code
port_definition Array.foldl with_native_code
port_definition Array.append with_native_code
port_proof Array.mapM.map._unary._proof_1
port_definition Array.mapM.map._unary with_native_code with_pinned_visibility
port_definition Array.mapM.map with_native_code with_pinned_visibility
port_definition Array.mapM with_native_code with_pinned_visibility
port_definition Array.map with_native_code with_pinned_visibility
port_definition Array.instAppend with_native_code

port_proof Array.zipWithMAux._unary._proof_1
port_definition Array.zipWithMAux._unary
port_definition Array.zipWithMAux
port_definition Array.zipWithM

port_definition Array.isEmpty with_native_code
namespace Omega.Array
public theorem isEqvAux._proof_1 {α : Type u} (xs ys : Array α) (hsz : Eq xs.size ys.size) (i : Nat)
    (h : Nat.le (Nat.succ i) xs.size) : Nat.lt i ys.size :=
  Eq.subst (motive := fun k => Nat.lt i k) hsz h

public theorem isEqvAux._proof_2 {α : Type u} (xs : Array α) (i : Nat)
    (h : Nat.le (Nat.succ i) xs.size) : Nat.le i xs.size :=
  Nat.le_trans (Nat.le_succ i) h
end Omega.Array
port_definition Array.isEqvAux.match_1
port_definition Array.isEqvAux._f
port_definition Array.isEqvAux
port_structural_code Array.isEqvAux on_arg 6
port_definition Array.isEqv with_native_code
port_definition Array.instBEq with_native_code
port_definition Array.replicate with_native_code

port_definition Array.flatMap
port_definition Array.flatten

port_proof Array.ext by_constructive_casts

port_proof Array.size_set by_constructive_casts
port_definition Array.swap._auto_1 with_meta_code keeping_private_names with_pinned_visibility
port_definition Array.swap._auto_3 with_meta_code keeping_private_names with_pinned_visibility
port_proof Array.swap._proof_1 by_constructive_casts
port_definition Array.swap with_native_code with_pinned_visibility
port_proof Array.size_swap by_constructive_casts

port_proof Array.reverse._proof_4 by_constructive_casts
port_proof Array.reverse._proof_5 by_constructive_casts
port_proof Array.reverse.loop._unary._proof_2 by_constructive_casts
port_proof Array.reverse._proof_1 by_constructive_casts
port_proof Array.reverse.termination by_constructive_casts
port_proof Array.reverse.loop._unary._proof_1 by_constructive_casts
public theorem Omega.Array.reverse._proof_2 {α : Type u} (as : Omega.Array α) (j : Omega.Fin as.size) :
    Omega.Nat.lt j.val as.size := j.isLt
port_proof Array.reverse.loop._unary._proof_3 by_constructive_casts
port_proof Array.reverse._proof_3 by_constructive_casts
port_definition Array.reverse.loop._unary with_native_code with_pinned_visibility
port_definition Array.reverse.loop with_native_code with_pinned_visibility
port_definition Array.reverse with_native_code with_pinned_visibility
port_proof Array.reverse.loop._unary._proof_4 by_constructive_casts
port_proof Array.reverse.loop._unary._proof_5 by_constructive_casts
port_proof Array.reverse.loop._unary.eq_def by_pointwise_recursion
port_proof Array.reverse.loop._proof_1 by_constructive_casts
port_proof Array.reverse.loop._proof_2 by_constructive_casts
port_proof Array.reverse.loop.eq_def by_constructive_casts

port_native_records Array.Mem
port_definition Array.instMembership with_native_code
port_definition Array.uget with_native_code keeping_private_names with_pinned_visibility
@[extern "omega_word_Array_ugetBorrowed"] public unsafe opaque Omega.Array.ugetBorrowed
    {α : Type u} (xs : @& Omega.Array α) (i : Omega.USize)
    (h : @Omega.LT.lt Nat Omega.instLTNat (Omega.USize.toNat i) (Omega.Array.size xs)) : α :=
  Omega.Array.uget xs i h

port_definition Array.uset with_native_code keeping_private_names with_pinned_visibility
port_proof Array.uget.eq_1 by_reflexivity
port_definition Array.instGetElemUSizeLtNatToNatSize with_native_code keeping_private_names with_pinned_visibility
port_definition Array.instInhabited with_native_code keeping_private_names with_pinned_visibility
port_definition Array.foldrM.fold._f
port_definition Array.foldrM.fold
port_structural_code Array.foldrM.fold on_arg 7
port_definition Array.foldrM with_native_code
port_definition Array.foldr with_native_code
port_definition Array.filter with_native_code
port_definition Array.zipWith

port_proof Array.forIn'._proof_1 by_constructive_casts
port_private_declaration Array.mem_def.match_1_1
port_proof Array.mem_def by_constructive_casts
port_proof Array.getElem_toList by_reflexivity
port_proof Array.getElem_mem by_constructive_casts
port_definition Array.forIn'.loop.match_1 with_native_code
port_definition Array.forIn'.loop._f
port_definition Array.forIn'.loop
port_structural_code Array.forIn'.loop on_arg 7
port_definition Array.forIn' with_native_code
port_definition Array.instForIn'InferInstanceMembershipOfMonad with_native_code

public theorem Omega.List.mem_toArray {α : Type u} {a : α} {l : List α} :
    Iff (@Membership.mem _ _ Array.instMembership (List.toArray l) a)
      (@Membership.mem _ _ List.instMembership l a) := Array.mem_def

port_definition Array.forM with_native_code with_pinned_visibility
port_definition Array.forRevM with_native_code with_pinned_visibility

port_proof Array.anyM.loop._proof_1 by_constructive_casts
port_proof Array.anyM.loop._proof_2 by_constructive_casts
port_definition Array.anyM.loop with_native_code by_constructive_casts with_pinned_visibility
port_definition Array.anyM with_native_code by_constructive_casts with_pinned_visibility
port_definition Array.allM with_native_code with_pinned_visibility

port_definition Array.ofFn.go.match_1 with_native_code
port_definition Array.ofFn.go._f
port_definition Array.ofFn.go
port_structural_code Array.ofFn.go on_arg 4
port_definition Array.ofFn with_native_code with_pinned_visibility

public theorem Omega.Array.ofFn.go._proof_1 {n : Omega.Nat} (i : Omega.Nat) (h : Omega.Nat.le (Omega.Nat.succ i) n) :
    Omega.Nat.lt (Omega.Nat.sub (Omega.Nat.sub n i) 1) n :=
  Omega.Nat.lt_of_lt_of_le (Omega.Nat.sub_one_lt (Omega.Nat.sub_ne_zero_iff_lt.mpr h)) (Omega.Nat.sub_le n i)

port_definition Array.instForMOfMonad with_native_code with_pinned_visibility
port_definition Array.filterM with_native_code with_pinned_visibility
port_definition Array.filterMapM.match_1 with_native_code with_pinned_visibility
port_definition Array.filterMapM with_native_code with_pinned_visibility
port_definition Array.flatMapM with_native_code with_pinned_visibility
port_definition Array.filterRevM with_native_code with_pinned_visibility
port_definition Array.findM? with_native_code with_pinned_visibility
port_definition Array.findIdxM? with_native_code with_pinned_visibility
port_definition Array.findSomeM?._sparseCasesOn_1 with_native_code with_pinned_visibility
port_definition Array.findSomeM?.match_1 with_native_code with_pinned_visibility
port_definition Array.findSomeM? with_native_code with_pinned_visibility

port_definition Array.any with_native_code with_pinned_visibility
port_definition Array.all with_native_code with_pinned_visibility
port_definition Array.find? with_native_code with_pinned_visibility
port_definition Array.findSome? with_native_code with_pinned_visibility

public theorem Omega.Array.forIn'.loop._proof_1 {α : Type u} (as : Omega.Array α) (i : Omega.Nat)
    (h : Omega.Nat.le (Omega.Nat.succ i) as.size) : Omega.Nat.lt i as.size := h

public theorem Omega.Array.forIn'.loop._proof_5 {α : Type u} (as : Omega.Array α) (i : Omega.Nat)
    (h' : Omega.Nat.lt i as.size) : Omega.Nat.le i as.size := Omega.Nat.le_of_lt h'

port_proof List.getElem_toArray._proof_1 by_constructive_casts
port_proof List.getElem_toArray by_reflexivity

namespace Omega.Array
public theorem forIn'.loop._proof_2 {α : Type u} (as : Array α) (i : Nat) (h' : Nat.lt i as.size) :
    Nat.lt (Nat.sub as.size 1) as.size := Nat.sub_one_lt_of_lt h'
public theorem forIn'.loop._proof_3 {α : Type u} (as : Array α) (i : Nat) (this : Nat.lt (Nat.sub as.size 1) as.size) :
    Nat.lt (Nat.sub (Nat.sub as.size 1) i) as.size := Nat.lt_of_le_of_lt (Nat.sub_le _ _) this
public theorem forIn'.loop._proof_4 {α : Type u} (as : Array α) (i : Nat)
    (this : Nat.lt (Nat.sub (Nat.sub as.size 1) i) as.size) :
    @Membership.mem _ _ instMembership as (@GetElem.getElem _ _ _ _ instGetElemNatLtSize as _ this) :=
  getElem_mem this
end Omega.Array

port_definition Array.filterMap with_native_code with_pinned_visibility

port_proof Array.set.congr_simp by_constructive_casts
port_proof Array.getElem?_toList by_constructive_casts
port_definition Array.instLT with_pinned_visibility
port_definition Array.instLE with_pinned_visibility
port_definition Array.take with_native_code with_pinned_visibility

port_proof Array.size.eq_1 by_reflexivity

/- The private equation Array.findSomeRevM?.eq_1 is emitted in Init.Data.List.ToArray.
The official search returns its matched option r in the some branch. The strict
bounded search returns some b for its payload b. Agreement after an arbitrary
bind suffices for the complete equation. On a singleton the equation already
forces this agreement with a pure none tail in every lawful monad.
MonadicTraversal.ReverseSearch.RetainedResult checks both implications.
The unrestricted private equation remains open. -/

port_definition Array.eraseIdx._auto_1 with_meta_code keeping_private_names with_pinned_visibility
port_alternative_definition Array.eraseIdx from OmegaChecks.InitPort.Alternatives.Array
port_proof Array.eraseIdx.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.drop with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Array.size_eraseIdx from OmegaChecks.InitPort.Alternatives.Array by_constructive_rules keeping_private_names
port_private_declaration Array.findFinIdx?.loop._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.findFinIdx?.loop by_constructive_rules keeping_private_names
port_definition Array.findFinIdx? with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.erase._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.erase.match_1 by_constructive_rules keeping_private_names
port_definition Array.eraseP with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.findFinIdx?.loop.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.idxOfAux._proof_1 by_constructive_rules keeping_private_names
port_definition Array.idxOfAux with_native_code keeping_private_names with_pinned_visibility
port_definition Array.finIdxOf? with_native_code keeping_private_names with_pinned_visibility
port_definition Array.erase with_native_code keeping_private_names with_pinned_visibility
port_definition Array.contains with_native_code keeping_private_names with_pinned_visibility
port_definition Array.elem with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.idxOfAux.eq_def by_pointwise_recursion keeping_private_names
port_proof Array.findIdx?.loop._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.findIdx?.loop with_native_code keeping_private_names with_pinned_visibility
port_definition Array.findIdx? with_native_code keeping_private_names with_pinned_visibility
port_definition Array.findIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Array.idxOf with_native_code keeping_private_names with_pinned_visibility
port_proof Array.findIdx?.loop.eq_def by_pointwise_recursion with_pinned_visibility
port_private_declaration Array.findIdx?_loop_eq_map_findFinIdx?_loop_val by_constructive_rules keeping_private_names
port_proof Array.findIdx?_eq_map_findFinIdx?_val by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM.loop._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.anyM.loop.eq_def by_pointwise_recursion with_pinned_visibility
port_definition Array.insertIdx._auto_1 with_meta_code keeping_private_names with_pinned_visibility
port_private_declaration Array.insertIdx._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_4 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_5 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_6 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop by_constructive_rules keeping_private_names
port_definition Array.insertIdx with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.insertIdx.loop._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._proof_3 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._proof_4 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_7 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_8 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_9 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary._proof_10 by_constructive_rules keeping_private_names
port_private_declaration Array.insertIdx.loop._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.insertIdx.loop.eq_def by_constructive_rules keeping_private_names
port_proof List.getElem?_toArray by_constructive_rules keeping_private_names with_pinned_visibility

port_definition Array.repr with_native_code with_pinned_visibility
port_definition Array.instRepr with_native_code with_pinned_visibility

port_definition Array.pop with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.size_pop.match_1_1 by_constructive_rules keeping_private_names
port_proof Array.size_pop by_constructive_rules keeping_private_names with_pinned_visibility

port_definition Array.sum with_native_code keeping_private_names with_pinned_visibility
port_definition Array.prod with_native_code keeping_private_names with_pinned_visibility

port_private_declaration Array.zipWithAll.go._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.zipWithAll.go._unary by_constructive_rules keeping_private_names
port_private_declaration Array.zipWithAll.go by_constructive_rules keeping_private_names
port_definition Array.zipWithAll with_native_code keeping_private_names with_pinned_visibility
port_definition Array.zip with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.unzip.match_1 by_constructive_rules keeping_private_names
port_private_declaration Array.unzip.match_3 by_constructive_rules keeping_private_names
port_definition Array.unzip with_native_code keeping_private_names with_pinned_visibility

port_definition Array.back? with_native_code keeping_private_names with_pinned_visibility
port_proof Array.mapFinIdxM._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mapFinIdxM._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.mapFinIdxM._proof_2 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.mapFinIdxM.map.match_1 with_native_code keeping_private_names with_pinned_visibility
port_definition Array.mapFinIdxM.map._f keeping_private_names with_pinned_visibility
port_definition Array.mapFinIdxM.map keeping_private_names with_pinned_visibility
port_structural_code Array.mapFinIdxM.map on_arg 7 keeping_private_names
port_definition Array.mapFinIdxM with_native_code keeping_private_names with_pinned_visibility
port_definition Array.mapIdxM with_native_code keeping_private_names with_pinned_visibility
port_definition Array.mapIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Array.mapFinIdx with_native_code keeping_private_names with_pinned_visibility
port_definition Array.back._auto_1 with_meta_code keeping_private_names with_pinned_visibility
port_proof Array.back._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.back with_native_code keeping_private_names with_pinned_visibility
port_definition Array.zipIdx with_native_code keeping_private_names with_pinned_visibility

port_definition Array.modifyM with_native_code keeping_private_names with_pinned_visibility

port_definition Array.back! with_native_code keeping_private_names with_pinned_visibility
attribute [local csimp] Omega.Nat.rec_eq_recCompiled
port_alternative_definition Array.findSomeRevM? from OmegaChecks.InitPort.Alternatives.ArrayFind
port_definition Array.findRevM? with_native_code keeping_private_names with_pinned_visibility
port_definition Array.findRev? with_native_code keeping_private_names with_pinned_visibility
port_proof List.getElem!_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.findSomeRev? with_native_code keeping_private_names with_pinned_visibility
port_definition Array.idxOf? with_native_code keeping_private_names with_pinned_visibility
port_definition Array.countP with_native_code keeping_private_names with_pinned_visibility
port_definition Array.count with_native_code keeping_private_names with_pinned_visibility
port_definition Array.replace with_native_code keeping_private_names with_pinned_visibility
port_definition Array.range with_native_code keeping_private_names with_pinned_visibility
port_definition Array.range' with_native_code keeping_private_names with_pinned_visibility

port_private_declaration Array.firstM.go._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.firstM.go by_constructive_rules keeping_private_names
port_definition Array.firstM with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.isPrefixOfAux._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.isPrefixOfAux._proof_2 by_constructive_rules keeping_private_names
port_private_declaration Array.isPrefixOfAux._proof_3 by_constructive_rules keeping_private_names
port_definition Array.isPrefixOfAux with_native_code keeping_private_names with_pinned_visibility
port_definition Array.isPrefixOf with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.shrink.match_1 by_constructive_rules keeping_private_names
port_private_declaration Array.shrink.loop._f by_constructive_rules keeping_private_names
port_structural_code private Array.shrink.loop on_arg 2 keeping_private_names
port_definition Array.shrink with_native_code keeping_private_names with_pinned_visibility
port_definition Array.swapAt._auto_1 with_meta_code keeping_private_names with_pinned_visibility
port_definition Array.swapAt with_native_code keeping_private_names with_pinned_visibility
port_definition Array.swapAt! with_native_code keeping_private_names with_pinned_visibility
port_definition Array.swapIfInBounds with_native_code keeping_private_names with_pinned_visibility
port_definition Array.leftpad with_native_code keeping_private_names with_pinned_visibility
port_definition Array.rightpad with_native_code keeping_private_names with_pinned_visibility
port_definition Array.eraseIdx! with_native_code keeping_private_names with_pinned_visibility
port_definition Array.insertIdx! with_native_code keeping_private_names with_pinned_visibility

port_private_declaration Array.getEvenElems.match_1 keeping_private_names
port_definition Array.getEvenElems with_native_code keeping_private_names with_pinned_visibility

port_private_declaration PSigma.casesOn._arg_pusher by_constructive_rules keeping_private_names
port_alternative_proof Array.mapM.map._unary.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists.Equations by_constructive_rules
port_alternative_proof Array.mapM.map.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules
port_private_declaration Array.forIn'Unsafe.loop.match_1 by_constructive_rules keeping_private_names
port_definition Array.usize with_native_code keeping_private_names with_pinned_visibility
port_definition Array.singleton with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.popWhile._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.popWhile._proof_2 by_constructive_rules keeping_private_names
port_definition Array.popWhile with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.popWhile._proof_3 by_constructive_rules keeping_private_names
port_definition Array.modify with_native_code keeping_private_names with_pinned_visibility
port_definition Array.modifyOp with_native_code keeping_private_names with_pinned_visibility
port_alternative_proof Array.zipWithMAux._unary.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules
port_definition Array.reduceOption with_native_code keeping_private_names with_pinned_visibility
port_proof Array.usize.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.toListAppend with_native_code keeping_private_names with_pinned_visibility
port_definition Array.toListImpl with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.takeWhile.go._unary._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.takeWhile.go._unary by_constructive_rules keeping_private_names
port_private_declaration Array.takeWhile.go by_constructive_rules keeping_private_names
port_definition Array.takeWhile with_native_code keeping_private_names with_pinned_visibility
port_proof Array.take_eq_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instFunctor with_native_code keeping_private_names with_pinned_visibility
port_definition Array.getMax? with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.eraseReps.match_1 by_constructive_rules keeping_private_names
port_proof Array.findIdx?.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.getElem!_toList by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.partition with_native_code keeping_private_names with_pinned_visibility
port_proof PSigma.mk.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_proof Array.zipWithMAux.eq_def from OmegaChecks.InitPort.Alternatives.MonadicLists by_constructive_rules
port_private_declaration Array.findSomeRevM?.find.match_1 by_constructive_rules keeping_private_names
port_proof Array.mem_toArray by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.appendList with_native_code keeping_private_names with_pinned_visibility
port_proof Array.drop_eq_extract by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forM_eq_forM by_constructive_rules keeping_private_names with_pinned_visibility
port_proof Array.forIn'_eq_forIn' by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.eraseReps with_native_code keeping_private_names with_pinned_visibility
port_proof Array.pop.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.instHAppendList with_native_code keeping_private_names with_pinned_visibility
port_proof Array.swap.congr_simp by_constructive_rules keeping_private_names with_pinned_visibility
port_definition Array.insertIdxIfInBounds with_native_code keeping_private_names with_pinned_visibility
port_definition Array.findSome! with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Array.popWhile.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.popWhile.eq_1 by_constructive_rules keeping_private_names
port_proof Array.popWhile_empty by_reflexivity
port_proof Array.toArrayAux_eq by_constructive_rules keeping_private_names with_pinned_visibility

@[noinline] private def arrayFix := @Omega.WellFounded.Nat.fix

port_private_declaration Array.allDiffAuxAux.match_1 by_constructive_rules keeping_private_names
port_private_declaration Array.allDiffAuxAux._f by_constructive_rules keeping_private_names
port_structural_code private Array.allDiffAuxAux on_arg 5 keeping_private_names
port_private_declaration Array.allDiffAux._proof_1 by_constructive_rules keeping_private_names
port_private_declaration Array.allDiffAux keeping_private_names with_native_fix arrayFix
port_definition Array.allDiff with_native_code keeping_private_names with_pinned_visibility

port_alternative_definition Array.anyMUnsafe from OmegaChecks.InitPort.Alternatives.ArrayWord
port_alternative_definition Array.foldlMUnsafe from OmegaChecks.InitPort.Alternatives.WordFold
port_alternative_definition Array.foldrMUnsafe from OmegaChecks.InitPort.Alternatives.WordFold
port_alternative_definition Array.forIn'Unsafe from OmegaChecks.InitPort.Alternatives.WordForIn
port_alternative_definition Array.modifyMUnsafe from OmegaChecks.InitPort.Alternatives.ArrayWord

/- `Array.mapMUnsafe` and `Array.mapFinIdxMUnsafe` exit through an unchecked type cast when
the machine-word length is zero. At natural length `USize.size`, the zero-step exit would
return a nonempty array of `Empty` after mapping `Unit` to `Empty`. The witnesses
`OmegaChecks.InitBoundaries.ArrayCasts.map` and `mapIndexed` cover this case. -/

port_private_declaration Array.isPrefixOfAux.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.takeWhile.go._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.takeWhile.go.eq_def by_constructive_rules keeping_private_names
port_private_declaration Array.zipWithAll.go._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration Array.zipWithAll.go.eq_def by_constructive_rules keeping_private_names

port_direct_simp_rules
port_defeq_tags
attribute [instance] Omega.Array.instMembership
attribute [instance] Omega.Array.instGetElemUSizeLtNatToNatSize
attribute [instance] Omega.Array.instEmptyCollection
attribute [instance] Omega.Array.instInhabited
attribute [instance] Omega.Array.instBEq
attribute [instance] Omega.Array.instForIn'InferInstanceMembershipOfMonad
attribute [instance] Omega.Array.instForMOfMonad
attribute [instance] Omega.Array.instFunctor
attribute [instance] Omega.Array.instAppend
attribute [instance] Omega.Array.instHAppendList
attribute [instance] Omega.Array.instLT
attribute [instance] Omega.Array.instLE
attribute [instance] Omega.Array.instRepr

port_grind_pattern Array.size_set
port_grind_pattern Array.size_push
port_grind_pattern Array.toArray_toList
port_grind_pattern Array.getElem_toList
port_grind_pattern Array.getElem?_toList
port_grind_pattern List.mem_toArray
port_grind_pattern Array.getElem_mem
port_grind_pattern Array.emptyWithCapacity_eq
port_grind_pattern List.size_toArray
port_grind_pattern List.getElem_toArray
port_grind_pattern List.getElem?_toArray
port_grind_pattern List.getElem!_toArray
port_grind_pattern Array.getElem!_toList
port_grind_pattern Array.size_pop
port_grind_pattern Array.markLinear_eq
port_grind_pattern Array.propagateMark_eq
port_grind_pattern Array.size_swap
port_grind_pattern Array.take_eq_extract
port_grind_pattern Array.drop_eq_extract
port_grind_pattern Array.popWhile_empty
port_grind_pattern Array.size_eraseIdx

port_definition «term#[_,]» with_meta_code keeping_private_names with_pinned_visibility
port_definition «_aux_Init_Data_Array_Basic___macroRules_term#[_,]_1» with_meta_code keeping_private_names with_pinned_visibility
port_array_literal_syntax

recommended_spelling "empty" for "#[]" in [Omega.«term#[_,]»]
recommended_spelling "singleton" for "#[x]" in [Omega.«term#[_,]»]
