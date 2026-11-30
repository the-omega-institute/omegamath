/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Leonardo de Moura, Mario Carneiro
-/
module

prelude
public import OmegaInit.Data.String.Modify
import OmegaInit.Data.Repr
import all OmegaInit.Data.Nat.Bitwise.Lemmas

port_native_records String.Legacy.Iterator
port_definition instReprIterator.match_1 keeping_private_names with_pinned_visibility
port_definition instReprIterator with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.remainingBytes.match_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.remainingToString with_native_code keeping_private_names with_pinned_visibility
port_definition instToStringIterator with_native_code keeping_private_names with_pinned_visibility
port_definition String.Iterator keeping_private_names with_pinned_visibility
port_definition String.Legacy.mkIterator with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.iter with_native_code keeping_private_names with_pinned_visibility
port_definition String.mkIterator with_native_code keeping_private_names with_pinned_visibility
port_private_declaration Substring.Raw.toLegacyIterator.match_1 by_constructive_rules keeping_private_names
port_definition Substring.Raw.toLegacyIterator with_native_code keeping_private_names with_pinned_visibility
port_definition Substring.toIterator with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.curr with_native_code keeping_private_names with_pinned_visibility
port_definition String.Iterator.curr with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.hasNext with_native_code keeping_private_names with_pinned_visibility
port_definition String.Iterator.hasNext with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.next with_native_code keeping_private_names with_pinned_visibility
port_definition String.Iterator.next with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.instDecidableEqIterator.decEq.match_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.noConfusionType keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.noConfusion keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.mk.noConfusion keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.instDecidableEqIterator.decEq._proof_2 by_constructive_rules keeping_private_names
port_private_declaration String.Legacy.instDecidableEqIterator.decEq._proof_3 by_constructive_rules keeping_private_names
port_private_declaration String.Legacy.instDecidableEqIterator.decEq._proof_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.instDecidableEqIterator.decEq with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.instDecidableEqIterator with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.instInhabitedIterator.default with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.instInhabitedIterator with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.instSizeOfIterator with_native_code keeping_private_names with_pinned_visibility
port_proof String.rawEndPos.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.atEnd with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.ctorIdx keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.curr'._proof_1 by_constructive_rules keeping_private_names
port_private_declaration String.Legacy.Iterator.curr'.match_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.curr' with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.extract with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.find._unary._proof_1 by_constructive_rules keeping_private_names
port_proof String.Legacy.Iterator.sizeOf_next_lt_of_hasNext by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Legacy.Iterator.sizeOf_next_lt_of_atEnd by_constructive_rules keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.find._unary._proof_2 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.find._unary keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.find with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.foldUntil._sparseCasesOn_1 by_sparse_cases keeping_private_names
port_private_declaration String.Legacy.Iterator.foldUntil.match_1 by_constructive_rules keeping_private_names
port_private_declaration String.Legacy.Iterator.foldUntil._unary._proof_2 by_constructive_rules keeping_private_names
port_private_declaration String.Legacy.Iterator.foldUntil._unary._proof_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.foldUntil._unary keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.foldUntil keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.foldUntil._unary.eq_def by_pointwise_recursion keeping_private_names
port_private_declaration String.Legacy.Iterator.foldUntil.eq_def by_pointwise_recursion keeping_private_names
namespace Omega.String.Legacy.Iterator

private theorem foldCode {α : Type u} (it : Iterator) (init : α) (f : α → Char → Option α) :
    Eq (foldUntil it init f)
      (ite (Eq it.atEnd Bool.true) (Prod.mk init it)
        (Option.casesOn (f init it.curr) (Prod.mk init it) (fun a => foldUntil it.next a f))) :=
  let explicit := fun x : Option α =>
    Option.casesOn x (Prod.mk init it) (fun a => foldUntil it.next a f)
  let pinned := fun x : Option α =>
    foldUntil.match_1 (fun _ => Prod α Iterator) x (fun a => foldUntil it.next a f) (fun _ => Prod.mk init it)
  let branches := fun x : Option α =>
    Option.casesOn (motive := fun v => Eq (pinned v) (explicit v)) x Omega.rfl (fun _ => Omega.rfl)
  (foldUntil.eq_def it init f).trans
    (congrArg (fun tail => ite (Eq it.atEnd Bool.true) (Prod.mk init it) tail) (branches (f init it.curr)))

end Omega.String.Legacy.Iterator
port_pointwise_code String.Legacy.Iterator.foldUntil using Omega.String.Legacy.Iterator.foldCode
port_private_declaration String.Legacy.Iterator.forward.match_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.forward._f with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.forward keeping_private_names with_pinned_visibility
port_structural_code String.Legacy.Iterator.forward on_arg 2 using
  fun it n => Nat.casesOn (motive := fun _ => Omega.String.Legacy.Iterator) n it
    (fun k => Omega.String.Legacy.Iterator.forward (Omega.String.Legacy.Iterator.next it) k)
port_definition String.Legacy.Iterator.hasPrev with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.next' with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.nextn._f with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.nextn keeping_private_names with_pinned_visibility
port_structural_code String.Legacy.Iterator.nextn on_arg 2 using
  fun it n => Nat.casesOn (motive := fun _ => Omega.String.Legacy.Iterator) n it
    (fun k => Omega.String.Legacy.Iterator.nextn (Omega.String.Legacy.Iterator.next it) k)
port_definition String.Legacy.Iterator.pos with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.prev with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.prevn._f with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.prevn keeping_private_names with_pinned_visibility
port_structural_code String.Legacy.Iterator.prevn on_arg 2 using
  fun it n => Nat.casesOn (motive := fun _ => Omega.String.Legacy.Iterator) n it
    (fun k => Omega.String.Legacy.Iterator.prevn (Omega.String.Legacy.Iterator.prev it) k)
port_definition String.Legacy.Iterator.remainingBytes with_native_code keeping_private_names with_pinned_visibility
port_private_declaration String.Legacy.Iterator.setCurr.match_1 by_constructive_rules keeping_private_names
port_definition String.Legacy.Iterator.setCurr with_native_code keeping_private_names with_pinned_visibility
port_proof String.Legacy.Iterator.sizeOf_eq by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.toEnd with_native_code keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator.toString with_native_code keeping_private_names with_pinned_visibility
port_proof String.Legacy.Iterator.mk.inj by_constructive_rules keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator._sizeOf_1 keeping_private_names with_pinned_visibility
port_definition String.Legacy.Iterator._sizeOf_inst keeping_private_names with_pinned_visibility
port_proof String.Legacy.Iterator.mk.sizeOf_spec by_constructive_rules keeping_private_names with_pinned_visibility
port_proof String.Pos.Raw.atEnd.eq_1 by_constructive_rules keeping_private_names with_pinned_visibility

attribute [instance] Omega.String.Legacy.Iterator._sizeOf_inst
attribute [instance] Omega.String.Legacy.instDecidableEqIterator
attribute [instance] Omega.String.Legacy.instInhabitedIterator
attribute [instance] Omega.String.Legacy.instSizeOfIterator
attribute [instance] Omega.instReprIterator
attribute [instance] Omega.instToStringIterator

port_deprecation String.Iterator
port_deprecation String.iter
port_deprecation String.mkIterator
port_deprecation String.Iterator.curr
port_deprecation String.Iterator.next
port_deprecation String.Iterator.hasNext
port_deprecation Substring.toIterator

/- String.Legacy.Iterator.mk.injEq remains open at its pinned proposition equality.
The strict mk.inj recovers both field equalities, and the inventory checks both
implications of mk.injEq for all cursor values. -/
