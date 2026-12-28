/-
Copyright (c) 2023 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Hendrix, Harun Khan, Alex Keizer, Abdalrhman M Mohamed, Siddharth Bhat
-/
module
prelude
import OmegaInit.Ext
public import OmegaInit.Data.BitVec.Basic
public import OmegaInit.PropLemmas
import OmegaInit.Classical
import OmegaInit.Data.BitVec.Bootstrap
import all OmegaInit.Data.BitVec.Basic
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Nat.Order
import OmegaInit.Omega

port_proof BitVec.forall_cons_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_definition BitVec.instDecidableForallBitVecSucc with_native_code keeping_private_names with_pinned_visibility
port_alternative_definition BitVec.instDecidableExistsBitVecSucc from OmegaChecks.InitPort.Alternatives.Word.Quantifiers
port_definition BitVec.instDecidableForallBitVec.match_1 with_native_code keeping_private_names with_pinned_visibility
port_equation_metadata BitVec.instDecidableForallBitVec.match_1
port_definition BitVec.instDecidableForallBitVecZero.match_1 with_native_code keeping_private_names with_pinned_visibility
port_equation_metadata BitVec.instDecidableForallBitVecZero.match_1
port_proof BitVec.instDecidableForallBitVecZero._proof_3 by_constructive_rules keeping_private_names with_pinned_visibility
port_proof BitVec.instDecidableForallBitVecZero._proof_1 by_constructive_rules keeping_private_names with_pinned_visibility
port_definition BitVec.instDecidableForallBitVecZero with_native_code keeping_private_names with_pinned_visibility
port_definition BitVec.instDecidableForallBitVec._f with_native_code keeping_private_names with_pinned_visibility
port_definition BitVec.instDecidableForallBitVec keeping_private_names with_pinned_visibility

namespace Omega.BitVec

/-- At a successor width, decide the predicate for both values of the leading bit. -/
private theorem forallCode (n : Nat) (p : BitVec n → Prop) [d : DecidablePred p] :
    Eq (@instDecidableForallBitVec n p d)
      (Nat.casesOn (motive := fun k => (q : BitVec k → Prop) → DecidablePred q → Decidable (∀ x, q x)) n
        (fun q dec => @instDecidableForallBitVecZero q (dec _))
        (fun k q dec => @instDecidableForallBitVecSucc k q dec
          (Bool.instDecidableForallOfDecidablePred (fun b => ∀ v, q (cons b v))
            (inst := fun b => @instDecidableForallBitVec k (fun v => q (cons b v)) (fun v => dec (cons b v)))))
        p d) :=
  Subsingleton.elim _ _

end Omega.BitVec

port_pointwise_code BitVec.instDecidableForallBitVec using Omega.BitVec.forallCode

port_proof BitVec.forall_zero_iff by_constructive_rules keeping_private_names with_pinned_visibility
port_alternative_definition BitVec.instDecidableExistsBitVecZero from OmegaChecks.InitPort.Alternatives.Word.Quantifiers
port_definition BitVec.instDecidableExistsBitVec with_native_code keeping_private_names with_pinned_visibility
port_definition BitVec.instDecidableForallBitVec._sunfold with_native_code keeping_private_names with_pinned_visibility

attribute [instance] Omega.BitVec.instDecidableForallBitVecZero
attribute [instance] Omega.BitVec.instDecidableForallBitVecSucc
attribute [instance] Omega.BitVec.instDecidableExistsBitVecZero
attribute [instance] Omega.BitVec.instDecidableExistsBitVecSucc
attribute [instance] Omega.BitVec.instDecidableForallBitVec
attribute [instance] Omega.BitVec.instDecidableExistsBitVec
