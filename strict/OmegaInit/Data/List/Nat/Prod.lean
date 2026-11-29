/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module
prelude
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.List.Lemmas
import OmegaInit.Data.Nat.Lemmas
public import OmegaInit.Data.Zero

namespace Omega.List

private theorem proveReplicateProdNat {n a : Nat} :
    Eq (prod (replicate n a)) (Nat.pow a n) :=
  Nat.rec (motive := fun k => Eq (prod (replicate k a)) (Nat.pow a k)) rfl
    (fun k ih => (congrArg (Nat.mul a) ih).trans
      ((Nat.mul_comm a (Nat.pow a k)).trans (Nat.pow_succ a k).symm)) n

private theorem proveProdAppendNat {xs ys : List Nat} :
    Eq (prod (List.append xs ys)) (Nat.mul (prod xs) (prod ys)) := prod_append

private theorem proveProdReverseNat (xs : List Nat) : Eq (prod (reverse xs)) (prod xs) :=
  prod_reverse xs

private theorem proveProdZeroNat {l : List Nat} :
    Iff (Eq (prod l) 0) (Exists (fun x => And (Mem x l) (Eq x 0))) :=
  List.rec (motive := fun xs => Iff (Eq (prod xs) 0) (Exists (fun x => And (Mem x xs) (Eq x 0))))
    (Iff.intro (fun h => False.elim (Nat.noConfusion h))
      (fun h => h.elim (fun _ hm => False.elim (not_mem_nil hm.left))))
    (fun a xs ih => Iff.intro
      (fun h => (Nat.mul_eq_zero.mp h).elim
        (fun eq => Exists.intro a (And.intro (Mem.head xs) eq))
        (fun eq => (ih.mp eq).elim (fun x hx =>
          Exists.intro x (And.intro (Mem.tail a hx.left) hx.right))))
      (fun h => Nat.mul_eq_zero.mpr (h.elim (fun x hx => (mem_cons.mp hx.left).elim
        (fun eq => Or.inl (eq.symm.trans hx.right))
        (fun mem => Or.inr (ih.mpr (Exists.intro x (And.intro mem hx.right)))))))) l

end Omega.List

port_proof List.prod_eq_zero_iff_exists_zero_nat using Omega.List.proveProdZeroNat
port_private_declaration List.prod_pos_iff_forall_pos_nat.match_1_3 keeping_private_names
port_proof List.prod_pos_iff_forall_pos_nat by_constructive_casts
port_proof List.prod_replicate_nat using Omega.List.proveReplicateProdNat
port_proof List.prod_append_nat using Omega.List.proveProdAppendNat
port_proof List.prod_reverse_nat using Omega.List.proveProdReverseNat
port_private_declaration List.prod_eq_foldl_nat._simp_1_1 by_reflexivity
port_alternative_proof List.prod_eq_foldl_nat from OmegaChecks.InitPort.Alternatives.ListNat

attribute [simp] Omega.List.prod_replicate_nat

/- The pinned proofs of the following private simp lemmas use propext. Their
proposition equalities remain open at these names.
  List.prod_eq_zero_iff_exists_zero_nat._simp_1_1
  List.prod_pos_iff_forall_pos_nat._simp_1_1
  List.prod_pos_iff_forall_pos_nat._simp_1_2 -/
