/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module
prelude
public import OmegaInit.Data.List.Control
public import OmegaInit.Data.List.OfFn
import OmegaInit.Data.List.Lemmas
import OmegaInit.GetElem
import OmegaInit.Data.Fin.Lemmas
import all OmegaInit.Data.Fin.Fold
import all OmegaInit.Prelude

port_definition List.finRange with_native_code
port_proof List.finRange_zero by_reflexivity

namespace Omega.List

private theorem rangeSucc {n : Nat} :
    Eq (finRange n.succ) (List.cons 0 (List.map Fin.succ (finRange n))) :=
  (ofFn_succ (f := fun i : Fin n.succ => i)).trans
    (congrArg (List.cons 0) (map_ofFn (g := Fin.succ) (f := fun i : Fin n => i)).symm)

private theorem rangeMember {n : Nat} (x : Fin n) : Membership.mem (finRange n) x :=
  (mem_ofFn (f := fun i : Fin n => i)).mpr ⟨x, rfl⟩

private theorem enumerateCast (n j : Nat) (h : Nat.le j n) (acc : List (Fin n)) (suffix : List (Fin n.succ)) :
    Eq (Fin.foldr.loop n.succ List.cons j (Nat.le_step h) (List.append (List.map Fin.castSucc acc) suffix))
      (List.append (List.map Fin.castSucc (Fin.foldr.loop n List.cons j h acc)) suffix) :=
  Nat.rec (motive := fun j => ∀ (h : Nat.le j n) (acc : List (Fin n)),
    Eq (Fin.foldr.loop n.succ List.cons j (Nat.le_step h) (List.append (List.map Fin.castSucc acc) suffix))
      (List.append (List.map Fin.castSucc (Fin.foldr.loop n List.cons j h acc)) suffix))
    (fun _ _ => rfl) (fun k ih hk xs => ih (Nat.le_of_succ_le hk) (List.cons (Fin.mk k hk) xs)) j h acc

private theorem rangeSuccLast {n : Nat} :
    Eq (finRange n.succ) (List.append (List.map Fin.castSucc (finRange n)) (List.cons (Fin.last n) List.nil)) :=
  enumerateCast n n (Nat.le_refl n) List.nil (List.cons (Fin.last n) List.nil)

end Omega.List
port_proof List.finRange_succ using Omega.List.rangeSucc
port_proof List.finRange_succ_last using Omega.List.rangeSuccLast

/- Open: List.ofFnM_succ compares the two effectful computations at each
finite input. FiniteSequence.firstEquivalence proves that its full pinned
type is equivalent to agreement with structural recursion from index zero. -/

port_proof List.length_finRange by_constructive_casts
port_proof List.getElem_finRange by_constructive_casts
port_alternative_proof List.finRange_reverse from OmegaChecks.InitPort.Alternatives.ListFinRange
port_proof List.mem_finRange using Omega.List.rangeMember

port_alternative_proof Fin.foldlM_eq_foldlM_finRange from OmegaChecks.InitPort.Alternatives.ListFinRange
port_alternative_proof Fin.foldrM_eq_foldrM_finRange from OmegaChecks.InitPort.Alternatives.ListFinRange
port_proof Fin.foldl_eq_finRange_foldl by_constructive_rules
port_proof Fin.foldr_eq_finRange_foldr by_constructive_rules

port_grind_pattern List.length_finRange
port_grind_pattern List.getElem_finRange
port_grind_pattern List.finRange_zero
port_grind_pattern List.finRange_reverse
port_grind_pattern List.mem_finRange
port_grind_pattern Fin.foldlM_eq_foldlM_finRange
port_grind_pattern Fin.foldrM_eq_foldrM_finRange
port_grind_pattern Fin.foldl_eq_finRange_foldl
port_grind_pattern Fin.foldr_eq_finRange_foldr
