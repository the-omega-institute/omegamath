/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module
prelude
public import OmegaInit.Data.Vector.Basic
import all OmegaInit.Data.Vector.Basic
import OmegaInit.Data.Vector.Lemmas
import OmegaInit.Data.Array.OfFn
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.List.FinRange
import OmegaInit.GetElem

port_definition Vector.finRange with_native_code with_pinned_visibility
port_proof Vector.finRange_zero by_reflexivity
public theorem Omega.Vector.finRange_succ._proof_2 {n : Omega.Nat} :
    Omega.Eq (Omega.Nat.add 1 n) (Omega.Nat.add n 1) := Omega.Nat.add_comm _ _

namespace Omega.Vector

attribute [local semireducible] Vector.finRange

private theorem rangeIndex {n i : Nat} (h : Nat.lt i n) :
    Eq (@GetElem.getElem _ _ _ _ instGetElemNatLt (Vector.finRange n) i h) (Fin.mk i h) :=
  (@getElem_congr_coll _ _ _ _ List.instGetElemNatLtLength _ _ i _
    (Array.toList_ofFn (f := fun j : Fin n => j))).trans (List.getElem_ofFn _)

private theorem rangeSucc {n : Nat} :
    Eq (Vector.finRange n.succ)
      (Vector.cast (Nat.add_comm 1 n)
        (Vector.append (Vector.mk (Array.push Array.empty (0 : Fin n.succ)) Omega.rfl)
          ((Vector.finRange n).map Fin.succ))) :=
  toArray_inj.mp ((Array.ofFn_succ' (f := fun i : Fin n.succ => i)).trans
    (congrArg (Array.append (Array.push Array.empty (0 : Fin n.succ))) (Array.map_ofFn (g := Fin.succ)).symm))

private theorem rangeSuccLast {n : Nat} :
    Eq (Vector.finRange n.succ) (Vector.append ((Vector.finRange n).map Fin.castSucc)
      (Vector.mk (Array.push Array.empty (Fin.last n)) Omega.rfl)) :=
  toArray_inj.mp ((Array.ofFn_succ (f := fun i : Fin n.succ => i)).trans
    ((congrArg (fun xs => Array.push xs (Fin.last n)) (Array.map_ofFn (g := Fin.castSucc)).symm).trans
      Array.push_eq_append))

private theorem rangeReverse {n : Nat} : Eq (Vector.finRange n).reverse ((Vector.finRange n).map Fin.rev) :=
  let contents : Eq (Vector.finRange n).toArray.toList (List.finRange n) := Array.toList_ofFn
  toArray_inj.mp (Array.ext' (Array.toList_reverse.trans ((congrArg List.reverse contents).trans
    (List.finRange_reverse.trans ((congrArg (List.map Fin.rev) contents.symm).trans Array.toList_map.symm)))))

end Omega.Vector

port_proof Vector.getElem_finRange using Omega.Vector.rangeIndex
port_proof Vector.finRange_succ using Omega.Vector.rangeSucc
port_proof Vector.finRange_succ_last using Omega.Vector.rangeSuccLast
port_proof Vector.finRange_reverse using Omega.Vector.rangeReverse
