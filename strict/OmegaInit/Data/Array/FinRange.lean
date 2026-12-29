/-
Copyright (c) 2024 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module
prelude
public import OmegaInit.Data.Array.Basic
import OmegaInit.Data.Array.OfFn
import OmegaInit.Data.Array.Lemmas
import OmegaInit.Data.Fin.Lemmas
import OmegaInit.Data.List.FinRange
import OmegaInit.GetElem

port_definition Array.finRange with_native_code with_pinned_visibility
port_proof Array.finRange.eq_1 by_reflexivity

namespace Omega.Array

private theorem rangeSize {n : Nat} : Eq (Array.finRange n).size n :=
  size_ofFn (f := fun i : Fin n => i)

end Omega.Array

port_proof Array.size_finRange using Omega.Array.rangeSize

namespace Omega.Array

private theorem rangeIndex {n i : Nat} (h : Nat.lt i (Array.finRange n).size) :
    Eq (@GetElem.getElem _ _ _ _ instGetElemNatLtSize (Array.finRange n) i h)
      (Fin.cast size_finRange ⟨i, h⟩) :=
  (@getElem_congr_coll _ _ _ _ List.instGetElemNatLtLength _ _ i h
    (toList_ofFn (f := fun j : Fin n => j))).trans (List.getElem_ofFn _)

private theorem rangeSucc {n : Nat} :
    Eq (Array.finRange n.succ)
      (Array.append (Array.push Array.empty (0 : Fin n.succ)) ((Array.finRange n).map Fin.succ)) :=
  (ofFn_succ' (f := fun i : Fin n.succ => i)).trans
    (congrArg (Array.append (Array.push Array.empty (0 : Fin n.succ))) (map_ofFn (g := Fin.succ)).symm)

private theorem rangeSuccLast {n : Nat} :
    Eq (Array.finRange n.succ)
      (Array.append ((Array.finRange n).map Fin.castSucc) (Array.push Array.empty (Fin.last n))) :=
  (ofFn_succ (f := fun i : Fin n.succ => i)).trans
    ((congrArg (fun xs => Array.push xs (Fin.last n)) (map_ofFn (g := Fin.castSucc)).symm).trans push_eq_append)

end Omega.Array

port_proof Array.getElem_finRange using Omega.Array.rangeIndex
port_proof Array.finRange_zero by_reflexivity
port_proof Array.finRange_succ using Omega.Array.rangeSucc
port_proof Array.finRange_succ_last using Omega.Array.rangeSuccLast

namespace Omega.Array

private theorem rangeReverse {n : Nat} : Eq (Array.finRange n).reverse ((Array.finRange n).map Fin.rev) :=
  let contents : Eq (Array.finRange n).toList (List.finRange n) := toList_ofFn
  ext' (toList_reverse.trans ((congrArg List.reverse contents).trans
    (List.finRange_reverse.trans ((congrArg (List.map Fin.rev) contents.symm).trans toList_map.symm))))

end Omega.Array

port_proof Array.finRange_reverse using Omega.Array.rangeReverse
