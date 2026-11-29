/-
Copyright (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo de Moura
-/
module
prelude
public import OmegaInit.Data.List.Basic
import OmegaInit.Data.Array.Bootstrap
import OmegaInit.Data.List.Lemmas

port_private_declaration List.splitOnPPrepend.match_1
port_definition List.splitOnPPrepend._f
port_definition List.splitOnPPrepend

namespace Omega.List

/-- The current segment and the completed segments are accumulated in reverse order. -/
private def splitTail {α : Type u} (p : α → Bool) (xs seg : List α) (out : List (List α)) :
    List (List α) :=
  let state := foldl (fun (state : Prod (List α) (List (List α))) x =>
    ite (Eq (p x) Bool.true) (Prod.mk nil (cons (reverse state.fst) state.snd))
      (Prod.mk (cons x state.fst) state.snd)) (Prod.mk seg out) xs
  reverseAux state.snd (cons (reverse state.fst) nil)

private theorem splitTail_eq {α : Type u} (p : α → Bool) (xs seg : List α) (out : List (List α)) :
    Eq (reverseAux out (splitOnPPrepend p xs seg)) (splitTail p xs seg out) :=
  List.rec (motive := fun xs => ∀ seg out,
    Eq (reverseAux out (splitOnPPrepend p xs seg)) (splitTail p xs seg out))
    (fun _ _ => Omega.rfl)
    (fun x xs ih seg out =>
      let step := fun bit => ite (Eq bit Bool.true)
        (Prod.mk nil (cons (reverse seg) out)) (Prod.mk (cons x seg) out)
      let parts := fun bit => ite (Eq bit Bool.true)
        (cons (reverse seg) (splitOnPPrepend p xs nil)) (splitOnPPrepend p xs (cons x seg))
      Bool.casesOn (motive := fun bit =>
        Eq (reverseAux out (parts bit)) (splitTail p xs (step bit).fst (step bit).snd))
        (p x) (ih (cons x seg) out) (ih nil (cons (reverse seg) out))) xs seg out

private theorem splitCode {α : Type u} (p : α → Bool) (xs acc : List α) :
    Eq (splitOnPPrepend p xs acc) (splitTail p xs acc nil) :=
  splitTail_eq p xs acc nil

end Omega.List

port_pointwise_code List.splitOnPPrepend using Omega.List.splitCode
port_definition List.splitOnP with_native_code
port_definition List.splitOnP.go
port_deprecation List.splitOnP.go
port_alternative_definition List.splitOnPTR from OmegaChecks.InitPort.Alternatives.List.SplitOn
port_equation_metadata List.splitOnPTR
port_proof List.splitOnP_eq_splitOnPTR by_reflexivity
attribute [csimp] Omega.List.splitOnP_eq_splitOnPTR
port_definition List.splitOn with_native_code
port_equation_metadata List.splitOn
