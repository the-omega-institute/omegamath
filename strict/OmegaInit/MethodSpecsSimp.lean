/-
Copyright (c) 2025 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joachim Breitner
-/

module
prelude
public import OmegaInit.Prelude

/-! Rewrite homogeneous operations to their heterogeneous form in generated method specifications. -/

port_proof Add.add_eq_hAdd
port_proof Sub.sub_eq_hSub
port_proof Mul.mul_eq_hMul
port_proof Div.div_eq_hDiv
port_proof Mod.mod_eq_hMod
port_proof Pow.pow_eq_hPow
port_proof SMul.smul_eq_hSMul
port_proof Mul.mul_eq_smul
port_proof Append.append_eq_hAppend
port_proof OrElse.orElse_eq_hOrElse
port_proof AndThen.andThen_eq_hAndThen
port_proof AndOp.andOp_hAnd
port_proof XorOp.xor_hXor
port_proof OrOp.or_hOr
port_proof ShiftLeft.shiftLeft_hShiftLeft
port_proof ShiftRight.shiftRight_hShiftRight

namespace Omega
attribute [defeq, method_specs_simp]
  Add.add_eq_hAdd Sub.sub_eq_hSub Mul.mul_eq_hMul Div.div_eq_hDiv Mod.mod_eq_hMod
  Pow.pow_eq_hPow SMul.smul_eq_hSMul Mul.mul_eq_smul Append.append_eq_hAppend
  OrElse.orElse_eq_hOrElse AndThen.andThen_eq_hAndThen AndOp.andOp_hAnd XorOp.xor_hXor
  OrOp.or_hOr ShiftLeft.shiftLeft_hShiftLeft ShiftRight.shiftRight_hShiftRight
end Omega

public section
namespace Add
export _root_.Omega.Add (add_eq_hAdd)
end Add
