module
prelude
public meta import Init.Data.BitVec.Basic

/-! Bitvector literal macros elaborate to the constructors of the strict namespace. -/

open Lean
namespace OmegaChecks.InitCompiler.HostedBitVec

private meta def constructorIdent (src : Syntax) (spelling : String) (c : Name) : Ident :=
  ⟨.ident src.getHeadInfo spelling.toRawSubstring (addMacroScope `_internal c reservedMacroScope) [.decl c []]⟩

public meta def expandLiteral : Macro
  | stx@`($i:num#$n) => do
    let ctor := constructorIdent stx "Omega.BitVec.ofNat" `Omega.BitVec.ofNat
    if ← Macro.hasDecl `BitVec.ofNat then
      let host := constructorIdent stx "BitVec.ofNat" `BitVec.ofNat
      `(by first | exact $ctor $n $i | exact $host $n $i)
    else `($ctor $n $i)
  | _ => Macro.throwUnsupported

open scoped BitVec in
public meta def expandBounded : Macro
  | stx@`($i#'$p) => do
    let ctor := constructorIdent stx "Omega.BitVec.ofNatLT" `Omega.BitVec.ofNatLT
    if ← Macro.hasDecl `BitVec.ofNatLT then
      let host := constructorIdent stx "BitVec.ofNatLT" `BitVec.ofNatLT
      `(by first | exact $ctor $i $p | exact $host $i $p)
    else `($ctor $i $p)
  | _ => Macro.throwUnsupported

end OmegaChecks.InitCompiler.HostedBitVec
