module
prelude
public meta import Init.CbvSimproc
public meta import Init.Meta.Defs

open Lean
namespace OmegaChecks.InitCompiler.SimprocSyntax

/-- Build the two commands of a declaration, retaining the optional documentation
and using an unscoped type identifier as in the pinned macro. -/
private meta def cbvDeclaration (builtin : Bool) : Macro := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let pattern : Term := ⟨stx[4]⟩
  let body : Term := ⟨stx[7]⟩
  let ty : Ident := ⟨.ident .none "Lean.Meta.Sym.Simp.Simproc".toRawSubstring `Lean.Meta.Sym.Simp.Simproc []⟩
  let decl ← if builtin then `(command| def $id : $ty := $body)
    else `(command| meta def $id : $ty := $body)
  let decl := decl.raw.setArg 0 (decl.raw[0].setArg 0 stx[0])
  let register ← if builtin then `(command| builtin_cbv_simproc_pattern% $pattern => $id)
    else `(command| cbv_simproc_pattern% $pattern => $id)
  return mkNullNode #[decl, register.raw]

private meta def cbvRegistration (builtin : Bool) : Macro := fun stx => do
  let id : Ident := ⟨stx[4]⟩
  let pattern : Term := ⟨stx[6]⟩
  let body : Term := ⟨stx[9]⟩
  let decl ← if builtin then `(command| builtin_cbv_simproc_decl $id ($pattern) := $body)
    else `(command| cbv_simproc_decl $id ($pattern) := $body)
  let attr ← if builtin then `(command| attribute [builtin_cbv_simproc] $id)
    else `(command| attribute [cbv_simproc] $id)
  let attrInstance := attr.raw[2][0]
  let withPhase := attrInstance[1].setArg 1 stx[3]
  let withScope := (attrInstance.setArg 0 stx[1]).setArg 1 withPhase
  return mkNullNode #[decl.raw.setArg 0 stx[0], attr.raw.setArg 2 (attr.raw[2].setArg 0 withScope)]

public meta def cbvDecl := cbvDeclaration false
public meta def builtinCbvDecl := cbvDeclaration true
public meta def cbv := cbvRegistration false
public meta def builtinCbv := cbvRegistration true

end OmegaChecks.InitCompiler.SimprocSyntax
