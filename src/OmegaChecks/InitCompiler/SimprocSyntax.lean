module
prelude
public meta import Init.CbvSimproc
public meta import Init.Simproc
public meta import Init.Grind.Propagator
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

private meta def declaration (builtin definitional : Bool) : Macro := fun stx => do
  let id : Ident := ⟨stx[2]⟩
  let pattern : Term := ⟨stx[4]⟩
  let body : Term := ⟨stx[7]⟩
  let ty : Ident := if definitional then
    ⟨.ident .none "Lean.Meta.Simp.DSimproc".toRawSubstring `Lean.Meta.Simp.DSimproc []⟩
    else ⟨.ident .none "Lean.Meta.Simp.Simproc".toRawSubstring `Lean.Meta.Simp.Simproc []⟩
  let decl ← if builtin then `(command| def $id : $ty := $body)
    else `(command| meta def $id : $ty := $body)
  let register ← if builtin then `(command| builtin_simproc_pattern% $pattern => $id)
    else `(command| simproc_pattern% $pattern => $id)
  return mkNullNode #[decl.raw.setArg 0 (decl.raw[0].setArg 0 stx[0]), register.raw]

set_option backward.match.sparseCases false in
private meta def withSuffix (n : Name) : Name := n.modifyBase fun
  | .str p s => Name.mkStr p (String.Internal.append s "_proc")
  | other => Name.mkStr other "_proc"

private meta def escapedComponent (s : String) : String :=
  if !String.Internal.isEmpty s && isIdFirst (String.Internal.get s 0) &&
      Substring.Raw.Internal.all (Substring.Raw.Internal.drop s.toRawSubstring 1) isIdRest then s
  else if String.Internal.contains s '»' then s
  else String.Internal.append (String.Internal.append "«" s) "»"

set_option backward.match.sparseCases false in
private meta def inaccessible : Name → Bool
  | .anonymous => false
  | .str _ s => String.Internal.contains s '✝' || s == "_inaccessible"
  | .num p _ => inaccessible p

set_option backward.match.sparseCases false in
private meta def pseudoName : Name → Bool
  | .anonymous => false
  | .str .anonymous s => String.Internal.isPrefixOf "#" s || String.Internal.isPrefixOf "?" s
  | .num .anonymous _ => false
  | .str p _ | .num p _ => pseudoName p

set_option backward.match.sparseCases false in
private meta def rendered (escape : Bool) : Name → String
  | .anonymous => "[anonymous]"
  | .str .anonymous s => if escape then escapedComponent s else s
  | .num .anonymous n => Nat.repr n
  | .str p s => String.Internal.append (String.Internal.append (rendered escape p) ".") (if escape then escapedComponent s else s)
  | .num p n => String.Internal.append (String.Internal.append (rendered escape p) ".") (Nat.repr n)

private meta def attributeCommand (kind phase : Syntax) (id : Ident) (parserName : Name) (key : String) : MacroM Syntax := do
  let attr ← `(command| attribute [simproc] $id)
  let payload := mkNode parserName #[mkAtom key, phase]
  let instanceNode := (attr.raw[2][0].setArg 0 kind).setArg 1 payload
  return attr.raw.setArg 2 (attr.raw[2].setArg 0 instanceNode)

private meta def attributeFor (builtin explicit : Bool) (kind phase : Syntax) (id : Ident) (ext : Name) : MacroM Syntax := do
  if ext == `simp then
    attributeCommand kind phase id (if builtin then `Lean.Parser.Attr.simprocBuiltinAttr else if explicit then `simprocAttr else `Lean.Parser.Attr.simprocAttr)
      (if builtin then "builtin_simproc" else "simproc")
  else if ext == `seval then
    attributeCommand kind phase id (if builtin then `Lean.Parser.Attr.sevalprocBuiltinAttr else `sevalprocAttr)
      (if builtin then "builtin_sevalproc" else "sevalproc")
  else
    let n := withSuffix ext
    let escape := !inaccessible n && !n.hasMacroScopes && !pseudoName n && n != `_
    attributeCommand kind phase id (Name.append `Parser.Attr n) (rendered escape n)

private meta def registration (builtin definitional : Bool) : Macro := fun stx => do
  let id : Ident := ⟨stx[5]⟩
  let pattern : Term := ⟨stx[7]⟩
  let body : Term := ⟨stx[10]⟩
  let decl ← if builtin then
    if definitional then `(command| builtin_dsimproc_decl $id ($pattern) := $body) else `(command| builtin_simproc_decl $id ($pattern) := $body)
    else if definitional then `(command| dsimproc_decl $id ($pattern) := $body) else `(command| simproc_decl $id ($pattern) := $body)
  let explicit := !stx[4].getArgs.isEmpty
  let ids := if explicit then (Syntax.TSepArray.getElems (⟨stx[4][1].getArgs⟩ : Syntax.TSepArray `ident ",")).toList.map (·.raw.getId)
    else [`simp]
  if builtin && explicit && !(ids == [`seval] || ids == [`simp, `seval]) then Macro.throwUnsupported
  let attrs ← ids.mapM (attributeFor builtin explicit stx[1] stx[3] id)
  return mkNullNode ((decl.raw.setArg 0 stx[0] :: attrs).toArray)

public meta def simprocDecl := declaration false false
public meta def dsimprocDecl := declaration false true
public meta def builtinSimprocDecl := declaration true false
public meta def builtinDsimprocDecl := declaration true true
public meta def regularSimproc := registration false false
public meta def regularDSimproc := registration false true
public meta def builtinSimproc := registration true false
public meta def builtinDsimproc := registration true true

/-- Use the fixed type name from the builtin propagator command. -/
public meta def builtinGrindPropagator : Macro := fun stx => do
  let name : Ident := ⟨stx[2]⟩
  let target : Ident := ⟨stx[4]⟩
  let body : Term := ⟨stx[6]⟩
  let ty : Ident := ⟨.ident .none "Lean.Meta.Grind.Propagator".toRawSubstring `Lean.Meta.Grind.Propagator []⟩
  let cmd ← `(command| def $name:ident : $ty := $body)
  let attr ← `(command| attribute [builtin_grind_propagator ↑ $target] $name)
  let info := cmd.raw.getHeadInfo
  let doc := Syntax.node info nullKind stx[0].getArgs
  let entry := attr.raw[2][0]
  let entry := entry.setArg 1 (entry[1].setArg 1 stx[3])
  return .node info nullKind #[cmd.raw.setArg 0 (cmd.raw[0].setArg 0 doc), attr.raw.setArg 2 (attr.raw[2].setArg 0 entry)]

/-- The standalone basis supports constructive proof search. The pinned solver
normalizes every goal with the propositional-extensionality theorem `eq_false`. -/
public meta def constructiveGrind : Macro := fun stx => do
  unless stx[1][0].getArgs.isEmpty && stx[2].getArgs.isEmpty && stx[3].getArgs.isEmpty && stx[4].getArgs.isEmpty do
    Macro.throwUnsupported
  `(tactic| first
    | assumption
    | exact Eq.refl _
    | solve_by_elim only [*]
    | solve_by_elim only [*, Eq.refl, Eq.symm, Eq.trans, congrArg])

end OmegaChecks.InitCompiler.SimprocSyntax
