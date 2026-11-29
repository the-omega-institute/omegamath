module
public import Lean
public import OmegaChecks.InitCompiler.RootNames

open Lean Meta

namespace InitKernelPort

/-- Preserve the private name's lexical prefix even when a later module emits
an equation for a declaration originally defined in a different module. -/
public def portName (n : Name) : Name :=
  if OmegaChecks.InitCompiler.RootNames.usesRoot n then n
  else if let some user := privateToUserName? n then
    if let some lexical := privatePrefix? n then
      if (`_private.Init).isPrefixOf lexical && isPrivatePrefix lexical then
        lexical.replacePrefix `_private.Init `_private.OmegaInit ++ (`Omega ++ user)
      else `Omega ++ n
    else `Omega ++ n
  else `Omega ++ n

/-- Replace recursively inside projection subjects, preserving binder syntax and universe levels. -/
public partial def translate (rename : Name → Name) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => some (.const (rename n) ls)
    | .proj owner field target => some (.proj (rename owner) field (translate rename target))
    | .lit (.strVal s) => some (OmegaChecks.InitCompiler.RootNames.stringTerm s)
    | _ => none

/-- Select named rewrite proofs reconstructed at the defining module, including the
proposition equality obtained by eliminating a string cast. -/
public def hasPortedSimpProof (rule : Meta.SimpTheorem) (available : Name → Bool) : Bool :=
  let origin := rule.origin.key
  available (portName origin) && (rule.proof.isConstOf origin ||
    (origin == `String.Pos.splits_cast_iff && rule.proof.isConstOf `String.Pos.splits_cast_iff._simp_1 &&
      available (portName `String.Pos.splits_cast_iff._simp_1)))

/-- Preserve the pinned simp discrimination keys, orientation and proof. -/
public def translateSimpRule (rule : Meta.SimpTheorem) (name : Name) (post inv : Bool) : Meta.SimpTheorem :=
  let keys := rule.keys.flatMap fun
    | .const n arity => #[.const (portName n) arity]
    | .proj n field arity => #[.proj (portName n) field arity]
    | .lit (.strVal "") => #[.const `Omega.String.ofList 1, .const `Omega.List.nil 1, .const `Omega.Char 0]
    | key => #[key]
  {rule with keys, origin := .decl name post inv, proof := translate portName rule.proof}

public def translateSymSimpRule (rule : Sym.Simp.Theorem) : Sym.Simp.Theorem := Id.run do
  let rename := InitKernelPort.portName
  let convert := InitKernelPort.translate rename
  let p := rule.pattern
  let pattern := { p with
    varTypes := p.varTypes.map convert
    pattern := convert p.pattern
    fnInfos := p.fnInfos.mapKey rename }
  return { rule with expr := convert rule.expr, rhs := convert rule.rhs, pattern }

private def flags (info : Sym.ProofInstInfo) := info.argsInfo.map fun a => (a.isProof, a.isInstance)

public def sameSymSimpRule (a b : Sym.Simp.Theorem) : Bool :=
  let x := a.pattern
  let y := b.pattern
  a.expr.equal b.expr && a.rhs.equal b.rhs && a.perm == b.perm && a.rhsVarMask == b.rhsVarMask &&
    x.pattern.equal y.pattern && x.levelParams == y.levelParams &&
    x.varTypes.size == y.varTypes.size && (x.varTypes.zip y.varTypes).all (fun (i,j) => i.equal j) &&
    x.varInfos?.map flags == y.varInfos?.map flags && x.checkTypeMask? == y.checkTypeMask? &&
    (x.fnInfos.mapVal flags).toList == (y.fnInfos.mapVal flags).toList

end InitKernelPort
