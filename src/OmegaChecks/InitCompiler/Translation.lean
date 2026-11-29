module
public import Lean
public import OmegaChecks.InitCompiler.RootNames

open Lean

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

/-- Preserve the pinned simp discrimination keys, orientation and proof. -/
public def translateSimpRule (rule : Meta.SimpTheorem) (name : Name) (post inv : Bool) : Meta.SimpTheorem :=
  let keys := rule.keys.flatMap fun
    | .const n arity => #[.const (portName n) arity]
    | .proj n field arity => #[.proj (portName n) field arity]
    | .lit (.strVal "") => #[.const `Omega.String.ofList 1, .const `Omega.List.nil 1, .const `Omega.Char 0]
    | key => #[key]
  {rule with keys, origin := .decl name post inv, proof := translate portName rule.proof}

end InitKernelPort
