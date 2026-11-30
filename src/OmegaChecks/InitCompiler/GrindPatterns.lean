module

public import Lean.Meta.Tactic.Grind.Attr
public import OmegaChecks.InitCompiler.Translation

open Lean Meta.Grind

namespace OmegaChecks.InitCompiler.GrindPatterns

/-- Translate the published E-matching pattern. Grind's wildcard is
an internal pattern token and has no corresponding kernel declaration. -/
public def translate (rule : EMatchTheorem) : Except String EMatchTheorem := do
  let .decl decl := rule.origin | throw "expected a global grind declaration"
  unless rule.proof.isConstOf decl do
    throw s!"expected a named grind theorem for {decl}"
  let port := InitKernelPort.portName
  let rename := fun n => if n == Name.mkSimple "[grind_dontcare]" then n else port n
  let constraints ← rule.cnstrs.mapM fun
    | .notDefEq lhs rhs =>
      pure (.notDefEq lhs {rhs with expr := InitKernelPort.translate rename rhs.expr})
    | .guard e => pure (.guard (InitKernelPort.translate rename e))
    | _ => throw s!"unsupported grind constraint in {decl}"
  let symbol ← rule.symbols.mapM fun
    | .const n => pure (HeadIndex.const (port n))
    | .proj n i => pure (.proj (port n) i)
    | _ => throw "expected an indexed constant in the pinned grind pattern"
  return { rule with
    origin := .decl (port decl)
    proof := InitKernelPort.translate port rule.proof
    cnstrs := constraints
    symbols := symbol
    patterns := rule.patterns.map (InitKernelPort.translate rename) }

public def same (a b : EMatchTheorem) : Bool :=
  a.levelParams == b.levelParams && a.proof.equal b.proof && a.numParams == b.numParams &&
    a.patterns.length == b.patterns.length && (a.patterns.zip b.patterns).all (fun (x,y) => x.equal y) &&
    a.symbols == b.symbols && a.origin == b.origin && a.kind == b.kind &&
    a.minIndexable == b.minIndexable && a.cnstrs == b.cnstrs

end OmegaChecks.InitCompiler.GrindPatterns
