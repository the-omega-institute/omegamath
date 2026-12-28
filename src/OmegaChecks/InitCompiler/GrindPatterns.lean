module

public import Lean.Meta.Tactic.Grind.Attr
import all Lean.Meta.Tactic.Grind.EMatchTheorem
public import OmegaChecks.InitCompiler.Translation

open Lean Meta.Grind

namespace OmegaChecks.InitCompiler.GrindPatterns

/-- E-matching interprets wildcard and arithmetic offset markers by their literal names. -/
public def isPatternMarker (name : Name) : Bool :=
  name == Name.mkSimple "[grind_dontcare]" || name == `Lean.Grind.offset

/-- Translate a published E-matching rule and preserve its interpreted pattern markers. -/
public def translate (rule : EMatchTheorem) : Except String EMatchTheorem := do
  let .decl decl := rule.origin | throw "expected a global grind declaration"
  unless rule.proof.isConstOf decl do
    throw s!"expected a named grind theorem for {decl}"
  let port := InitKernelPort.portName
  let rename := fun n => if isPatternMarker n then n else port n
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

/-- Preserve the pinned priorities used for E-matching pattern inference. -/
public def installSymbolPriorities (source : Environment) (idx : ModuleIdx) : CoreM Unit := do
  for entry in symbolPrioExt.ext.getModuleEntries source idx do
    let .global prio := entry | throwError "expected a global grind symbol"
    let name := InitKernelPort.portName prio.declName
    unless (← getEnv).contains name do throwError "missing grind symbol {name}"
    symbolPrioExt.add {prio with declName := name} .global

end OmegaChecks.InitCompiler.GrindPatterns
