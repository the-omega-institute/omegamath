module
public import Lean.Meta.Tactic.Grind.Homo
public import OmegaChecks.InitCompiler.Translation

open Lean Meta

namespace OmegaChecks.InitCompiler.GrindHom

public def isModule (owner : Name) : Bool := owner.getPrefix == `OmegaInit.Grind.Homo

/-- All pinned global entries whose named declarations are provided in this strict import closure. -/
private def rules (strict reference : Environment) (idx : ModuleIdx) (level : OLeanLevel) : Array Sym.Simp.Theorem :=
  (Grind.homoExt.ext.getModuleEntries reference idx (level := level)).filterMap fun
    | .global rule => do
      let .const name _ := rule.expr | none
      guard (strict.contains (InitKernelPort.portName name))
      return InitKernelPort.translateSymSimpRule rule
    | _ => none

private def predicates (strict reference : Environment) (idx : ModuleIdx) (level : OLeanLevel) :=
  (Grind.homoPredExt.ext.getModuleEntries reference idx (level := level)).filterMap fun
    | .global (trigger, predicate) => do
      let name := InitKernelPort.portName predicate.declName
      guard (strict.contains name)
      return (InitKernelPort.portName trigger, { predicate with declName := name })
    | _ => none

/-- Restore the source-type marker only when its equality injection rule is present. -/
private def sourceTypes (reference : Environment) (idx : ModuleIdx) (ported : Array Sym.Simp.Theorem) (level : OLeanLevel) :=
  (Grind.homoSourceTypesExt.ext.getModuleEntries reference idx (level := level)).filterMap fun
    | .global type => do
      let target := InitKernelPort.portName type
      guard <| ported.any fun rule =>
        let args := rule.pattern.pattern.getAppArgs
        rule.pattern.pattern.getAppFn.isConstOf (InitKernelPort.portName ``Eq) &&
          args.size == 3 && args[0]!.getAppFn.isConstOf target
      return target
    | _ => none

public def install (strict reference : Environment) (idx : ModuleIdx) (level := OLeanLevel.exported) : CoreM Unit := do
  let expected := rules strict reference idx level
  for rule in expected do Grind.homoExt.add rule .global
  for predicate in predicates strict reference idx level do Grind.homoPredExt.add predicate .global
  for type in sourceTypes reference idx expected level do Grind.homoSourceTypesExt.add type .global

public def extension (name : Name) : Bool :=
  #[Grind.homoExt.ext.name, Grind.homoPredExt.ext.name, Grind.homoSourceTypesExt.ext.name].contains name

public def check (strict reference : Environment) (idx upstream : ModuleIdx) : IO Unit := do
  let expected := rules strict reference upstream .exported
  let actual := Grind.homoExt.ext.getModuleEntries strict idx
  unless actual.size == expected.size do throw <| IO.userError "homomorphism rule count differs"
  for (item, rule) in actual.zip expected do
    unless (match item with | .global r => InitKernelPort.sameSymSimpRule r rule | _ => false) do
      throw <| IO.userError s!"grind homomorphism rule differs for {rule.expr}"
  let mappedPredicates := predicates strict reference upstream .exported
  let actualPredicates := Grind.homoPredExt.ext.getModuleEntries strict idx
  unless actualPredicates.size == mappedPredicates.size &&
      (actualPredicates.zip mappedPredicates).all (fun (a, b) => match a with | .global p => p == b | _ => false) do
    throw <| IO.userError "grind homomorphism predicates differ"
  let mappedTypes := sourceTypes reference upstream expected .exported
  let actualTypes := Grind.homoSourceTypesExt.ext.getModuleEntries strict idx
  unless actualTypes.size == mappedTypes.size &&
      (actualTypes.zip mappedTypes).all (fun (a, b) => match a with | .global t => t == b | _ => false) do
    throw <| IO.userError "grind homomorphism source types differ"

end OmegaChecks.InitCompiler.GrindHom
