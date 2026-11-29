import Lean
import OmegaChecks.InitCompiler.Proofs
import OmegaChecks.InitPort.TypeName
import OmegaChecks.InitPort.DynamicValue
import OmegaChecks.InitPort.LogicalHandle

/-! Rebuild the opaque and unsafe parts of Init.Dynamic with the checked logical models. -/

open Lean Parser Elab Command
namespace OmegaChecks.InitCompiler
open OmegaChecks.InitPort

private def modelEnvironment (owner : Name) : IO Environment :=
  importModules #[{module := owner, importAll := true}] {} (level := .private)

@[command_parser, builtin_command_parser] def portDynamicModel := leading_parser
  "port_dynamic_model " >> ident

@[builtin_command_elab portDynamicModel] def elabPortDynamicModel : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.Dynamic do throwError "expected the Dynamic definition module"
  let src ← officialEnvironment `Init.Dynamic
  let api := LogicalHandle.dynamicValue
  let input := stx[1].getId
  let n := if src.contains input then input else mkPrivateNameCore `Init.Dynamic input
  let tr := InitKernelPort.translate InitKernelPort.portName
  let rename := InitKernelPort.portName
  let some ci := src.find? n | throwErrorAt stx[1] "unknown pinned Dynamic declaration"
  let name := rename n
  let cv := {ci.toConstantVal with name, type := tr ci.type}
  liftCoreM do
    if n == `TypeNameData || TypeName.unsafeConversion n then
      let templates ← TypeName.templates (← modelEnvironment `OmegaChecks.InitPort.TypeName)
      let body := if n == `TypeNameData then templates.family
        else if n == `TypeName.mk then templates.make
        else templates.decode
      let body := tr (body.instantiateLevelParams [`u] (ci.levelParams.map Level.param))
      let safety := if TypeName.unsafeConversion n then DefinitionSafety.unsafe else .safe
      withExporting (isExporting := n != `TypeNameData) do
        Lean.addDecl (.defnDecl {cv with hints := .regular 0, safety, value := body, all := [name]})
      if n == `TypeNameData then setReducibilityStatus name .irreducible
      else withOptions (Elab.async.set · false) do Lean.compileDecls #[name] (logErrors := true)
    else if n == api.pointed || n == api.allocator then
      let templates ← LogicalHandle.templates api (← modelEnvironment `OmegaChecks.InitPort.LogicalHandle)
      if n == api.pointed then
        let pkg := templates.package
        withoutExporting do
          Lean.addDecl (.opaqueDecl {pkg with
            name := api.strictToken, type := tr pkg.type, value := tr pkg.value, all := [api.strictToken]})
          modifyEnv (addNoncomputable · api.strictToken)
          Lean.addDecl (.defnDecl {cv with value := tr templates.family, hints := .regular 0, safety := .safe, all := [name]})
      else
        withExporting do Lean.addDecl (.opaqueDecl {cv with value := tr templates.allocation, isUnsafe := false, all := [name]})
    else if n == `Dynamic then
      let .defnInfo d := ci | throwError "expected Dynamic"
      withExporting (isExporting := false) do
        Lean.addDecl (.defnDecl {d with name, type := cv.type, value := tr d.value, all := [name]})
      setReducibilityStatus name .irreducible
    else if let .thmInfo th := ci then
      unless [`instNonemptyTypeName, `instNonemptyDynamic].contains n do throwError "expected a nonempty instance"
      withExporting do Lean.addDecl (.thmDecl {th with name, type := cv.type, value := tr th.value, all := [name]})
    else if let some op := DynamicValue.operation? n |>.filter (· != n) then
      let .defnInfo impl := ci | throwError "expected the pinned runtime implementation"
      let body := mkConst op (ci.levelParams.map Level.param)
      LogicalHandle.checkOpaqueImplementation `Init.Dynamic op src impl body
      let call := rename op
      let sym := name.mangle "omega_word_"
      withoutExporting do
        Lean.addDecl (.defnDecl {impl with name, type := cv.type, value := tr body, all := [name]})
      withExporting do
        modifyEnv fun env => externAttr.ext.addEntry (asyncDecl := name) env (name, ⟨[.standard `all sym]⟩)
        withOptions (Elab.async.set · false) do Lean.compileDecls #[name] (logErrors := true)
        setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) call name))
        withOptions (Elab.async.set · false) do Lean.compileDecls #[call] (logErrors := true)
    else if let .opaqueInfo o := ci then
      unless [`TypeName.typeName, `Dynamic.typeName, `Dynamic.get?].contains n do throwError "unknown Dynamic operation"
      withExporting do
        Lean.addDecl (.opaqueDecl {o with name, type := cv.type, value := tr o.value, all := [name]})
        if n == `TypeName.typeName then
          setEnv (← ofExcept (Compiler.setImplementedBy (← getEnv) name (rename TypeName.reader)))
          withOptions (Elab.async.set · false) do Lean.compileDecls #[name] (logErrors := true)
    else throwError "unexpected Dynamic model"
end OmegaChecks.InitCompiler
