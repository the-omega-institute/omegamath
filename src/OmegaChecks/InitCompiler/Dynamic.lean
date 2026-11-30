import Lean
import OmegaChecks.InitCompiler.Proofs
import OmegaChecks.InitPort.TypeName
import OmegaChecks.InitPort.DynamicValue
import OmegaChecks.InitPort.LogicalHandle
import OmegaChecks.InitPort.ReferenceModify
import OmegaChecks.InitPort.RandomState
import OmegaChecks.InitPort.CancelFlag
import OmegaChecks.InitPort.StateRunner
import OmegaChecks.InitPort.EffectRun
import OmegaChecks.InitPort.Persistent
import OmegaChecks.InitPort.IONative
import OmegaChecks.InitPort.PathIO

/-! Construct the abstract handles of Init.Dynamic, Init.System.Promise and Init.System.ST from their checked models. -/

open Lean Parser Elab Command
namespace OmegaChecks.InitCompiler
open OmegaChecks.InitPort

private def modelEnvironment (owner : Name) : IO Environment :=
  importModules #[{module := owner, importAll := true}] {} (level := .private)

/-- Use the same private witness for the abstract carrier and its allocator. -/
private def addHandleDeclaration (api : LogicalHandle.API) (ci : ConstantInfo) : CoreM Unit := do
  let name := InitKernelPort.portName ci.name
  let tr := InitKernelPort.translate InitKernelPort.portName
  let cv := {ci.toConstantVal with name, type := tr ci.type}
  let templates ← LogicalHandle.templates api (← modelEnvironment `OmegaChecks.InitPort.LogicalHandle)
  if ci.name == api.pointed then
    let pkg := templates.package
    withoutExporting do
      Lean.addDecl (.opaqueDecl {pkg with
        name := api.strictToken, type := tr pkg.type, value := tr pkg.value, all := [api.strictToken]})
      modifyEnv (addNoncomputable · api.strictToken)
      Lean.addDecl (.defnDecl {cv with value := tr templates.family, hints := .regular 0, safety := .safe, all := [name]})
      unless isPrivateName ci.name do setReducibilityStatus name .irreducible
  else
    withExporting do Lean.addDecl (.opaqueDecl {cv with value := tr templates.allocation, isUnsafe := false, all := [name]})

@[command_parser, builtin_command_parser] def portHandleModel := leading_parser
  "port_handle_model " >> ident

@[builtin_command_elab portHandleModel] def elabPortHandleModel : CommandElab := fun stx => do
  let owner ← getMainModule
  let (api, symbol) ← if owner == LogicalHandle.promise.privateOwner then
    pure (LogicalHandle.promise, "omega_io_promise_new")
    else if owner == LogicalHandle.referenceCell.privateOwner then
      pure (LogicalHandle.referenceCell, "omega_st_mk_ref")
    else if owner == LogicalHandle.macroMethods.privateOwner then
      pure (LogicalHandle.macroMethods, "omega_word_Lean_Macro_mkMethods")
    else if let some api := LogicalHandle.forDecl? stx[1].getId then
      unless owner == api.privateOwner && owner == LogicalHandle.shareState.privateOwner do
        throwError "expected the shared handle definition module"
      pure (api, if api.allocator == LogicalHandle.shareFactory.allocator then "omega_share_common_factory_mk" else api.nativeAllocator)
    else throwError "expected a pinned handle in its definition module"
  let src ← officialEnvironment api.owner
  let n := if stx[1].getId == privateToUserName api.pointed then api.pointed else stx[1].getId
  unless n == api.pointed || n == api.allocator do throwErrorAt stx[1] "expected handle carrier or allocator"
  let some ci := src.find? n | throwErrorAt stx[1] "unknown upstream declaration"
  liftCoreM do
    addHandleDeclaration api ci
    if n == api.allocator then
      if let some impl := api.implementedBy then
        let some (.defnInfo d) := src.find? impl | throwError "missing allocator implementation"
        LogicalHandle.checkImplementation api src d (mkConst n (d.levelParams.map Level.param))
      else unless getExternNameFor src `c n == some api.nativeAllocator do throwError "unexpected allocator"
      let name := InitKernelPort.portName n
      withExporting do
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := name) e (name, ⟨[.standard `all symbol]⟩)
        withOptions (Elab.async.set · false) do Lean.compileDecls #[name] (logErrors := true)

/-- The official unsafe put operations have total kernel bodies at their original types. -/
@[command_parser, builtin_command_parser] def portReferencePut := leading_parser "port_reference_put " >> ident

@[builtin_command_elab portReferencePut] def elabPortReferencePut : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.System.ST do throwError "expected the reference definition module"
  let src ← officialEnvironment ReferenceModify.owner
  let n := stx[1].getId
  let some ci := src.find? n | throwErrorAt stx[1] "unknown reference operation"
  let target := InitKernelPort.portName n
  let tr := InitKernelPort.translate InitKernelPort.portName
  liftCoreM do
    match ci with
    | .opaqueInfo d =>
      unless n == `ST.Prim.Ref.put && d.isUnsafe && getExternNameFor src `c n == some "lean_st_ref_put" do
        throwError "expected the pinned unsafe put"
      withExporting do
        Lean.addDecl (.opaqueDecl {d with name := target, type := tr d.type, value := tr d.value, all := [target]})
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all "omega_st_ref_put"]⟩)
    | .defnInfo d =>
      unless n == `ST.Ref.put && d.safety == .unsafe do throwError "expected the lifted unsafe put"
      withoutExporting do
        Lean.addDecl (.defnDecl {d with name := target, type := tr d.type, value := tr d.value, all := [target]})
        setReducibilityStatus target .irreducible
    | _ => throwError "expected a reference operation"
    withExporting do
      withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)

/-- Keep the original effect-runner types and use the real-world token from the strict allocator. -/
@[command_parser, builtin_command_parser] def portEffectRunner := leading_parser "port_effect_runner " >> ident

@[builtin_command_elab portEffectRunner] def elabPortEffectRunner : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.System.IO do throwError "expected the IO definition module"
  let src ← officialEnvironment `Init.System.IO
  let n := stx[1].getId
  let some ci@(.defnInfo d) := src.find? n | throwErrorAt stx[1] "expected a pinned IO definition"
  let target := InitKernelPort.portName n
  let tr := InitKernelPort.translate InitKernelPort.portName
  let runner := EffectRun.isOriginal ci false
  let runtime := n.getPrefix == `Runtime && IONative.supported n &&
    (!ci.isUnsafe || Persistent.isOriginal ci false)
  unless src.getModuleIdxFor? n == src.getModuleIdx? `Init.System.IO && (runner || runtime) do
    throwErrorAt stx[1] "unexpected effect runner or runtime operation"
  let visible ← pinnedEnvironment #[{module := `Init.System.IO}] .exported
  liftCoreM do
    let value := tr (if runner then EffectRun.withInitialWorld d.value else d.value)
    if n == `unsafeBaseIO then EffectRun.checkWorld (← withoutExporting getEnv).toKernelEnv
    let decl := {d with name := target, type := tr d.type, value, all := [target]}
    unless !runner || EffectRun.isOriginal (.defnInfo decl) true do throwError "unexpected strict runner"
    let expose := visible.hasExposedBody n
    withExporting (isExporting := expose) do Lean.addDecl (.defnDecl decl) (forceExpose := expose)
    setReducibilityStatus target (if expose then getReducibilityStatusCore src n else .irreducible)
    withExporting do
      if runtime then
        let symbol := n.mangle "omega_word_"
        modifyEnv fun env => externAttr.ext.addEntry (asyncDecl := target) env (target, ⟨[.standard `all symbol]⟩)
      if let some attr := Compiler.getInlineAttribute? src n then
        setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) target attr))
      withOptions (fun opts => (Elab.async.set opts false).setBool `compiler.extract_closed (n != `unsafeBaseIO)) do
        Lean.compileDecls #[target] (logErrors := true)
      if runtime then discard <| IONative.wrapper src (← withoutExporting getEnv) target (n.mangle "omega_word_")

/-- Build the checked optional read and retain the pinned atomic implementation for execution. -/
@[command_parser, builtin_command_parser] def portReferenceModify := leading_parser "port_reference_modify"

@[builtin_command_elab portReferenceModify] def elabPortReferenceModify : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.System.ST do throwError "expected the reference definition module"
  let src ← officialEnvironment ReferenceModify.owner
  let templates ← modelEnvironment `OmegaChecks.InitPort.ReferenceModify
  let some (.defnInfo d) := src.find? ReferenceModify.consumer | throwError "missing reference update"
  let some (.defnInfo imp) := src.find? ReferenceModify.implementation | throwError "missing atomic update"
  let .opaqueInfo support ← ReferenceModify.model src templates | throwError "expected a sealed read"
  let body ← ReferenceModify.body src templates d
  ReferenceModify.checkImplementation src imp (mkConst d.name)
  let tr := InitKernelPort.translate InitKernelPort.portName
  let readName := InitKernelPort.portName support.name
  let update := InitKernelPort.portName d.name
  let atomic := InitKernelPort.portName imp.name
  liftCoreM do
    withoutExporting do
      Lean.addDecl (.opaqueDecl {support with
        name := readName, type := tr support.type, value := tr support.value, all := [readName]})
      Lean.addDecl (.defnDecl {d with name := update, type := tr d.type, value := tr body, all := [update]})
      setReducibilityStatus update .irreducible
      Lean.addDecl (.defnDecl {imp with name := atomic, type := tr imp.type, value := mkConst update, all := [atomic]})
      setReducibilityStatus atomic .irreducible
    withExporting do
      for (name, symbol) in #[(readName, "omega_st_ref_read_for_modify"), (update, "omega_st_ref_modify")] do
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := name) e (name, ⟨[.standard `all symbol]⟩)
      withOptions (Elab.async.set · false) do Lean.compileDecls #[readName, update, atomic] (logErrors := true)

/-- Use the pinned initialized global in compiled clients and the optional reference
read in the typed implementation of the random draw. -/
@[command_parser, builtin_command_parser] def portRandomState := leading_parser "port_random_state"

@[builtin_command_elab portRandomState] def elabPortRandomState : CommandElab := fun _ => do
  unless (← getMainModule) == `OmegaInit.Data.Random do throwError "expected the random generator module"
  let src ← officialEnvironment RandomState.owner
  let templates ← modelEnvironment `OmegaChecks.InitPort.RandomState
  let .opaqueInfo acquire ← RandomState.model src templates | throwError "expected the initialized reference"
  let some (.opaqueInfo ref) := src.find? RandomState.refName | throwError "missing the pinned random reference"
  let some (.defnInfo draw) := src.find? `IO.rand | throwError "missing the pinned random draw"
  let body ← RandomState.drawBody src templates draw
  let tr := InitKernelPort.translate InitKernelPort.portName
  let read := InitKernelPort.portName acquire.name
  let global := InitKernelPort.portName ref.name
  let random := InitKernelPort.portName draw.name
  liftCoreM do
    withoutExporting do
      Lean.addDecl (.opaqueDecl {acquire with name := read, type := tr acquire.type, value := tr acquire.value, all := [read]})
      Lean.addDecl (.opaqueDecl {ref with name := global, type := tr ref.type, value := tr RandomState.refBody, all := [global]})
      Lean.addDecl (.defnDecl {draw with name := random, type := tr draw.type, value := tr body, all := [random]})
      setReducibilityStatus random .irreducible
    withExporting do
      for (n, entry) in [(read, "omega_std_gen_ref"), (random, "omega_io_rand")] do
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := n) e (n, ⟨[.standard `all entry]⟩)
      withOptions (Elab.async.set · false) do Lean.compileDecls #[read, global, random] (logErrors := true)

/-- Restore the pinned opaque body and use its checked BaseIO native calling convention. -/
@[command_parser, builtin_command_parser] def portBaseIOPrimitive := leading_parser "port_base_io_primitive " >> ident

@[builtin_command_elab portBaseIOPrimitive] def elabPortBaseIOPrimitive : CommandElab := fun stx => do
  let owner ← getMainModule
  unless owner == `OmegaInit.System.IO do throwError "expected the IO definition module"
  let source ← officialEnvironment `Init.System.IO
  let n := stx[1].getId
  unless IONative.supported n && source.getModuleIdxFor? n == source.getModuleIdx? `Init.System.IO do
    throwErrorAt stx[1] "expected a pinned BaseIO or profiler primitive"
  let some (.opaqueInfo d) := source.find? n | throwErrorAt stx[1] "expected an opaque primitive"
  let target := InitKernelPort.portName n
  let translate := InitKernelPort.translate InitKernelPort.portName
  let symbol := n.mangle "omega_word_"
  liftCoreM <| withExporting do
    Lean.addDecl (.opaqueDecl {d with name := target, type := translate d.type, value := translate d.value, all := [target]})
    modifyEnv fun env => externAttr.ext.addEntry (asyncDecl := target) env (target, ⟨[.standard `all symbol]⟩)
    withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
    discard <| IONative.wrapper source (← withoutExporting getEnv) target symbol

/-- Restore a native path, stream or process operation at its original declaration site. -/
@[command_parser, builtin_command_parser] def portPathIOPrimitive := leading_parser "port_path_io_primitive " >> ident

@[builtin_command_elab portPathIOPrimitive] def elabPortPathIOPrimitive : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.System.IO do throwError "expected the IO definition module"
  let source ← officialEnvironment `Init.System.IO
  let n := stx[1].getId
  let some (_, upstream, symbol) := PathIO.entries.find? (·.1 == n) | throwErrorAt stx[1] "unknown IO primitive"
  unless source.getModuleIdxFor? n == source.getModuleIdx? `Init.System.IO do throwErrorAt stx[1] "unexpected IO owner"
  let some (.opaqueInfo d) := source.find? n | throwErrorAt stx[1] "expected a pinned opaque primitive"
  let target := InitKernelPort.portName n
  let tr := InitKernelPort.translate InitKernelPort.portName
  liftCoreM <| withExporting do
    Lean.addDecl (.opaqueDecl {d with name := target, type := tr d.type, value := tr d.value, all := [target]})
    modifyEnv fun env => externAttr.ext.addEntry (asyncDecl := target) env (target, ⟨[.standard `all symbol]⟩)
    withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
    PathIO.checkABI source (← withoutExporting getEnv) n upstream symbol

/-- Compile a pinned task primitive against the state-token adapter for its native ABI. -/
@[command_parser, builtin_command_parser] def portTaskPrimitive := leading_parser "port_task_primitive " >> ident

@[builtin_command_elab portTaskPrimitive] def elabPortTaskPrimitive : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.System.IO do throwError "expected the IO definition module"
  let src ← officialEnvironment `Init.System.IO
  let name := stx[1].getId
  let suffix ← match name with
    | `BaseIO.asTask => pure "as_task"
    | `BaseIO.mapTask => pure "map_task"
    | `BaseIO.bindTask => pure "bind_task"
    | `IO.wait => pure "wait"
    | `IO.waitAny => pure "wait_any"
    | `IO.checkCanceled => pure "check_canceled"
    | `IO.cancel => pure "cancel"
    | _ => throwErrorAt stx[1] "expected a supported task primitive"
  let some (.opaqueInfo d) := src.find? name | throwErrorAt stx[1] "missing the pinned primitive"
  let symbol := "lean_io_" ++ suffix
  unless getExternNameFor src `c name == some symbol do throwErrorAt stx[1] "expected {symbol}"
  let target := InitKernelPort.portName name
  let tr := InitKernelPort.translate InitKernelPort.portName
  liftCoreM <| withExporting do
    Lean.addDecl (.opaqueDecl {d with name := target, type := tr d.type, value := tr d.value, all := [target]})
    modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all ("omega_io_" ++ suffix)]⟩)
    withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)

/-- Retain the private fields and use the checked reference read for the mutable flag. -/
@[command_parser, builtin_command_parser] def portCancelMethod := leading_parser "port_cancel_method " >> ident

@[builtin_command_elab portCancelMethod] def elabPortCancelMethod : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.System.CancelToken do throwError "expected the cancellation definition module"
  let src ← officialEnvironment `Init.System.CancelToken
  let n := stx[1].getId
  unless [`IO.CancelToken.new, `IO.CancelToken.set, `IO.CancelToken.onSet, CancelFlag.consumer].contains n do
    throwErrorAt stx[1] "unexpected cancellation operation"
  let some (.defnInfo d) := src.find? n | throwErrorAt stx[1] "missing pinned cancellation operation"
  let target := InitKernelPort.portName n
  let tr := InitKernelPort.translate InitKernelPort.portName
  let value ← if n == CancelFlag.consumer then do
    CancelFlag.body src (← modelEnvironment `OmegaChecks.InitPort.CancelFlag) d
    else pure d.value
  liftCoreM do
    withoutExporting do
      Lean.addDecl (.defnDecl {d with name := target, type := tr d.type, value := tr value, all := [target]})
      setReducibilityStatus target .irreducible
    withExporting do
      withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)

/-- Retain the initial state as a witness for the runner's sealed reference read. -/
@[command_parser, builtin_command_parser] def portStateRunner := leading_parser "port_state_runner " >> ident

@[builtin_command_elab portStateRunner] def elabPortStateRunner : CommandElab := fun stx => do
  unless (← getMainModule) == `OmegaInit.Control.StateRef do throwError "expected the state transformer module"
  let src ← officialEnvironment StateRunner.owner
  let templates ← modelEnvironment `OmegaChecks.InitPort.StateRunner
  let n := stx[1].getId
  unless StateRunner.consumers.contains n do throwErrorAt stx[1] "unexpected state runner"
  let some (.defnInfo d) := src.find? n | throwErrorAt stx[1] "missing state runner"
  let value ← StateRunner.body src templates d
  let tr := InitKernelPort.translate InitKernelPort.portName
  let name := InitKernelPort.portName n
  liftCoreM do
    if n == `StateRefT'.run then
      let .opaqueInfo read ← StateRunner.model src templates | throwError "expected a sealed runner read"
      let target := InitKernelPort.portName read.name
      withoutExporting do
        Lean.addDecl (.opaqueDecl {read with
          name := target, type := tr read.type, value := tr read.value, all := [target]})
      withExporting do
        modifyEnv fun e => externAttr.ext.addEntry (asyncDecl := target) e (target, ⟨[.standard `all "omega_state_ref_read_with_initial"]⟩)
        withOptions (Elab.async.set · false) do Lean.compileDecls #[target] (logErrors := true)
    withoutExporting do
      Lean.addDecl (.defnDecl {d with name, type := tr d.type, value := tr value, all := [name]})
      setReducibilityStatus name .irreducible
    withExporting do
      withOptions (Elab.async.set · false) do Lean.compileDecls #[name] (logErrors := true)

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
      addHandleDeclaration api ci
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
