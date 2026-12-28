module

public import Lean
import OmegaChecks.InitPort.Translation

/-! Check a recursive equation at every constructor of a structural argument. -/

open Lean
namespace OmegaChecks.InitCompiler

/-- A pinned partial definition has a safe opaque face and a separate compiler-only recursion.
Keep its original fallback in the kernel and translate the executable code on the strict types. -/
public def pinnedPartialCode? (source : Environment) (ci : ConstantInfo) : Option DefinitionVal := do
  let .opaqueInfo dst := ci | none
  let sourceName := InitKernelPort.originalName dst.name
  guard (sourceName.getRoot != `Omega && InitKernelPort.portName sourceName == dst.name &&
    !isExtern source sourceName && (Compiler.getImplementedBy? source sourceName).isNone)
  let some (.opaqueInfo src) := source.find? sourceName | none
  let recName := Compiler.mkUnsafeRecName src.name
  let some (.defnInfo d) := source.find? recName | none
  let translate := InitKernelPort.translate InitKernelPort.portName
  guard (source.getModuleIdxFor? recName == source.getModuleIdxFor? sourceName &&
    !src.isUnsafe && !dst.isUnsafe && d.safety == DefinitionSafety.partial && d.all == [recName] &&
    src.levelParams == dst.levelParams && d.levelParams == dst.levelParams &&
    translate src.type == dst.type && translate d.type == dst.type && translate src.value == dst.value)
  let name := Compiler.mkUnsafeRecName dst.name
  -- The bound used to update the last syntax child has a direct proof at the same type.
  let body := d.value.replace fun e => do
    guard (e.isAppOfArity `of_eq_true 2)
    let proof := e.appArg!
    guard (proof.isAppOfArity `Nat.lt_add_one._simp_1 1)
    return mkApp (mkConst `Nat.lt_add_one) proof.appArg!
  let value := (translate body).replace fun e => if e.isConstOf name then some (.const dst.name e.constLevels!) else none
  return {d with name, all := [name], type := dst.type, value, safety := .safe}

private def forallConstructors (type : Expr) (check : Expr → MetaM Bool) : MetaM Bool := do
  let type ← Meta.whnf type
  let .const family us := type.getAppFn | return false
  let .inductInfo ind ← getConstInfo family | return false
  unless ind.numIndices == 0 && ind.numParams == type.getAppNumArgs do return false
  for tag in ind.ctors do
    let ctor := mkAppN (mkConst tag us) type.getAppArgs
    unless ← Meta.forallTelescope (← Meta.inferType ctor) (fun fields _ => check (mkAppN ctor fields)) do
      return false
  return true

/-- Check the equation in a branch whose input would be strictly below zero. -/
private def equalBelowZero (actual expected index bound : Expr) : MetaM Bool := do
  let type ← Meta.inferType actual
  let level ← Meta.getLevel type
  let goal := mkApp3 (mkConst `Eq [level]) type actual expected
  let impossible := mkApp2 (mkConst `Omega.Nat.not_succ_le_zero) index bound
  let proof := mkApp2 (mkConst `Omega.False.elim [.zero]) goal impossible
  let env ← getEnv
  let ctx ← getLCtx
  return (Kernel.check env ctx proof).toOption.any (Kernel.isDefEqGuarded env ctx goal)

/-- A bounded index has one constructor. Its natural field is either zero or a successor.
For an empty bound, the proof field itself supplies a kernel-checked contradiction. -/
private def checkFinEquations (fn body : Expr) (args : Array Expr) (index : Expr) : MetaM Bool := do
  let ty ← Meta.whnf (← Meta.inferType index)
  unless ty.isAppOfArity `Omega.Fin 1 do return false
  let env ← getEnv
  let some (.inductInfo fin) := env.find? `Omega.Fin | return false
  unless fin.ctors == [`Omega.Fin.mk] do return false
  let ctor := mkApp (mkConst `Omega.Fin.mk) ty.getAppArgs[0]!
  forallConstructors (mkConst `Nat) fun val => do
    let partialCtor := mkApp ctor val
    Meta.forallTelescope (← Meta.inferType partialCtor) fun proofs _ => do
      let #[h] := proofs | return false
      let full := args.push (mkApp partialCtor h)
      let actual := mkAppN fn full
      let expected := mkAppN body full
      let ctx ← getLCtx
      if Kernel.isDefEqGuarded env ctx actual expected then return true
      equalBelowZero actual expected val h


/-- Compare the official one-step equation with the strict function at each constructor.
Specializing the structural argument before the remaining binders preserves dependent indices. -/
public def checkConstructorEquations (name : Name) (levelParams : List Name) (type body : Expr)
    (structural : Nat) : MetaM Unit := do
  let levels := levelParams.map Level.param
  Meta.forallBoundedTelescope type (some structural) fun before rest => do
    unless before.size == structural && rest.isForall do throwError "missing structural argument"
    let family ← Meta.whnf rest.bindingDomain!
    let .const indName us := family.getAppFn | throwError "expected an inductive parameter"
    let .inductInfo ind ← getConstInfo indName | throwError "expected an inductive parameter"
    unless ind.numIndices == 0 && family.getAppNumArgs == ind.numParams && !ind.ctors.isEmpty do
      throwError "expected a nonempty unindexed inductive family"
    for ctorName in ind.ctors do
      let ctor := mkAppN (mkConst ctorName us) family.getAppArgs
      let ctorType ← Meta.inferType ctor
      let checkArg := fun (arg : Expr) => do
        let fn := mkConst name levels
        let args := before.push arg
        let remaining := rest.bindingBody!.instantiate1 arg
        let compare := fun (xs : Array Expr) => do
          return Kernel.isDefEqGuarded (← getEnv) (← getLCtx) (mkAppN fn xs) (mkAppN body xs)
        Meta.forallTelescope remaining fun suffix _ => do
          let full := args ++ suffix
          if ← compare full then return true
          if let #[index, bound] := suffix then
            if ← equalBelowZero (mkAppN fn full) (mkAppN body full) index bound then return true
          if let #[index] := suffix then
            if ← checkFinEquations fn body args index then return true
          if remaining.isForall then
            return ← forallConstructors remaining.bindingDomain! fun val =>
              Meta.forallTelescope (remaining.bindingBody!.instantiate1 val) fun tail _ =>
                compare ((args.push val) ++ tail)
          return false
      if ← Meta.forallTelescope ctorType fun fields _ => checkArg (mkAppN ctor fields) then continue
      -- A nested pattern can inspect a constructor field, such as the name at the head of a list.
      -- Rebuild the dependent suffix for each constructor of that field before comparing the results.
      let mut matchesField := false
      for i in [:ctorType.getForallArity] do
        if ← Meta.forallBoundedTelescope ctorType (some i) fun priorFields next => do
          unless next.isForall do return false
          return ← forallConstructors next.bindingDomain! fun value =>
            Meta.forallTelescope (next.bindingBody!.instantiate1 value) fun suffix _ =>
              checkArg (mkAppN ctor (priorFields.push value ++ suffix)) then
          matchesField := true
          break
      unless matchesField do throwError "recursive equation does not match {name} at {ctorName}"

/-- Specialize each kernel recursor rule to the actual branches before compiling.
The recursive call then stays inside its original continuation for short-circuiting folds. -/
public def directRecursorEquation (d : DefinitionVal) : MetaM Expr :=
  Meta.forallTelescope d.type fun params _ => do
    let rhs := d.value.beta params
    let .const recName levels := rhs.getAppFn | throwError "expected a recursor application"
    let .recInfo r ← getConstInfo recName | throwError "expected a recursor"
    let indName := r.getMajorInduct
    let .inductInfo ind ← getConstInfo indName | throwError "expected an inductive"
    let args := rhs.getAppArgs
    unless r.numIndices == 0 && r.numMotives == 1 && !ind.isNested && ind.all == [indName] &&
        recName == indName ++ `rec && r.rules.map (·.ctor) == ind.ctors &&
        args.size == r.getMajorIdx + 1 && !params.isEmpty && params.back! == args.back! do
      throwError "expected a single unindexed family on the final argument"
    let original := rhs.appFn!
    let self := mkAppN (mkConst d.name (d.levelParams.map Level.param)) params.pop
    let mut cases := mkAppN (mkConst (indName ++ `casesOn) levels)
      (args[:r.getFirstMinorIdx].toArray.push args.back!)
    for rule in r.rules do
      let equation := (rule.rhs.instantiateLevelParams r.levelParams levels).beta args.pop
      let branch := equation.replace fun e => if e == original then some self else none
      cases := mkApp cases (← Core.betaReduce branch)
    let body ← Meta.mkLambdaFVars params cases
    OmegaChecks.InitCompiler.checkConstructorEquations d.name d.levelParams d.type body (params.size - 1)
    return body

/-- Use the strict unfolding theorem to recover the executable right-hand side of a fixpoint. -/
public def fixpointBody (strict : Environment) (d : DefinitionVal) (equation : Name) : MetaM Expr :=
  Meta.forallTelescope d.type fun args _ => do
    let levels := d.levelParams.map Level.param
    let proof := mkAppN (mkConst equation levels) args
    let .ok eq := Kernel.check strict (← getLCtx) proof | throwError "invalid fixpoint equation"
    let some (_, lhs, rhs) := eq.eq? | throwError "expected a fixpoint equation"
    unless Kernel.isDefEqGuarded strict (← getLCtx) lhs (mkAppN (mkConst d.name levels) args) do
      throwError "unexpected left-hand side of {equation}"
    Meta.mkLambdaFVars args rhs

end OmegaChecks.InitCompiler
