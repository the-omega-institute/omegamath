module
public import Lean
public import Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Data.Iterators.Consumers.Monadic.Loop

open Lean Std Std.Iterators

namespace OmegaChecks.InitPort.LawfulLoop

public def owner := `Init.Data.Iterators.Consumers.Monadic.Loop
public def helper := mkPrivateNameCore owner `Std.IterM.DefaultConsumers.forInWithWF

/-- The public computational counterpart for calls with a termination witness. -/
public def publicForIn := `Std.IterM.DefaultConsumers._forInWithWF

/-- Check a transparent reference to the pinned call with the local termination witness erased. -/
public def withReference (src : Environment) (alias : Name) : IO Environment := do
  let source := `Std.IterM.DefaultConsumers.forIn'
  let some (.defnInfo wf) := src.find? (source ++ `wf) | throw <| IO.userError "missing the well-founded loop"
  let body := Meta.forallTelescope wf.type fun xs _ => do
    unless xs.size == 15 && (← Meta.inferType xs[9]!).getAppFn.isConstOf `Std.IteratorLoop.WellFounded do
      throwError "unexpected well-founded loop signature"
    let run := mkConst source (wf.levelParams.map Level.param)
    Meta.mkLambdaFVars xs (mkAppN run (xs.eraseIdx! 9))
  let reference ← body.run' |>.toIO' {fileName := "<pinned iterator loop>", fileMap := default} {env := src}
  match src.addDeclCore 0 1000 (.defnDecl {wf with name := alias, value := reference, all := [alias]}) none with
  | .ok env => return env
  | .error e => throw <| IO.userError (← e.toMessageData {} |>.toString)

private def project (α m β iter n monad lift γ pl wf it init f : Expr)
    (callee := helper) : MetaM Expr := do
  let predicate ← Meta.mkAppOptM ``IterM.IsPlausibleIndirectOutput #[α, β, m, iter, it]
  let witness ← Meta.mkAppOptM ``IteratorLoop.defaultImplementation._proof_1 #[β, α, m, iter, it]
  Meta.mkAppOptM callee #[m, α, β, iter, n, monad, lift, γ, pl, wf, it, init, predicate, witness, f]

private def termination? (α m β iter γ pl : Expr) : MetaM (Option Expr) := do
  let expected ← Meta.mkAppOptM ``IteratorLoop.WellFounded #[α, m, β, iter, γ, pl]
  if let some wf ← (← getLCtx).getFVars.findSomeM? (fun var => do
    let t ← Meta.inferType var
    return if t.getAppFn.isConstOf ``IteratorLoop.WellFounded && (← Meta.isDefEq t expected) then some var else none) then
    return some wf
  let constraint ← Meta.mkAppOptM ``Finite #[α, m, β, iter]
  let some fin ← Meta.synthInstance? constraint | return none
  return some (← Meta.mkAppOptM ``IteratorLoop.wellFounded_of_finite #[m, α, β, γ, iter, fin, pl])

/-- A finite iterator supplies termination for every callback, so the entire default
instance is represented by its checked well-founded projection. -/
public def specializeFiniteDefault? (sub : Expr) : MetaM (Option Expr) := do
  unless sub.getAppFn.isConstOf ``IteratorLoop.defaultImplementation do return none
  let #[β, α, m, n, monad, iter] := sub.getAppArgs | return none
  let constraint ← Meta.mkAppOptM ``Finite #[α, m, β, iter]
  let some fin ← Meta.synthInstance? constraint | return none
  let constructor := mkAppN (mkConst ``IteratorLoop.mk sub.getAppFn.constLevels!) #[α, m, β, iter, n]
  let .forallE _ field _ _ ← Meta.whnf (← Meta.inferType constructor) | return none
  Meta.forallBoundedTelescope field (some 6) fun xs _ => do
    let #[lift, γ, pl, it, init, f] := xs | return none
    let wf ← Meta.mkAppOptM ``IteratorLoop.wellFounded_of_finite #[m, α, β, γ, iter, fin, pl]
    let call ← project α m β iter n monad lift γ pl wf it init f
    return some (mkApp constructor (← Meta.mkLambdaFVars xs call))

/-- Insert the witness after the original callback relation, retaining every original operand. -/
public def forInWithWitness? (sub : Expr) (callee : Name) : MetaM (Option Expr) := do
  unless sub.getAppFn.isConstOf ``IterM.DefaultConsumers.forIn' do return none
  let #[m, α, β, iter, _, _, _, γ, pl, _, _, _, _, _] := sub.getAppArgs | return none
  let some wf ← termination? α m β iter γ pl | return none
  let args := sub.getAppArgs
  return some (mkAppN (mkConst callee sub.getAppFn.constLevels!)
    (args.extract 0 9 ++ #[wf] ++ args.extract 9 args.size))

/-- Replace the default projection only under a witness for its actual callback. -/
public def projectDefault? (sub : Expr) (callee := helper) : MetaM (Option Expr) := do
  unless sub.getAppFn.isConstOf ``IteratorLoop.forIn do return none
  let #[α, m, β, iter, n, loop, lift, γ, pl, it, init, f] := sub.getAppArgs | return none
  unless loop.getAppFn.isConstOf ``IteratorLoop.defaultImplementation do return none
  let #[_, _, _, _, monad, _] := loop.getAppArgs | return none
  let some wf ← termination? α m β iter γ pl | return none
  return some (← project α m β iter n monad lift γ pl wf it init f callee)

/-- Public loop laws can use the default operation itself or select it through the loop field. -/
public def publicCall? (sub : Expr) : MetaM (Option Expr) := do
  if sub.getAppFn.isConstOf ``IterM.DefaultConsumers.forIn' then return ← forInWithWitness? sub publicForIn
  projectDefault? sub publicForIn

/-- The source alias unfolds to the original projection. Only calls carrying the exact local
termination witness can be expressed through it. -/
public def specialize? (sub : Expr) : MetaM (Option Expr) := do
  if sub.getAppFn.isConstOf ``IteratorLoop.defaultImplementation then return ← specializeFiniteDefault? sub
  if sub.getAppFn.isConstOf ``IterM.DefaultConsumers.forIn' then
    return ← forInWithWitness? sub helper
  projectDefault? sub

end OmegaChecks.InitPort.LawfulLoop
