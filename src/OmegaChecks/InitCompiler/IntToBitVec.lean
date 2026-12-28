module
public import Lean.Meta.Tactic.BVDecide.Attr
public import OmegaChecks.InitCompiler.Translation

open Lean Meta Tactic.BVDecide InitKernelPort

namespace OmegaChecks.InitCompiler.IntToBitVec

public def isModule (owner : Name) : Bool :=
  owner == `OmegaInit.Data.UInt.IntToBitVec || owner == `OmegaInit.Data.SInt.IntToBitVec

public def extension (name : Name) : Bool :=
  name == metaIntToBitVecExt.ext.name || name == symIntToBitVecExt.ext.name

private def openRule (n : Name) : Bool :=
  [`eq_iff_toBitVec32_eq, `ne_iff_toBitVec32_ne, `eq_iff_toBitVec64_eq, `ne_iff_toBitVec64_ne].any
    fun name => n == `USize ++ name || n == `ISize ++ name

private def rules (strict pinned : Environment) (owner : Name) (level : OLeanLevel) :
    Except String (Array (SimpTheorem × Sym.Simp.Theorem)) := do
  unless isModule owner do throw s!"unexpected int_toBitVec module {owner}"
  let source := owner.replacePrefix `OmegaInit `Init
  let some idx := pinned.getModuleIdx? source | throw s!"missing {source}"
  let metaRules := metaIntToBitVecExt.ext.getModuleEntries pinned idx (level := level)
  let symRules := symIntToBitVecExt.ext.getModuleEntries pinned idx (level := level)
  unless metaRules.size == symRules.size do throw s!"int_toBitVec sets differ in {source}"
  let mut out := #[]
  for (me, se) in metaRules.zip symRules do
    let .global (.thm m) := me | throw "expected a global meta rewrite"
    let .global s := se | throw "expected a global symbolic rewrite"
    let .decl n post inv := m.origin | throw "expected a declaration rewrite"
    unless s.expr.getUsedConstants.contains n do throw s!"inconsistent int_toBitVec rule {n}"
    if openRule n then continue
    let some proof := m.proof.constName? | throw s!"unexpected rewrite certificate for {n}"
    let cert := portName proof
    let some a := strict.find? cert | throw s!"missing certificate {cert}"
    let some b := pinned.find? proof | throw s!"missing certificate {proof}"
    unless a.isTheorem && Kernel.isDefEqGuarded strict {} a.type (translate portName b.type) do
      throw s!"wrong certificate type for {n}"
    let metaRule := translateSimpRule m (portName n) post inv
    let symRule := translateSymSimpRule s
    -- The symbolic simp set converts iff to equality with an inline proof. Use the
    -- checked port of the corresponding meta certificate for exactly that proposition.
    let symbolic := if s.expr.isConstOf n then symRule else {symRule with expr := metaRule.proof}
    out := out.push (metaRule, symbolic)
  return out

public def install (strict pinned : Environment) (owner : Name) : CoreM Unit := do
  for (m, s) in ← ofExcept (rules strict pinned owner .exported) do
    modifyEnv fun e => metaIntToBitVecExt.addEntry e (.thm m)
    symIntToBitVecExt.add s .global

public def check (strict full pinned : Environment) (owner : Name) : IO Unit := do
  let some idx := strict.getModuleIdx? owner | throw <| IO.userError s!"missing {owner}"
  for level in [OLeanLevel.exported, .server, .private] do
    let expected ← IO.ofExcept (rules full pinned owner level)
    let ms := metaIntToBitVecExt.ext.getModuleEntries strict idx (level := level)
    let ss := symIntToBitVecExt.ext.getModuleEntries strict idx (level := level)
    unless ms.size == expected.size && ss.size == expected.size do
      throw <| IO.userError s!"int_toBitVec entry count differs in {owner}"
    for ((me, se), (m, s)) in (ms.zip ss).zip expected do
      let .global (.thm a) := me | throw <| IO.userError "unexpected meta rewrite"
      let .global b := se | throw <| IO.userError "unexpected symbolic rewrite"
      unless a.origin == m.origin && a.proof.equal m.proof && a.keys == m.keys &&
          a.levelParams == m.levelParams && a.priority == m.priority && a.post == m.post &&
          a.perm == m.perm && a.rfl == m.rfl && a.backwardRfl == m.backwardRfl &&
          sameSymSimpRule b s do throw <| IO.userError s!"int_toBitVec data differs for {m.origin.key}"

end OmegaChecks.InitCompiler.IntToBitVec
