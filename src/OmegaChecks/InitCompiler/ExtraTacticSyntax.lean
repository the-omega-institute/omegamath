module
prelude
public meta import Init.TacticsExtra
public meta import Lean.Syntax
public meta import OmegaChecks.InitCompiler.ListLiteralSyntax
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean Parser.Tactic

namespace OmegaChecks.InitCompiler.ExtraTacticSyntax
open StrictRule (strictly)

/-- The parser has already classified the token as a numeral. Decode its spelling using
the same decimal, binary, octal and hexadecimal machinery as the pinned syntax reader. -/
private meta def number (input : Syntax) : Nat :=
  match input[0] with
  | .atom _ spelling => (Syntax.decodeNatLitVal? spelling).getD 0
  | .ident .. => 0
  | .node .. => 0
  | .missing => 0

public meta def iterate : Macro := strictly fun stx => do
  let seq : TSyntax `Lean.Parser.Tactic.tacticSeq := ⟨stx[2]⟩
  match stx[1].getArgs.toList with
  | [] => `(tactic| try ($seq:tacticSeq); iterate $seq:tacticSeq)
  | n :: _ =>
    match number n with
    | 0 => `(tactic| skip)
    | count + 1 =>
      let next := Syntax.mkNumLit (Nat.repr count)
      `(tactic| ($seq:tacticSeq); iterate $next:num $seq:tacticSeq)

private meta def rewriteRules (cfg : TSyntax ``optConfig) (loc : Option (TSyntax ``location)) :
    List Syntax → MacroM (List (TSyntax `tactic))
  | [] => pure []
  | rule :: rest => do
    let rule : TSyntax ``rwRule := ⟨rule⟩
    let action ← match loc with
      | none => `(tactic| (norm_cast at *; rw $cfg:optConfig [$rule:rwRule]))
      | some atLoc => `(tactic| (norm_cast at *; rw $cfg:optConfig [$rule:rwRule] $atLoc:location))
    match rest with
    | [] => pure [action]
    | _ :: more => return action :: (← rewriteRules cfg loc more)

private meta def separated : List (TSyntax `tactic) → List Syntax
  | [] => []
  | [x] => [x.raw]
  | x :: y :: rest => x.raw :: mkNullNode #[] :: separated (y :: rest)

private meta def sequence (tacs : List (TSyntax `tactic)) : MacroM Syntax := do
  let paren ← `(tactic| (skip))
  let seq := paren.raw[1]
  let indent := seq[0].setArg 0 (mkNullNode (separated tacs).toArray)
  return paren.raw.setArg 1 (seq.setArg 0 indent)

public meta def rewriteCasts : Macro := strictly fun stx => do
  let cfg ← stx[1].rewriteBottomUpM (m := MacroM) fun node => do
    if node.isOfKind `«term[_]» then
      return (← ListLiteralSyntax.configurationList node).raw
    return node
  let cfg : TSyntax ``optConfig := ⟨cfg⟩
  let loc := match stx[3].getArgs.toList with
    | [] => none
    | atLoc :: _ => some (⟨atLoc⟩ : TSyntax ``location)
  let tacs ← rewriteRules cfg loc stx[2][1].getArgs.toList
  sequence tacs

private meta def branch (tk stx : Syntax) (fresh : MacroM Term) :
    MacroM (Term × List (TSyntax `tactic)) := do
  if stx.isOfKind `Lean.Parser.Term.syntheticHole then
    return (⟨stx⟩, [])
  if stx.isOfKind `Lean.Parser.Term.hole then
    return (← fresh, [])
  if tk.isMissing then Macro.throwUnsupported
  let hole ← withFreshMacroScope fresh
  let id : Ident := ⟨hole.raw[1]⟩
  let body : TSyntax `Lean.Parser.Tactic.tacticSeq := ⟨stx⟩
  let body : TSyntax `Lean.Parser.Tactic.tacticSeq ←
    MonadRef.withRef .missing `(tacticSeq| with_annotate_state $tk skip; ($body:tacticSeq))
  let focus ← withRef tk <| `(tactic| case $id:ident =>%$tk $body:tacticSeq)
  return (hole, [focus])

private meta def conditional (dependent : Bool) : Macro := strictly fun stx => withRef stx[0] do
  let (cond, yesTk, yesStx, noTk, noStx) := if dependent then
    (stx[3], stx[4], stx[5], stx[6], stx[7]) else (stx[1], stx[2], stx[3], stx[4], stx[5])
  let (pos, posCases) ← branch yesTk yesStx `(?pos)
  let (neg, negCases) ← branch noTk noStx `(?neg)
  let cond : Term := ⟨cond⟩
  let bind : TSyntax `Lean.binderIdent ← if dependent then pure ⟨stx[1]⟩ else `(binderIdent| h)
  let op : Ident := ⟨.ident stx[0].getHeadInfo "dite".toRawSubstring `dite [.decl `dite []]⟩
  let value ← if bind.raw[0].isIdent then do
    let id : Ident := ⟨bind.raw[0]⟩
    `($op $cond (fun $id:ident => $pos) (fun $id:ident => $neg))
  else
    `($op $cond (fun _ => $pos) (fun _ => $neg))
  let first ← `(tactic| refine%$(stx[0]) $value)
  sequence (first :: (posCases ++ negCases))

public meta def ifThenElse := conditional false
public meta def depIfThenElse := conditional true

/-- Append the pinned final config item after the parsed user configuration. -/
private meta def addOption (action config : Syntax) : Syntax :=
  let options := action[1][0]
  let combined := Syntax.node options.getHeadInfo nullKind (config[0].getArgs ++ options.getArgs)
  action.setArg 1 (action[1].setArg 0 combined)

public meta def rewriteDefault : Macro := strictly fun stx => do
  let rules : TSyntax ``rwRuleSeq := ⟨stx[2]⟩
  let inner ← `(tactic| rw (transparency := .default) $rules:rwRuleSeq)
  let loc := Syntax.node inner.raw.getHeadInfo nullKind stx[3].getArgs
  return addOption (inner.raw.setArg 3 loc) stx[1]

public meta def firstConstructor : Macro := strictly fun stx => do
  let inner ← `(tactic| constructor +first)
  return addOption inner.raw stx[1]

end OmegaChecks.InitCompiler.ExtraTacticSyntax
