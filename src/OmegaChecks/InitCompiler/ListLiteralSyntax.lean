module
prelude
public meta import Init.NotationExtra
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean
namespace OmegaChecks.InitCompiler.ListLiteralSyntax
open StrictRule (strictly)

private meta def ident (ref : Syntax) (raw : String) (n : Name) : Ident :=
  ⟨.ident ref.getHeadInfo raw.toRawSubstring n [.decl n []]⟩

private meta def entries : List Syntax → List Term
  | [] => []
  | [x] => [⟨x⟩]
  | x :: _ :: rest => ⟨x⟩ :: entries rest

private meta def chain (cons : Ident) (tail : Term) : List Term → MacroM Term
  | [] => pure tail
  | x :: xs => do
    let rest ← chain cons tail xs
    `($cons:ident $x $rest)

private meta def cons (ref : Syntax) := ident ref "Omega.List.cons" `Omega.List.cons

/-- Tactic configurations read by Lean use the physical list constructors. -/
public meta def configurationList (stx : Syntax) : MacroM Term :=
  chain (ident stx "List.cons" `List.cons) (ident stx "List.nil" `List.nil) (entries stx[1].getArgs.toList)

public meta def literal : Macro := strictly fun stx => do
  let nil := ident stx "Omega.List.nil" `Omega.List.nil
  if stx[1].getArgs.size < 64 then
    chain (cons stx) nil (entries stx[1].getArgs.toList)
  else
    let args : Syntax.TSepArray `term "," := ⟨stx[1].getArgs⟩
    `(%[ $args,* | $nil:ident ])

private meta def balanced (fuel : Nat) (cons : Ident) (items : List Term) (tail : Term) : MacroM Term := do
  match fuel with
  | 0 => chain cons tail items
  | k + 1 =>
    let size := items.length
    if size < 8 then chain cons tail items else
      let cut := size / 2
      let suffix ← balanced k cons (items.drop cut) tail
      let var ← withFreshMacroScope `(ident| y)
      let left ← balanced k cons (items.take cut) var
      `(let $var:ident := $suffix; $left)

public meta def arrayLiteral : Macro := strictly fun stx => do
  let items := entries stx[1].getArgs.toList
  let nil := ident stx "Omega.List.nil" `Omega.List.nil
  let values ← balanced items.length (cons stx) items nil
  let convert := ident stx "Omega.List.toArray" `Omega.List.toArray
  `($convert:ident $values)

public meta def withTail : Macro := strictly fun stx => do
  let items := entries stx[1].getArgs.toList
  let tail : Term := ⟨stx[3]⟩
  balanced items.length (cons stx) items tail

end OmegaChecks.InitCompiler.ListLiteralSyntax
