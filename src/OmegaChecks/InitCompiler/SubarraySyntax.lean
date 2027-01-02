module
prelude
public import Init.Meta.Defs
import all Init.Data.Array.Subarray
public meta import OmegaChecks.InitCompiler.StrictRule

/-! The pinned subarray parsers with distinct syntax kinds for strict arrays. -/

namespace OmegaChecks.InitCompiler.SubarraySyntax
open StrictRule (strictly)

open Lean

private meta def term := ParserDescr.cat `term 0
private meta def colon := ParserDescr.symbol ":"
private meta def seq := ParserDescr.binary `andthen

private meta def slice (kind : Name) (bounds : ParserDescr) : TrailingParserDescr :=
  .trailingNode kind 1024 0 (seq (seq (seq (.const `noWs) (.symbol "[")) (.unary `withoutPosition bounds)) (.symbol "]"))

public meta def between := slice `Omega.Array.«term__[_:_]» (seq (seq term colon) term)
public meta def fromIndex := slice `Omega.Array.«term__[_:]» (seq term colon)
public meta def untilIndex := slice `Omega.Array.«term__[:_]» (seq colon term)

-- The full grammars, including precedence and position handling, reduce to the pinned descriptors.
private meta def withKind (kind : Name) : TrailingParserDescr → TrailingParserDescr
  | .trailingNode _ prec lhs parser => .trailingNode kind prec lhs parser
  | other => other

example : withKind `Array.«term__[_:_]» between = Array.«term__[_:_]» := rfl
example : withKind `Array.«term__[_:]» fromIndex = Array.«term__[_:]» := rfl
example : withKind `Array.«term__[:_]» untilIndex = Array.«term__[:_]» := rfl

private meta def callee (spelling : String) (name : Name) : Ident :=
  ⟨.ident .none spelling.toRawSubstring name [.decl name []]⟩

private meta def toSubarray := callee "Omega.Array.toSubarray" `Omega.Array.toSubarray
private meta def arraySize := callee "Omega.Array.size" `Omega.Array.size

public meta def expandBetween : Macro := strictly fun stx => do
  let xs : TSyntax `term := ⟨stx[0]⟩
  let start : TSyntax `term := ⟨stx[2]⟩
  let stop : TSyntax `term := ⟨stx[4]⟩
  `($(toSubarray) $xs $start $stop)

public meta def expandFrom : Macro := strictly fun stx => do
  let xs : TSyntax `term := ⟨stx[0]⟩
  let start : TSyntax `term := ⟨stx[2]⟩
  `(let a := $xs; $(toSubarray) a $start ($(arraySize) a))

public meta def expandUntil : Macro := strictly fun stx => do
  let xs : TSyntax `term := ⟨stx[0]⟩
  let stop : TSyntax `term := ⟨stx[3]⟩
  `($(toSubarray) $xs 0 $stop)

end OmegaChecks.InitCompiler.SubarraySyntax
