module
prelude
public meta import Init.Data.ToString.Macro
public meta import Init.MacroTrace
public meta import Init.Data.Format.Macro
public meta import Init.Data.String.Basic
import all Init.Meta.Defs
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean
namespace OmegaChecks.InitCompiler.HostedInterpolation
open StrictRule (strictly)

private meta def constant (n : Name) : Term :=
  ⟨.ident .none "".toRawSubstring n [.decl n []]⟩

private meta def applied (fn : Term) (args : TSyntaxArray `term) : Term :=
  ⟨mkNode `Lean.Parser.Term.app #[fn, mkNullNode args.raw]⟩

/-- Six hexadecimal digits represent each Unicode scalar in a literal term. -/
private meta def scalarLiteral (c : Char) : Term :=
  let digit := fun (shift : UInt32) =>
    let i := (c.val >>> shift) &&& 15
    String.Internal.extract "0123456789abcdef" ⟨i.toNat⟩ ⟨(i + 1).toNat⟩
  let text := [20, 16, 12, 8, 4, 0].foldl (fun out k => String.Internal.append out (digit k)) "0x"
  ⟨(Syntax.mkNumLit text).raw⟩

/-- Each step advances by one UTF-8 scalar until the pinned raw cursor reaches the end. -/
private meta partial def literalChars (host : Bool) (s : String) (pos : String.Pos.Raw) : Term :=
  if String.Internal.atEnd s pos then constant (if host then `List.nil else `Omega.List.nil)
  else
    let scalar := applied (constant (if host then `Char.ofNat else `Omega.Char.ofNat)) #[scalarLiteral (String.Internal.get s pos)]
    let tail := literalChars host s (String.Internal.next s pos)
    applied (constant (if host then `List.cons else `Omega.List.cons)) #[scalar, tail]

private meta def literal (host : Bool) (s : String) : Term :=
  applied (constant (if host then `String.ofList else `Omega.String.ofList)) #[literalChars host s 0]

set_option backward.match.sparseCases false in
private meta def component (stx : Syntax) : Option String :=
  match stx with
  | .node _ kind ⟨.atom _ s :: []⟩ =>
    if kind == interpolatedStrLitKind then (private_decl% Lean.Syntax.decodeInterpStrLit) s else none
  | _ => none

private meta def joinChunks (host : Bool) (convert : Term) (chunks : List Syntax) : MacroM Term := do
  let append := constant (if host then `HAppend.hAppend else `Omega.HAppend.hAppend)
  let rec go (result : Option Term) : List Syntax → MacroM Term
    | [] => pure (result.getD (applied convert #[literal host ""]))
    | item :: rest => do
      let elem ← withRef item do
        match component item with
        | none => pure (some (applied convert #[⟨item⟩]))
        | some s => if String.Internal.isEmpty s then pure none else pure (some (applied convert #[literal host s]))
      match elem with
      | none => go result rest
      | some part =>
        let merged := result.elim part fun prev => applied append #[prev, part]
        go (some merged) rest
  go none chunks

private meta def expandChunks (chunks : List Syntax) (strictType hostType strictConvert hostConvert : Name) :
    MacroM Term := do
  let strict ← `(($(← joinChunks false (constant strictConvert) chunks) : $(constant strictType)))
  if ← Macro.hasDecl `String then
    let official ← `(($(← joinChunks true (constant hostConvert) chunks) : $(constant hostType)))
    `(by first | exact $strict | exact $official)
  else pure strict

private meta def stringRule : Macro
  | `(s! $interpolation) =>
    expandChunks interpolation.raw.getArgs.toList `Omega.String `String `Omega.ToString.toString `ToString.toString
  | _ => Macro.throwUnsupported

private meta def formatRule : Macro
  | `(f! $interpolation) => expandChunks interpolation.raw.getArgs.toList
      `Omega.Std.Format `Std.Format `Omega.Std.ToFormat.format `Std.ToFormat.format
  | _ => Macro.throwUnsupported

private meta def traceName (host : Bool) : Name → Term
  | .anonymous => constant (if host then `Lean.Name.anonymous else `Omega.Lean.Name.anonymous)
  | .str parent part =>
    applied (constant (if host then `Lean.Name.mkStr else `Omega.Lean.Name.mkStr))
      #[traceName host parent, literal host part]
  | .num parent idx =>
    applied (constant (if host then `Lean.Name.mkNum else `Omega.Lean.Name.mkNum))
      #[traceName host parent, ⟨(Syntax.mkNumLit (Nat.repr idx)).raw⟩]

/-- Quoted trace names erase macro scopes and the message uses the matching string representation. -/
private meta def traceRule : Macro
  | `(Macro.trace[ $cls:ident ] $msg) => do
    let name := cls.getId.eraseMacroScopes
    let chunks := msg.raw.getArgs.toList
    let term (host : Bool) := do
      let traceFn := constant (if host then `Lean.Macro.trace else `Omega.Lean.Macro.trace)
      let convert := constant (if host then `ToString.toString else `Omega.ToString.toString)
      return applied traceFn #[traceName host name, ← joinChunks host convert chunks]
    let strict ← term false
    if ← Macro.hasDecl `Lean.Macro.trace then
      let official ← term true
      `(by first | exact $strict | exact $official)
    else pure strict
  | _ => Macro.throwUnsupported

public meta def expand : Macro := strictly stringRule
public meta def expandFormat : Macro := strictly formatRule
public meta def expandTrace : Macro := strictly traceRule

end OmegaChecks.InitCompiler.HostedInterpolation
