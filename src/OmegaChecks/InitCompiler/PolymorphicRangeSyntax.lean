module
prelude
public meta import Init.Data.Range.Polymorphic.PRange
public meta import Init.NotationExtra
public meta import OmegaChecks.InitCompiler.StrictRule

open Lean
namespace OmegaChecks.InitCompiler.PolymorphicRangeSyntax
open StrictRule (strictly)

private meta def callee (spelling : String) (name : Name) : Ident :=
  ⟨.ident .none spelling.toRawSubstring name [.decl name []]⟩

/-- Construct the pinned interval shape, preserving the order and openness of its bounds. -/
private meta def expandRange : Macro
  | `($a...=$b) => do
    let ctor := callee "Omega.Std.Rcc.mk" `Omega.Std.Rcc.mk
    `($ctor:ident $a $b)
  | `(*...=$b) => do
    let ctor := callee "Omega.Std.Ric.mk" `Omega.Std.Ric.mk
    `($ctor:ident $b)
  | `($a...*) => do
    let ctor := callee "Omega.Std.Rci.mk" `Omega.Std.Rci.mk
    `($ctor:ident $a)
  | `(*...*) => do
    let ctor := callee "Omega.Std.Rii.mk" `Omega.Std.Rii.mk
    `($ctor:ident)
  | `($a<...=$b) => do
    let ctor := callee "Omega.Std.Roc.mk" `Omega.Std.Roc.mk
    `($ctor:ident $a $b)
  | `($a<...*) => do
    let ctor := callee "Omega.Std.Roi.mk" `Omega.Std.Roi.mk
    `($ctor:ident $a)
  | `($a...<$b) => do
    let ctor := callee "Omega.Std.Rco.mk" `Omega.Std.Rco.mk
    `($ctor:ident $a $b)
  | `($a...$b) => do
    let ctor := callee "Omega.Std.Rco.mk" `Omega.Std.Rco.mk
    `($ctor:ident $a $b)
  | `(*...<$b) => do
    let ctor := callee "Omega.Std.Rio.mk" `Omega.Std.Rio.mk
    `($ctor:ident $b)
  | `(*...$b) => do
    let ctor := callee "Omega.Std.Rio.mk" `Omega.Std.Rio.mk
    `($ctor:ident $b)
  | `($a<...<$b) => do
    let ctor := callee "Omega.Std.Roo.mk" `Omega.Std.Roo.mk
    `($ctor:ident $a $b)
  | `($a<...$b) => do
    let ctor := callee "Omega.Std.Roo.mk" `Omega.Std.Roo.mk
    `($ctor:ident $a $b)
  | _ => Macro.throwUnsupported

public meta def polymorphicRange : Macro := strictly expandRange

end OmegaChecks.InitCompiler.PolymorphicRangeSyntax
