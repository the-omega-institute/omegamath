/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Markus Himmel
-/
module
prelude
public import OmegaInit.Data.Function
public import OmegaInit.Data.Range.Polymorphic.Basic
import OmegaInit.Data.Order.Lemmas
import OmegaInit.Data.Option.Function
import OmegaInit.Data.Option.Lemmas
import OmegaInit.PropLemmas

port_native_records Std.PRange.UpwardEnumerable.Map
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesLE
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesLT
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesRxcSize
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesRxoSize
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesRxiSize
port_prop_record Std.PRange.UpwardEnumerable.Map.PreservesLeast?

port_definition Std.PRange.UpwardEnumerable.Map.noConfusionType with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.Map.noConfusion with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.Map.mk.noConfusion with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.Map._sizeOf_1 with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.Map._sizeOf_inst with_pinned_visibility
port_definition Std.PRange.UpwardEnumerable.Map.ctorIdx with_native_code with_pinned_visibility
port_proof Std.PRange.UpwardEnumerable.Map.mk.sizeOf_spec by_reflexivity
port_proof Std.PRange.UpwardEnumerable.Map.mk.inj
port_proof Std.PRange.UpwardEnumerable.Map.succ?_eq_none_iff by_constructive_casts
port_proof Std.PRange.UpwardEnumerable.Map.succ?_eq_some_iff by_constructive_casts
namespace Omega.Std.PRange.UpwardEnumerable.Map

private theorem transferLE {α : Type u} {β : Type v} [UpwardEnumerable α] [UpwardEnumerable β]
    (f : Map α β) {a b : α} : Iff (UpwardEnumerable.LE a b) (UpwardEnumerable.LE (f.toFun a) (f.toFun b)) :=
  Iff.intro
    (fun h => h.elim fun n hn => Exists.intro n ((f.succMany?_toFun _ _).trans (congrArg (Option.map f.toFun) hn)))
    (fun h => h.elim fun n hn => Exists.intro n (Option.map_injective f.injective ((f.succMany?_toFun _ _).symm.trans hn)))

private theorem transferLT {α : Type u} {β : Type v} [UpwardEnumerable α] [UpwardEnumerable β]
    (f : Map α β) {a b : α} : Iff (UpwardEnumerable.LT a b) (UpwardEnumerable.LT (f.toFun a) (f.toFun b)) :=
  Iff.intro
    (fun h => h.elim fun n hn => Exists.intro n ((f.succMany?_toFun _ _).trans (congrArg (Option.map f.toFun) hn)))
    (fun h => h.elim fun n hn => Exists.intro n (Option.map_injective f.injective ((f.succMany?_toFun _ _).symm.trans hn)))

end Omega.Std.PRange.UpwardEnumerable.Map

port_proof Std.PRange.UpwardEnumerable.Map.le_iff using Omega.Std.PRange.UpwardEnumerable.Map.transferLE
port_proof Std.PRange.UpwardEnumerable.Map.lt_iff using Omega.Std.PRange.UpwardEnumerable.Map.transferLT
port_proof Std.PRange.UpwardEnumerable.LE.eq_1 by_reflexivity exposing_proof
port_proof Std.PRange.UpwardEnumerable.LT.eq_1 by_reflexivity exposing_proof
port_alternative_proof Std.PRange.LawfulUpwardEnumerable.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.PRange.instPreservesLTOfLawfulOrderLTOfPreservesLE from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.PRange.LawfulUpwardEnumerableLE.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.Rxc.LawfulHasSize.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.Rxc.IsAlwaysFinite.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.PRange.LawfulUpwardEnumerableLT.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.Rxo.LawfulHasSize.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.Rxo.IsAlwaysFinite.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_alternative_proof Std.Rxi.LawfulHasSize.ofMap from OmegaChecks.InitPort.Alternatives.Collect.Range
port_proof Std.Rxi.IsAlwaysFinite.ofMap by_constructive_casts
namespace Omega.Std.PRange
private theorem transferLeast {α : Type u} {β : Type v} [UpwardEnumerable α] [UpwardEnumerable β]
    [Least? α] [Least? β] [LawfulUpwardEnumerableLeast? β] (f : UpwardEnumerable.Map α β)
    [f.PreservesLeast?] : LawfulUpwardEnumerableLeast? α :=
  LawfulUpwardEnumerableLeast?.mk (fun a => (LawfulUpwardEnumerableLeast?.least?_le (f.toFun a)).elim fun lo hlo =>
    let mapped := (UpwardEnumerable.Map.PreservesLeast?.map_least? (f := f)).trans hlo.left
    Option.casesOn (motive := fun x => Eq (least? (α := α)) x →
        Eq (Option.map f.toFun x) (Option.some lo) →
        Exists (fun b => And (Eq (least? (α := α)) (Option.some b)) (UpwardEnumerable.LE b a)))
      (least? (α := α))
      (fun _ h => False.elim (Option.some_ne_none lo h.symm))
      (fun b hb h => Exists.intro b (And.intro hb (f.le_iff.mpr
        (Eq.subst (motive := fun x => UpwardEnumerable.LE x (f.toFun a)) (Option.some.inj h).symm hlo.right))))
      rfl mapped)
end Omega.Std.PRange
port_proof Std.PRange.LawfulUpwardEnumerableLeast?.ofMap using Omega.Std.PRange.transferLeast
attribute [instance] Omega.Std.PRange.instPreservesLTOfLawfulOrderLTOfPreservesLE

namespace Omega.Std.PRange.UpwardEnumerable.Map

/- Unported: succ?_toFun' is an equality of functions. Its field succ?_toFun
proves the pointwise equality. Applying the full rule to identity maps between
two enumerations already yields extensionality for arbitrary endofunctions. -/
private theorem endofunctionExtensionality
    (rule : ∀ {α β : Type u} [d : UpwardEnumerable α] [e : UpwardEnumerable β] (f : Map α β),
      Eq (Function.comp e.succ? f.toFun) (Function.comp (Option.map f.toFun) d.succ?))
    {γ : Type u} (g h : γ → γ) (same : ∀ a, Eq (g a) (h a)) : Eq g h :=
  let enumeration (k : γ → γ) : UpwardEnumerable γ :=
    UpwardEnumerable.mk (fun a => Option.some (k a)) (fun _ _ => Option.none)
  let f : @Map γ γ (enumeration h) (enumeration g) :=
    @Map.mk γ γ (enumeration h) (enumeration g) (fun a => a) (fun {_ _} e => e)
      (fun a => congrArg Option.some (same a)) (fun _ _ => rfl)
  congrArg (fun step : γ → Option γ => fun a => Option.getD (step a) a)
    (@rule γ γ (enumeration h) (enumeration g) f)

/- Unported: Map.mk.injEq equates two propositions. Its forward implication is
Map.mk.inj. Transporting the single data field gives the converse, with proof
irrelevance identifying all three law fields. -/
private theorem constructorIff {α : Type u} {β : Type v} [UpwardEnumerable α] [UpwardEnumerable β]
    (f g : Map α β) : Iff (Eq f g) (Eq f.toFun g.toFun) :=
  Iff.intro (congrArg Map.toFun) (fun h =>
    Map.casesOn (motive := fun x => ∀ y : Map α β, Eq x.toFun y.toFun → Eq x y) f
      (fun ff i s ss y => Map.casesOn (motive := fun y => Eq ff y.toFun → Eq (Map.mk ff i s ss) y) y
        (fun gg j t tt e =>
          Eq.rec (motive := fun gg _ => ∀ j t tt, Eq (Map.mk ff i s ss) (Map.mk gg j t tt))
            (fun _ _ _ => rfl) e j t tt)) g h)

end Omega.Std.PRange.UpwardEnumerable.Map

/- Open constructor proposition equalities at their pinned types.
Std.PRange.UpwardEnumerable.Map.mk.injEq.
The strict .inj declarations have the pinned types. Both implications of each listed equality are
checked by hasStrictConstructorIff. -/
