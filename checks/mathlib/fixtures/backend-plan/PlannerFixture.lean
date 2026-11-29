module

public import OmegaBuild.Commands

/-! A constructor can reach an axiom through another constructor of its inductive type. -/
compile_only_with_mathlib

namespace PlannerFixture

private axiom payload : Prop
private axiom proof : payload

public opaque HiddenCarrier : Type := (fun _ : payload => Unit) proof

public inductive Cycle where
  | first : Cycle
  | second : HiddenCarrier → Cycle → Cycle

public theorem emptyClosure : True := True.intro

public theorem privateDependency : True := (fun _ : payload => True.intro) proof

public opaque hiddenOpaque : True := (fun _ : payload => True.intro) proof

public theorem extensionality (p : Prop) (h : True ↔ p) : True = p := propext h

public noncomputable def chooseCycle : Cycle :=
  Classical.choice ⟨Cycle.first⟩

end PlannerFixture
