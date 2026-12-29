module
public import OmegaChecks.InitInventory.Extensionality
public import Init.Data.Range.Polymorphic.Lemmas
import all Init.Data.Range.Polymorphic.Lemmas
import all Init.Data.Range.Polymorphic.Iterators
import all Init.Data.Iterators.Consumers.Loop
import all OmegaChecks.InitPort.Alternatives.RangeLoop
import all OmegaChecks.Interface.Equations.RangeLoop

/-! The first range output reads a value into the accumulator. The next output
applies the callback to that value and stops. Callback congruence on these two
outputs identifies the entire readers. -/

public section
open Std Std.PRange
namespace OmegaChecks.InitBoundaries.RangeCongruence
universe u v z

/-- Four successive values suffice for every combination of open and closed endpoints. -/
private abbrev Index := ULift.{u} (Fin 4)

private instance : UpwardEnumerable Index where
  succ? a := (succ? a.down).map ULift.up
  succMany? j a := (succMany? j a.down).map ULift.up

private instance : LawfulUpwardEnumerable Index where
  succMany?_zero a := congrArg (Option.map ULift.up) (succMany?_zero (a := a.down))
  succMany?_add_one j a := by
    change (succMany? (j + 1) a.down).map _ = ((succMany? j a.down).map _).bind _
    rw [succMany?_add_one]
    cases succMany? j a.down <;> rfl
  ne_of_lt a b := by
    rintro ⟨j, hj⟩ rfl
    apply UpwardEnumerable.lt_irrefl (α := Fin 4)
    refine ⟨j, ?_⟩
    change (succMany? (j + 1) a.down).map ULift.up = some a at hj
    cases e : succMany? (j + 1) a.down with
    | none => rw [e] at hj; cases hj
    | some q => rw [e] at hj; exact congrArg some (congrArg ULift.down (Option.some.inj hj))

private instance leastIndex : Least? Index := ⟨some ⟨0⟩⟩

private instance : LawfulUpwardEnumerableLeast? Index where
  least?_le a := by
    obtain ⟨b, hb, j, reach⟩ := UpwardEnumerable.least?_le (a := a.down)
    have : b = 0 := (Option.some.inj hb).symm
    subst b
    exact ⟨⟨0⟩, rfl, j, congrArg (Option.map ULift.up) reach⟩

private instance : LE Index := ⟨fun a b => a.down ≤ b.down⟩
private instance : LT Index := ⟨fun a b => a.down < b.down⟩
private instance : DecidableLT Index := fun a b => inferInstanceAs (Decidable (a.down < b.down))
private instance : DecidableLE Index := fun a b => inferInstanceAs (Decidable (a.down ≤ b.down))

private theorem reach_iff (j : Nat) (a b : Index) :
    succMany? j a = some b ↔ succMany? j a.down = some b.down := by
  change (succMany? j a.down).map ULift.up = some b ↔ _
  cases succMany? j a.down with
  | none => constructor <;> intro h <;> cases h
  | some q => exact ⟨fun h => congrArg some (congrArg ULift.down (Option.some.inj h)),
      fun h => congrArg (fun t => some (ULift.up t)) (Option.some.inj h)⟩

private instance : LawfulUpwardEnumerableLE Index where
  le_iff a b := (UpwardEnumerable.le_iff (a := a.down) (b := b.down)).trans <|
    exists_congr fun j => (reach_iff j a b).symm

private instance : LawfulUpwardEnumerableLT Index where
  lt_iff a b := (UpwardEnumerable.lt_iff (a := a.down) (b := b.down)).trans <|
    exists_congr fun j => (reach_iff (j + 1) a b).symm

private theorem ends (a : Index) : succMany? 4 a = none := by
  change (succMany? 4 a.down).map ULift.up = _
  have done : ∀ k : Fin 4, succMany? 4 k = none := by decide
  rw [done]; rfl

private instance : Rxi.IsAlwaysFinite Index := ⟨fun a => ⟨4, ends a⟩⟩
private instance : Rxc.IsAlwaysFinite Index := ⟨fun a _ => ⟨4, by rw [ends]; trivial⟩⟩
private instance : Rxo.IsAlwaysFinite Index := ⟨fun a _ => ⟨4, by rw [ends]; trivial⟩⟩

private def action {T : Type u} (f : T → T) (first : Bool) (s : Option T) :
    ReaderM T (ForInStep (Option T)) :=
  if first then fun t => .yield (some t)
  else match s with
    | none => fun _ => .done none
    | some t => fun _ => .done (some (f t))

private theorem actionCongr {T : Type u} {f g : T → T} (h : ∀ t, f t = g t)
    (first : Bool) (s : Option T) : action f first s = action g first s := by
  cases first with
  | false =>
    cases s with
    | none => rfl
    | some t => exact congrArg (fun y (_ : T) => ForInStep.done (some y)) (h t)
  | true => rfl

private def twoReads {T : Type u} (f : T → T) : ReaderM T (Option T) := do
  match ← action f true none with
  | .done c => return c
  | .yield c =>
    match ← action f false c with
    | .done d | .yield d => return d

def TwoReadCongruence.{w} : Prop := ∀ {T : Type w} {f g : T → T},
  (∀ t, f t = g t) → twoReads f = twoReads g

theorem funextOfTwoReads (congr : TwoReadCongruence.{max 1 u v}) : type_of% @funext.{u,v} := by
  apply funextFromEndomorphisms
  intro T f g h
  exact congrArg (fun (q : ReaderM T (Option T)) t => (q t).getD t) (congr h)

open OmegaChecks.InitPort.Alternatives (finiteRxcLoop finiteRxoLoop finiteRxiLoop finiteFix₃)
private theorem succZero : succ? (⟨0⟩ : Index.{u}) = some ⟨1⟩ := rfl

private theorem unfoldTwice {A : Sort _} {R : A → A → Prop} {C : A → Sort _}
    (wf : WellFounded R) (step : ∀ x, (∀ y, R y x → C y) → C x) (x : A) :
    wf.fix step x = step x (fun y _ => step y (fun z _ => wf.fix step z)) := by
  calc
    _ = WellFounded.fixF step x (Acc.intro x (fun y _ => Acc.intro y (fun z _ => wf.apply z))) := rfl
    _ = _ := rfl

/-- Bound the specialization to two outputs. The first callback saves the reader input
and the second callback returns its image. -/
private theorem ofRange {ρ : Type z} [mem : Membership Index.{u} ρ] (r : ρ) (first : Nat)
    (inst : ∀ (T : Type u), ForIn' (ReaderM T) ρ Index mem)
    (agree : ∀ {T : Type u} {f g : (a : Index) → a ∈ r → Option T → ReaderM T (ForInStep (Option T))},
      (∀ a ha c, f a ha c = g a ha c) → (inst T).forIn' r none f = (inst T).forIn' r none g)
    (compute : ∀ {T : Type u} (k : T → T),
      (inst T).forIn' r none (fun a _ => action k (a.down.val == first)) = twoReads k) :
    TwoReadCongruence.{u} := by
  intro T f g h
  exact (compute f).symm.trans <| (agree (fun a _ c => actionCongr h _ c)).trans (compute g)

theorem ofRic (law : type_of% (@Std.Ric.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Ric.mk (⟨1⟩ : Index.{u})) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Ric.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Ric.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxcLoop,
    Ric.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxcLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRio (law : type_of% (@Std.Rio.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Rio.mk (⟨2⟩ : Index.{u})) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Rio.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Rio.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxoLoop,
    Rio.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxoLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRcc (law : type_of% (@Std.Rcc.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Rcc.mk (⟨0⟩ : Index.{u}) ⟨1⟩) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Rcc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Rcc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxcLoop,
    Rcc.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxcLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRco (law : type_of% (@Std.Rco.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Rco.mk (⟨0⟩ : Index.{u}) ⟨2⟩) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Rco.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Rco.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxoLoop,
    Rco.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxoLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRoc (law : type_of% (@Std.Roc.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Roc.mk (⟨0⟩ : Index.{u}) ⟨2⟩) 1 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Roc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Roc.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxcLoop,
    Roc.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxcLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRoo (law : type_of% (@Std.Roo.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Roo.mk (⟨0⟩ : Index.{u}) ⟨3⟩) 1 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Roo.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Roo.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxoLoop,
    Roo.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxoLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRci (law : type_of% (@Std.Rci.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Rci.mk (⟨0⟩ : Index.{u})) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Rci.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Rci.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxiLoop,
    Rci.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxiLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRoi (law : type_of% (@Std.Roi.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange (Roi.mk (⟨0⟩ : Index.{u})) 1 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Roi.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Roi.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxiLoop,
    Roi.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxiLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

theorem ofRii (law : type_of% (@Std.Rii.forIn'_congr.{u,u})) : TwoReadCongruence.{u} := by
  apply ofRange.{u,0} (⟨⟩ : Rii Index.{u}) 0 (fun _ => inferInstance)
    (fun h => law rfl rfl h)
  intro T k
  rw [← OmegaChecks.Interface.Equations.Std.Rii.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId]
  dsimp only [forIn', ForIn'.forIn', OmegaChecks.InitPort.Alternatives.Std.Rii.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLeast?OfMonadOfFiniteIteratorId,
    Iter.instForIn', IteratorLoop.finiteForIn', IteratorLoop.forIn, finiteRxiLoop,
    Rii.Internal.iter, Iter.toIterM, Least?.least?, leastIndex, succZero]
  unfold finiteRxiLoop.loop finiteFix₃
  rw [unfoldTwice]
  rfl

open Lean in
run_cmd do
  unless (← collectAxioms ``funextOfTwoReads).isEmpty do
    throwError "the two-output reader witness uses axioms"

/-- Pointwise equal endomorphisms of every type in this universe are equal. -/
def EndomorphismExtensionality.{w} : Prop := ∀ {T : Type w} {f g : T → T}, (∀ x, f x = g x) → f = g

private theorem extOfTwoReads (h : TwoReadCongruence.{u}) : EndomorphismExtensionality.{u} := by
  intro T f g agree
  exact congrArg (fun (q : ReaderM T (Option T)) x => (q x).getD x) (h agree)

private theorem extForFunctions (ext : EndomorphismExtensionality.{u}) {A B : Type u}
    {f g : A → B} (agree : ∀ x, f x = g x) : f = g := by
  let embed (h : A → B) (s : Sum A B) : Sum A B := Sum.rec (fun x => .inr (h x)) Sum.inr s
  have eq : embed f = embed g := ext (fun s => by
    cases s with
    | inl x => exact congrArg Sum.inr (agree x)
    | inr x => rfl)
  exact congrArg (fun k x => Sum.rec (motive := fun _ => B) (fun _ => f x) id (k (.inl x))) eq

private theorem callbackEq (ext : EndomorphismExtensionality.{u}) {A B C : Type u} {P : A → Prop}
    {f g : (x : A) → P x → B → C} (h : ∀ x p b, f x p b = g x p b) : f = g := by
  let pack (k : (x : A) → P x → B → C) (t : Subtype P × B) := k t.1.val t.1.property t.2
  have eq : pack f = pack g := extForFunctions ext fun t => h _ _ _
  exact congrArg (fun k x hx b => k (⟨x, hx⟩, b)) eq

/-- Pack the membership evidence and the accumulator into the domain of a single callback. -/
local macro "range_congr_from_ext " e:ident : tactic =>
  `(tactic| (intros; subst_eqs; rename_i init r f g agree
             exact congrArg (fun k => forIn' r init k) (callbackEq $e (f := f) (g := g) agree)))

theorem rccExt : (type_of% @Std.Rcc.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRcc law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRcc (law : type_of% @Std.Rcc.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRcc law)

theorem rcoExt : (type_of% @Std.Rco.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRco law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRco (law : type_of% @Std.Rco.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRco law)

theorem rciExt : (type_of% @Std.Rci.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRci law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRci (law : type_of% @Std.Rci.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRci law)

theorem rocExt : (type_of% @Std.Roc.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRoc law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRoc (law : type_of% @Std.Roc.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRoc law)

theorem rooExt : (type_of% @Std.Roo.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRoo law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRoo (law : type_of% @Std.Roo.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRoo law)

theorem roiExt : (type_of% @Std.Roi.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRoi law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRoi (law : type_of% @Std.Roi.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRoi law)

theorem ricExt : (type_of% @Std.Ric.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRic law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRic (law : type_of% @Std.Ric.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRic law)

theorem rioExt : (type_of% @Std.Rio.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRio law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRio (law : type_of% @Std.Rio.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRio law)

theorem riiExt : (type_of% @Std.Rii.forIn'_congr.{u,u}) ↔ EndomorphismExtensionality.{u} := by
  refine ⟨fun law => extOfTwoReads (ofRii law), fun ext => ?_⟩
  range_congr_from_ext ext

theorem funextOfRii (law : type_of% @Std.Rii.forIn'_congr.{max 1 u v, max 1 u v}) : type_of% @funext.{u,v} :=
  funextOfTwoReads (ofRii law)

/-- The range forms have one pinned law per pair of endpoints. -/
def extensionalityWitness? (law : Lean.Name) : Option Lean.Name :=
  match law with
  | ``Std.Rcc.forIn'_congr => some ``funextOfRcc
  | ``Std.Rco.forIn'_congr => some ``funextOfRco
  | ``Std.Rci.forIn'_congr => some ``funextOfRci
  | ``Std.Roc.forIn'_congr => some ``funextOfRoc
  | ``Std.Roo.forIn'_congr => some ``funextOfRoo
  | ``Std.Roi.forIn'_congr => some ``funextOfRoi
  | ``Std.Ric.forIn'_congr => some ``funextOfRic
  | ``Std.Rio.forIn'_congr => some ``funextOfRio
  | ``Std.Rii.forIn'_congr => some ``funextOfRii
  | _ => none

/- Membership transport cancels inside each callback by proof irrelevance. -/
local macro "flip_traversal " member:ident : tactic =>
  `(tactic| constructor <;> intro h <;> intros <;> rename_i callback <;> first
    | exact (h (f := fun a ha acc => callback a (($member).mpr ha) acc)).symm
    | exact (h (f := fun a ha acc => callback a (($member).mp ha) acc)).symm)

@[instance_reducible] private def decideRangeLT {α : Type u} [LE α] [DecidableLE α] [LT α]
    [UpwardEnumerable α] [LawfulUpwardEnumerable α] [LawfulUpwardEnumerableLE α]
    [LawfulUpwardEnumerableLT α] : DecidableLT α := fun a b =>
  decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) ⟨fun ⟨ab, ba⟩ =>
    UpwardEnumerable.lt_iff.mpr (UpwardEnumerable.lt_of_le_of_ne
      (UpwardEnumerable.le_iff.mp ab) (fun eq => ba (eq ▸ ab))), fun ab =>
    ⟨UpwardEnumerable.le_iff.mpr (UpwardEnumerable.le_of_lt (UpwardEnumerable.lt_iff.mp ab)),
      fun ba => UpwardEnumerable.not_ge_of_lt (UpwardEnumerable.lt_iff.mp ab)
        (UpwardEnumerable.le_iff.mp ba)⟩⟩

theorem rccListDirections :
    (type_of% @Std.Rcc.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Rcc.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rcc.mem_toList_iff_mem

theorem rcoListDirections :
    (type_of% @Std.Rco.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Rco.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rco.mem_toList_iff_mem

theorem rciListDirections :
    (type_of% @Std.Rci.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Rci.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rci.mem_toList_iff_mem

attribute [local instance] decideRangeLT in
theorem rocListDirections :
    (type_of% @Std.Roc.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Roc.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Roc.mem_toList_iff_mem

theorem rooListDirections :
    (type_of% @Std.Roo.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Roo.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Roo.mem_toList_iff_mem

theorem roiListReverseOfForward :
    (type_of% @Std.Roi.forIn'_eq_forIn'_toList.{u,v}) →
      (type_of% @Std.Roi.forIn'_toList_eq_forIn'.{u,v}) := by
  intro h
  intros
  rename_i callback
  exact (h (f := fun a ha acc => callback a (Std.Roi.mem_toList_iff_mem.mpr ha) acc)).symm

theorem ricListDirections :
    (type_of% @Std.Ric.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Ric.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Ric.mem_toList_iff_mem

theorem rioListDirections :
    (type_of% @Std.Rio.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Rio.forIn'_toList_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rio.mem_toList_iff_mem

theorem riiListDirections :
    (type_of% @Std.Rii.forIn'_eq_forIn'_toList.{u,v}) ↔
      (type_of% @Std.Rii.forIn'_toList_eq_forIn'.{u,v}) := by
  constructor <;> intro h α <;> intros <;> rename_i callback
  · exact (h (f := fun a _ acc => callback a Std.Rii.mem_toList acc)).symm
  · letI : LT α := ⟨UpwardEnumerable.LT⟩
    letI : LawfulUpwardEnumerableLT α := ⟨fun _ _ => Iff.rfl⟩
    exact (h (f := fun a _ acc => callback a Std.Rii.mem acc)).symm

theorem rccArrayDirections :
    (type_of% @Std.Rcc.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Rcc.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rcc.mem_toArray_iff_mem

theorem rcoArrayDirections :
    (type_of% @Std.Rco.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Rco.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rco.mem_toArray_iff_mem

theorem rciArrayDirections :
    (type_of% @Std.Rci.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Rci.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rci.mem_toArray_iff_mem

attribute [local instance] decideRangeLT in
theorem rocArrayDirections :
    (type_of% @Std.Roc.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Roc.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Roc.mem_toArray_iff_mem

theorem rooArrayDirections :
    (type_of% @Std.Roo.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Roo.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Roo.mem_toArray_iff_mem

theorem roiArrayReverseOfForward :
    (type_of% @Std.Roi.forIn'_eq_forIn'_toArray.{u,v}) →
      (type_of% @Std.Roi.forIn'_toArray_eq_forIn'.{u,v}) := by
  intro h
  intros
  rename_i callback
  exact (h (f := fun a ha acc => callback a (Std.Roi.mem_toArray_iff_mem.mpr ha) acc)).symm

theorem ricArrayDirections :
    (type_of% @Std.Ric.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Ric.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Ric.mem_toArray_iff_mem

theorem rioArrayDirections :
    (type_of% @Std.Rio.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Rio.forIn'_toArray_eq_forIn'.{u,v}) := by
  flip_traversal Std.Rio.mem_toArray_iff_mem

theorem riiArrayDirections :
    (type_of% @Std.Rii.forIn'_eq_forIn'_toArray.{u,v}) ↔
      (type_of% @Std.Rii.forIn'_toArray_eq_forIn'.{u,v}) := by
  constructor <;> intro h α <;> intros <;> rename_i callback
  · exact (h (f := fun a _ acc => callback a Std.Rii.mem_toArray acc)).symm
  · letI : LT α := ⟨UpwardEnumerable.LT⟩
    letI : LawfulUpwardEnumerableLT α := ⟨fun _ _ => Iff.rfl⟩
    exact (h (f := fun a _ acc => callback a Std.Rii.mem acc)).symm

namespace RoiDecision

@[instance_reducible] def rangeDecidableLT {α : Type u} [LT α] [DecidableEq α] [UpwardEnumerable α]
    [LawfulUpwardEnumerableLT α] [Rxi.IsAlwaysFinite α] [LawfulUpwardEnumerable α] : DecidableLT α :=
  fun a b => decidable_of_iff (b ∈ (a<...*).toList) Std.Roi.mem_toList_iff_mem

/-- A decision procedure at every pinned finite upward enumeration. -/
abbrev AllFiniteLT.{w} := (α : Type w) → [LT α] → [UpwardEnumerable α] →
  [LawfulUpwardEnumerableLT α] → [Rxi.IsAlwaysFinite α] → [LawfulUpwardEnumerable α] → DecidableLT α

/-- Each label determines a chain of two points. Comparing its ends detects label equality. -/
private def next : Sum T T → Option (Sum T T)
  | .inl x => some (.inr x)
  | .inr _ => none

private instance pairedEnum (T : Type u) : UpwardEnumerable (Sum T T) where
  succ? := next
  succMany? n x := match n with | 0 => some x | 1 => next x | _ + 2 => none

private instance pairedLaw (T : Type u) : LawfulUpwardEnumerable (Sum T T) where
  succMany?_zero _ := rfl
  succMany?_add_one n x := by cases n with
    | zero => rfl
    | succ n => cases n <;> cases x <;> rfl
  ne_of_lt a b := by
    rintro ⟨n, h⟩ rfl
    cases n <;> cases a <;> cases h

private instance pairedLT (T : Type u) : LT (Sum T T) where
  lt a b := match a, b with | .inl x, .inr y => x = y | _, _ => False

private instance pairedCompat (T : Type u) : LawfulUpwardEnumerableLT (Sum T T) where
  lt_iff a b := by
    constructor
    · cases a <;> cases b <;> intro h
      all_goals first | exact False.elim h | cases h; exact ⟨0, rfl⟩
    · rintro ⟨n, h⟩
      cases n <;> cases a <;> cases b <;> cases h
      rfl

private instance pairedFinite (T : Type u) : Rxi.IsAlwaysFinite (Sum T T) :=
  ⟨fun _ => ⟨2, rfl⟩⟩

def equalityFromFiniteLT (build : AllFiniteLT.{u}) (T : Type u) : DecidableEq T :=
  fun x y => @build (Sum T T) _ _ _ _ _ (.inl x) (.inr y)

@[instance_reducible] def finiteLTFromEquality (eq : (T : Type u) → DecidableEq T) : AllFiniteLT.{u} := by
  intro T lt enum compat finite law
  letI := eq T
  exact rangeDecidableLT

theorem listForwardOfReverse (α : Type u) [DecidableEq α]
    (rev : type_of% @Std.Roi.forIn'_toList_eq_forIn'.{u,v}) :
    type_of% (@Std.Roi.forIn'_eq_forIn'_toList.{u,v} α) := by
  intro r lt enum lawfulLT finite lawful γ init m monad law f
  letI : DecidableLT α := rangeDecidableLT
  exact (rev (r := r) (f := fun a ha acc => f a (Std.Roi.mem_toList_iff_mem.mp ha) acc)).symm

theorem arrayForwardOfReverse (α : Type u) [DecidableEq α]
    (rev : type_of% @Std.Roi.forIn'_toArray_eq_forIn'.{u,v}) :
    type_of% (@Std.Roi.forIn'_eq_forIn'_toArray.{u,v} α) := by
  intro r lt enum lawfulLT finite lawful γ init m monad law f
  letI : DecidableLT α := rangeDecidableLT
  exact (rev (r := r) (f := fun a ha acc => f a (Std.Roi.mem_toArray_iff_mem.mp ha) acc)).symm

end RoiDecision

namespace RoiFromClosed
open Std.Iterators

private theorem collectTransport {α γ ρ : Type u} {m : Type u → Type v} [Monad m]
    [Membership α ρ] [ForIn' m ρ α inferInstance] {P : α → Prop} {x y : ρ}
    (h : x = y) (init : γ) (step : (a : α) → P a → γ → m (ForInStep γ))
    (hx : ∀ a, a ∈ x → P a) (hy : ∀ a, a ∈ y → P a) :
    ForIn'.forIn' x init (fun a ha => step a (hx a ha)) =
      ForIn'.forIn' y init (fun a ha => step a (hy a ha)) := by
  cases h
  rfl

private noncomputable def runFrom {α γ : Type u} [UpwardEnumerable α] [LawfulUpwardEnumerable α]
    [Rxi.IsAlwaysFinite α] {m : Type u → Type v} [Monad m]
    {P : α → Prop} (start : Option α) (init : γ) (step : (a : α) → P a → γ → m (ForInStep γ))
    (out : ∀ a, (Iter.mk (β := α) (Rxi.Iterator.mk start)).IsPlausibleIndirectOutput a → P a) : m γ := by
  letI : IteratorLoop (Rxi.Iterator α) Id m := finiteRxiLoop
  letI := Iter.instForIn' (α := Rxi.Iterator α) (β := α) (n := m)
  exact ForIn'.forIn' (Iter.mk (β := α) (Rxi.Iterator.mk start)) init (fun a ha => step a (out a ha))

private theorem sameStart {α γ : Type u} [UpwardEnumerable α] [LawfulUpwardEnumerable α]
    [Rxi.IsAlwaysFinite α] {m : Type u → Type v} [Monad m] {P : α → Prop} {s t : Option α}
    (e : s = t) (init : γ) (step : (a : α) → P a → γ → m (ForInStep γ))
    (hs : ∀ a, (Iter.mk (β := α) (Rxi.Iterator.mk s)).IsPlausibleIndirectOutput a → P a)
    (ht : ∀ a, (Iter.mk (β := α) (Rxi.Iterator.mk t)).IsPlausibleIndirectOutput a → P a) :
    runFrom s init step hs = runFrom t init step ht := by cases e; rfl

private theorem memberFromSucc {α : Type u} [LT α] [LE α] [UpwardEnumerable α]
    [LawfulUpwardEnumerable α] [LawfulUpwardEnumerableLT α] [LawfulUpwardEnumerableLE α]
    {r : Roi α} {next a : α} (hs : succ? r.lower = some next) (h : a ∈ next...*) : a ∈ r :=
  UpwardEnumerable.lt_iff.mpr <| UpwardEnumerable.lt_of_lt_of_le
    ⟨0, UpwardEnumerable.succMany?_one.trans hs⟩ (UpwardEnumerable.le_iff.mp h)

private theorem splitAtSuccessor {α γ : Type u} {r : Roi α} [LT α] [LE α] [UpwardEnumerable α]
    [LawfulUpwardEnumerable α] [LawfulUpwardEnumerableLT α] [LawfulUpwardEnumerableLE α]
    [Rxi.IsAlwaysFinite α] {m : Type u → Type v} [Monad m] (init : γ)
    (f : (a : α) → a ∈ r → γ → m (ForInStep γ)) (Q : m γ → Prop)
    (empty : succ? r.lower = none → Q (pure init))
    (step : ∀ next (hs : succ? r.lower = some next),
      Q (ForIn'.forIn' (next...*) init (fun a ha => f a (memberFromSucc hs ha)))) :
    Q (ForIn'.forIn' r init f) := by
  rw [← OmegaChecks.Interface.Equations.Std.Roi.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLTOfMonadOfFiniteIteratorId]
  let membership (a : α) := @Std.Roi.Internal.isPlausibleIndirectOutput_iter_iff α _ _ _ _ r a |>.mp
  change Q (runFrom (succ? r.lower) init f membership)
  obtain ⟨start, eq⟩ : ∃ s, succ? r.lower = s := ⟨_, rfl⟩
  cases start with
  | none =>
    have runEq := sameStart eq init f membership (fun a ha => by
      obtain ⟨k, hk⟩ := Std.Rxi.Iterator.isPlausibleIndirectOutput_iff.mp ha
      cases hk)
    exact runEq.symm ▸ empty eq
  | some next =>
    have atNext := step next eq
    rw [← OmegaChecks.Interface.Equations.Std.Rci.instForIn'InferInstanceMembershipOfLawfulUpwardEnumerableOfLawfulUpwardEnumerableLEOfMonadOfFiniteIteratorId] at atNext
    have runEq := sameStart eq init f membership (fun a ha =>
      memberFromSucc eq (Std.Rci.Internal.isPlausibleIndirectOutput_iter_iff.mp ha))
    exact runEq.symm ▸ atNext

theorem listOfClosed (closed : type_of% @Std.Rci.forIn'_eq_forIn'_toList.{u,v}) :
    type_of% @Std.Roi.forIn'_eq_forIn'_toList.{u,v} := by
  intro α r lt enum lawfulLT finite lawful γ init m monad law f
  letI : LE α := ⟨UpwardEnumerable.LE⟩
  letI : LawfulUpwardEnumerableLE α := ⟨fun _ _ => Iff.rfl⟩
  apply splitAtSuccessor init f (fun v => v = _)
  · intro eq
    have blank : r.toList = [] := Std.Roi.toList_eq_nil_iff.mpr (by rw [eq]; rfl)
    exact (collectTransport blank init f (fun _ => Std.Roi.mem_toList_iff_mem.mp)
      (fun _ ha => (List.not_mem_nil ha).elim)).symm
  · intro next eq
    have align : r.toList = (next...*).toList := Std.Roi.toList_eq_match_rci.trans (by rw [eq])
    exact (closed (r := next...*) (f := fun a h => f a (memberFromSucc eq h))).trans
      (collectTransport align init f (fun _ => Std.Roi.mem_toList_iff_mem.mp)
        (fun _ ha => memberFromSucc eq (Std.Rci.mem_toList_iff_mem.mp ha))).symm

theorem arrayOfClosed (closed : type_of% @Std.Rci.forIn'_eq_forIn'_toArray.{u,v}) :
    type_of% @Std.Roi.forIn'_eq_forIn'_toArray.{u,v} := by
  intro α r lt enum lawfulLT finite lawful γ init m monad law f
  letI : LE α := ⟨UpwardEnumerable.LE⟩
  letI : LawfulUpwardEnumerableLE α := ⟨fun _ _ => Iff.rfl⟩
  apply splitAtSuccessor init f (fun v => v = _)
  · intro eq
    have blank : r.toArray = #[] := Std.Roi.toArray_eq_empty_iff.mpr (by rw [eq]; rfl)
    exact (collectTransport blank init f (fun _ => Std.Roi.mem_toArray_iff_mem.mp)
      (fun _ ha => (Array.not_mem_empty _ ha).elim)).symm
  · intro next eq
    have align : r.toArray = (next...*).toArray := Std.Roi.toArray_eq_match_rci.trans (by rw [eq])
    exact (closed (r := next...*) (f := fun a h => f a (memberFromSucc eq h))).trans
      (collectTransport align init f (fun _ => Std.Roi.mem_toArray_iff_mem.mp)
        (fun _ ha => memberFromSucc eq (Std.Rci.mem_toArray_iff_mem.mp ha))).symm

end RoiFromClosed
end OmegaChecks.InitBoundaries.RangeCongruence
