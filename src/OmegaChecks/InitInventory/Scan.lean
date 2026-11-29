module
public import Init.Data.List.Scan.Lemmas
import all Init.Data.List.Scan.Basic
public import OmegaChecks.InitPort.StrictReplay

/-! Monadic scan equations at an arbitrary first effect. -/

public section
namespace OmegaChecks.InitBoundaries.Scan

universe u v w

private def step [Monad m] (f : β → α → m β) (first : m β) (s : β) (x : Option α) : m β :=
  match x with
  | some a => f s a
  | none => first

/-- A right scan that starts with an arbitrary effect must transport the old state
through the remaining computation and append it to the returned states. -/
def InitialEffect : Prop := ∀ {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β : Type u} (f : β → α → m β) (xs : List α) (old : β) (first : m β),
    (first >>= fun s => (private_decl% List.scanAuxM.go) f xs s [old]) =
      (first >>= fun s => (private_decl% List.scanAuxM.go) f xs s [] >>= fun ys => pure (ys ++ [old]))

theorem ofConcat (rule : type_of% @List.scanrM_concat.{u,v,w}) : InitialEffect.{u,v,w} := by
  intro m _ _ α β f xs old first
  let run := step f first
  let rest := (xs.map some).reverse
  have eq := rule (f := flip run) (init := old) (xs := rest) (x := none)
  unfold List.scanrM List.scanAuxM at eq
  rw [List.reverse_append, List.reverse_reverse (xs.map some)] at eq
  change (first >>= fun s => List.scanAuxM.go run (xs.map some) s [old]) =
    (first >>= fun s => List.scanAuxM.go run (xs.map some) s [] >>= fun ys => pure (ys ++ [old])) at eq
  have eraseTag (ys : List α) : List.scanAuxM.go run (ys.map some) = List.scanAuxM.go f ys := by
    induction ys with
    | nil => rfl
    | cons a ys ih =>
      change (fun s acc => f s a >>= fun b => List.scanAuxM.go run (ys.map some) b (s :: acc)) = _
      rw [ih]
      rfl
  rw [eraseTag] at eq
  exact eq

theorem concatOfInitial (initial : InitialEffect.{u,v,w}) : type_of% @List.scanrM_concat.{u,v,w} := by
  intro m α β old xs x _ _ f
  unfold List.scanrM List.scanAuxM
  rw [List.reverse_append]
  exact initial (flip f) xs.reverse old (f x old)

theorem concatIff : (type_of% @List.scanrM_concat.{u,v,w}) ↔ InitialEffect.{u,v,w} :=
  ⟨ofConcat, concatOfInitial⟩

/-- Inserting a double reversal in the output of a scan has the same original
type strength in either orientation of the input list. -/
theorem reverseOfConversion (law : type_of% @List.scanrM_eq_scanlM_reverse.{u,v,w}) :
    type_of% @List.scanrM_reverse.{u,v,w} := by
  intro m α β old xs _ _ f
  exact (law (f := f) (init := old) (as := xs.reverse)).trans
    (congrArg (fun ys => List.reverse <$> List.scanlM (flip f) old ys) (List.reverse_reverse xs))

theorem conversionOfReverse (law : type_of% @List.scanrM_reverse.{u,v,w}) :
    type_of% @List.scanrM_eq_scanlM_reverse.{u,v,w} := by
  intro m α β old xs _ _ f
  exact (congrArg (List.scanrM f old) (List.reverse_reverse xs)).symm.trans (law (as := xs.reverse))

theorem reverseIff : (type_of% @List.scanrM_reverse.{u,v,w}) ↔
    (type_of% @List.scanrM_eq_scanlM_reverse.{u,v,w}) := ⟨conversionOfReverse, reverseOfConversion⟩

/-- One input produces a list with two known constructors, on which reversal cancels
definitionally even inside the mapped function. -/
theorem singletonConversion {m : Type u → Type v} [Monad m] [LawfulMonad m]
    {α : Type w} {β : Type u} (f : α → β → m β) (old : β) (a : α) :
    List.scanrM f old [a] = List.reverse <$> List.scanlM (flip f) old [a] := by
  change (f a old >>= fun b => pure [b, old]) =
    List.reverse <$> (List.reverse <$> (f a old >>= fun b => pure [b, old]))
  rw [bind_pure_comp, Functor.map_map, Functor.map_map]
  rfl

/-- Tagging two inputs separately lets the second effect depend on the result of
an arbitrary first effect. -/
theorem twoEffectsOfConversion (law : type_of% @List.scanrM_eq_scanlM_reverse.{u,v,0})
    {m : Type u → Type v} [Monad m] [LawfulMonad m] {β : Type u}
    (old : β) (first : m β) (next : β → m β) :
    let action := first >>= fun a => next a >>= fun b => pure [b, a, old]
    action = List.reverse <$> (List.reverse <$> action) := by
  let step : Bool → β → m β := fun flag last => if flag then next last else first
  exact law (init := old) (f := step) (as := [true, false])

/-- Pointwise equality of the continuations suffices when a fixed action is bound. -/
def BindCongr (m : Type u → Type v) [Monad m] : Prop :=
  ∀ {A B : Type u} (x : m A) (k l : A → m B), (∀ a, k a = l a) → (x >>= k) = (x >>= l)

theorem exceptBindCongr (ε : Type u) : BindCongr (Except ε) := by
  intro A B action k l h
  cases action with
  | ok x => exact h x
  | error => rfl

theorem optionBindCongr : BindCongr Option.{u} := by
  intro A B action k l h
  cases action with
  | some x => exact h x
  | none => rfl

section
variable {m : Type u → Type v} [Monad m] [LawfulMonad m] (bindCongr : BindCongr m)

include bindCongr

private theorem appendStates {α : Type w} {β : Type u} (f : β → α → m β) (xs : List α) (b : β)
    (acc tail : List β) :
    List.scanAuxM.go f xs b (acc ++ tail) = (List.scanAuxM.go f xs b acc >>= fun ys => pure (ys ++ tail)) := by
  induction xs generalizing b acc with
  | nil => exact (pure_bind (m := m) (b :: acc) (fun ys => pure (ys ++ tail))).symm
  | cons a xs ih =>
    change (f b a >>= fun b' => List.scanAuxM.go f xs b' (b :: (acc ++ tail))) =
      ((f b a >>= fun b' => List.scanAuxM.go f xs b' (b :: acc)) >>= _)
    rw [bind_assoc]
    exact bindCongr _ _ _ fun b' => ih b' (b :: acc)

theorem concatOfBindCongr {α : Type w} {β : Type u} {init : β} {xs : List α} {x : α} (f : α → β → m β) :
    List.scanrM f init (xs ++ [x]) =
      (f x init >>= fun s => List.scanrM f s xs >>= fun ys => pure (ys ++ [init])) := by
  unfold List.scanrM List.scanAuxM
  rw [List.reverse_append]
  exact bindCongr _ _ _ fun s => appendStates bindCongr (flip f) xs.reverse s [] [init]

theorem consOfBindCongr {α : Type u} {β : Type w} {init : α} {x : β} {xs : List β} (f : α → β → m α) :
    List.scanlM f init (x :: xs) =
      (f init x >>= fun s => List.scanlM f s xs >>= fun ys => pure (init :: ys)) := by
  unfold List.scanlM List.scanAuxM
  rw [← bind_pure_comp, List.scanAuxM.go, bind_assoc]
  apply bindCongr
  intro s
  rw [show List.scanAuxM.go f xs s [init] = _ from appendStates bindCongr f xs s [] [init],
    ← bind_pure_comp, bind_assoc, bind_assoc]
  apply bindCongr
  intro ys
  rw [pure_bind, pure_bind, List.reverse_append]
  rfl

theorem conversionOfBindCongr {α : Type w} {β : Type u} {init : β} {xs : List α} (f : α → β → m β) :
    List.scanrM f init xs = List.reverse <$> (List.scanlM (flip f) init xs.reverse) := by
  unfold List.scanrM List.scanlM
  rw [Functor.map_map, ← bind_pure_comp]
  exact (bind_pure _).symm.trans (bindCongr _ _ _ fun ys => congrArg pure (List.reverse_reverse ys).symm)

end

/-- A whole-function involution of list reversal suffices for any lawful monad,
even when its map cannot use pointwise congruence. -/
theorem conversionOfInvolution
    (inverse : ∀ {β : Type u}, (fun xs : List β => xs.reverse.reverse) = id) :
    type_of% @List.scanrM_eq_scanlM_reverse.{u,v,w} := by
  intro m α β old xs _ _ f
  unfold List.scanrM List.scanlM
  rw [Functor.map_map, inverse]
  exact (id_map _).symm

open Lean InitKernelPort OmegaChecks.InitPort

public def replay (source strictEnv : Environment) : IO Unit := do
  let roots := #[``concatIff, ``reverseIff, ``conversionOfInvolution,
    ``singletonConversion, ``twoEffectsOfConversion, ``consOfBindCongr, ``concatOfBindCongr, ``conversionOfBindCongr, ``exceptBindCongr, ``optionBindCongr]
  let mut kernel := strictEnv.toKernelEnv
  for root in roots do kernel ← restoreEvidence source kernel root
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.Scan
