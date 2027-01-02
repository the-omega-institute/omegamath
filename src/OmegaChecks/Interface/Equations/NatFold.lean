module

public import OmegaChecks.InitPort.Alternatives.NatFold
public import OmegaChecks.InitPort.Alternatives.Fin
import all OmegaChecks.InitPort.Alternatives.Fin
import all OmegaChecks.InitPort.Alternatives.NatFold
import all Init.Data.Nat.Basic
import OmegaChecks.InitInventory.EqualityNormalization

namespace OmegaChecks.Interface.Equations

public theorem Fin.natAdd {m : Nat} (n : Nat) (i : Fin m) :
    OmegaChecks.InitPort.Alternatives.Fin.natAdd n i = _root_.Fin.natAdd n i := by
  cases n with
  | zero => exact Fin.ext (Nat.zero_add i.val).symm
  | succ => rfl

public theorem Fin.foldlTR {α : Sort u} (n : Nat) (f : α → Fin n → α) (init : α) :
    _root_.Fin.foldl n f init = _root_.Fin.foldlTR n f init :=
  congrArg (fun k => @k α n f init) _root_.Fin.foldl_eq_foldlTR

public theorem Nat.recCompiled {motive : Nat → Sort u} (zero : motive 0)
    (step : (n : Nat) → motive n → motive (n + 1)) (n : Nat) :
    OmegaChecks.InitPort.Alternatives.Nat.recCompiled zero step n =
      _root_.Nat.recCompiled zero step n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (step n) ih

public theorem Nat.repeatTR {α : Type u} (f : α → α) (n : Nat) (x : α) :
    OmegaChecks.InitPort.Alternatives.Nat.repeatTR f n x = _root_.Nat.repeatTR f n x :=
  OmegaChecks.InitBoundaries.NaturalBasic.repeatPointwise f n x

public theorem Nat.fold {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (x : α) :
    _root_.Nat.foldTR n f x = _root_.Nat.fold n f x :=
  congrArg (fun k => @k α n f x) _root_.Nat.fold_eq_foldTR.symm

public theorem Nat.any (n : Nat) (f : (i : Nat) → i < n → Bool) :
    _root_.Nat.anyTR n f = _root_.Nat.any n f :=
  congrArg (fun k => k n f) _root_.Nat.any_eq_anyTR.symm

public theorem Nat.all (n : Nat) (f : (i : Nat) → i < n → Bool) :
    _root_.Nat.allTR n f = _root_.Nat.all n f :=
  congrArg (fun k => k n f) _root_.Nat.all_eq_allTR.symm

public theorem Nat.foldRev {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (x : α) :
    Fin.foldr n (fun i => f i.val i.isLt) x = _root_.Nat.foldRev n f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Fin.foldr_succ_last, _root_.Nat.foldRev_succ]
    exact ih (fun i h => f i (Nat.lt_succ_of_lt h)) _

public theorem Nat.foldTR {α : Type u} (n : Nat) (f : (i : Nat) → i < n → α → α) (x : α) :
    OmegaChecks.InitPort.Alternatives.Nat.foldTR n f x = _root_.Nat.foldTR n f x :=
  congrArg (fun k => @k α n f x) _root_.Nat.fold_eq_foldTR

public theorem Nat.anyTR (n : Nat) (f : (i : Nat) → i < n → Bool) :
    OmegaChecks.InitPort.Alternatives.Nat.anyTR n f = _root_.Nat.anyTR n f :=
  congrArg (fun k => @k n f) _root_.Nat.any_eq_anyTR

public theorem Nat.allTR (n : Nat) (f : (i : Nat) → i < n → Bool) :
    OmegaChecks.InitPort.Alternatives.Nat.allTR n f = _root_.Nat.allTR n f :=
  congrArg (fun k => @k n f) _root_.Nat.all_eq_allTR

public theorem Nat.dfoldRev : type_of% @OmegaChecks.InitPort.Alternatives.dfoldRev_eq :=
  @OmegaChecks.InitPort.Alternatives.dfoldRev_eq

private theorem forwardContinuation (n : Nat) {α : (i : Nat) → i ≤ n → Type u} {β : Type v}
    (f : (i : Nat) → (h : i < n) → α i (Nat.le_of_lt h) → α i.succ h)
    (g : α n (Nat.le_refl n) → β) (a : α 0 (Nat.zero_le n)) :
    _root_.Nat.dfoldRev n (α := fun i h => α i h → β) (fun i h rest x => rest (f i h x)) g a =
      g (_root_.Nat.dfold n f a) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [_root_.Nat.dfoldRev_succ, _root_.Nat.dfold_succ]
    exact ih (α := fun i h => α i (Nat.le_succ_of_le h)) (fun i h => f i (Nat.lt_succ_of_lt h)) _ a

public theorem Nat.dfold (n : Nat) {α : (i : Nat) → i ≤ n → Type u}
    (f : (i : Nat) → (h : i < n) → α i (Nat.le_of_lt h) → α i.succ h) (a : α 0 (Nat.zero_le n)) :
    _root_.Nat.dfoldRev n (α := fun i h => α i h → α n (Nat.le_refl n))
      (fun i h rest x => rest (f i h x)) (fun x => x) a = _root_.Nat.dfold n f a :=
  forwardContinuation n f (fun x => x) a

public theorem Nat.decidableBallLTTR (n : Nat) (P : ∀ k, k < n → Prop)
    [inst : ∀ k h, Decidable (P k h)] :
    @_root_.Nat.decidableBallLT n P inst =
      @_root_.Nat.decidableBallLTTR n P inst := Subsingleton.elim ..

public theorem Nat.decidableExistsLTTR {p : Nat → Prop} [inst : DecidablePred p] (n : Nat) :
    @_root_.Nat.decidableExistsLT p inst n =
      @_root_.Nat.decidableExistsLTTR p inst n := Subsingleton.elim ..

public theorem Nat.decidableExistsLT'TR {n : Nat} {p : (m : Nat) → m < n → Prop}
    [inst : ∀ m h, Decidable (p m h)] :
    @_root_.Nat.decidableExistsLT' n p inst =
      @_root_.Nat.decidableExistsLT'TR n p inst := Subsingleton.elim ..

end OmegaChecks.Interface.Equations
