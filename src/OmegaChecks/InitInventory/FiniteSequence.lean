module
public import Init.Data.List.FinRange
import all Init.Data.List.OfFn

/-! The two end decompositions of a finite monadic sequence are equivalent to
agreement with structural recursion from the respective end. Both recursors
preserve the effect order and the original lawful-monad quantifiers. -/

public section

namespace OmegaChecks.InitBoundaries.FiniteSequence
universe u v
variable {m : Type u → Type v} [Monad m] {α : Type u}

def first : (n : Nat) → (Fin n → m α) → m (List α)
  | 0, _ => pure []
  | n + 1, f => do
    let a ← f 0
    let as ← first n (fun i => f i.succ)
    pure (a :: as)

def last : (n : Nat) → (Fin n → m α) → m (List α)
  | 0, _ => pure []
  | n + 1, f => do
    let as ← last n (fun i => f i.castSucc)
    let a ← f (Fin.last n)
    pure (as ++ [a])

def FirstAgreement : Prop :=
  ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m] {n} (f : Fin n → m α),
    List.ofFnM f = first n f

def LastAgreement : Prop :=
  ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m] {n} (f : Fin n → m α),
    List.ofFnM f = last n f

theorem firstEquivalence : (type_of% @List.ofFnM_succ.{u,v}) ↔ FirstAgreement.{u,v} := by
  constructor
  · intro law m α mon lawful n
    induction n with
    | zero => intro f; exact List.ofFnM_zero
    | succ n ih =>
      intro f
      exact (law (f := f)).trans (congrArg
        (fun tail => f 0 >>= fun a => tail >>= fun as => pure (a :: as))
        (ih (fun i => f i.succ)))
  · intro agree m α n mon lawful f
    exact (agree f).trans (congrArg
      (fun tail => f 0 >>= fun a => tail >>= fun as => pure (a :: as))
      (agree (fun i => f i.succ)).symm)

theorem lastEquivalence : (type_of% @List.ofFnM_succ_last.{u,v}) ↔ LastAgreement.{u,v} := by
  constructor
  · intro law m α mon lawful n
    induction n with
    | zero => intro f; exact List.ofFnM_zero
    | succ n ih =>
      intro f
      exact (law (f := f)).trans (congrArg
        (fun initial => initial >>= fun as => f (Fin.last n) >>= fun a => pure (as ++ [a]))
        (ih (fun i => f i.castSucc)))
  · intro agree m α n mon lawful f
    exact (agree f).trans (congrArg
      (fun initial => initial >>= fun as => f (Fin.last n) >>= fun a => pure (as ++ [a]))
      (agree (fun i => f i.castSucc)).symm)

/-- Concatenation of two schedules evaluated by the same structural recursion. -/
def LastAppend : Prop :=
  ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m] {n k} (f : Fin (n + k) → m α),
    last (n + k) f = (do
      let as ← last n fun i => f (i.castLE (Nat.le_add_right n k))
      let bs ← last k fun i => f (i.natAdd n)
      pure (as ++ bs))

theorem additionEquivalence (h : LastAgreement.{u,v}) :
    (type_of% @List.ofFnM_add.{u,v}) ↔ LastAppend.{u,v} := by
  constructor
  · intro law m α _ _ n k f
    let l := fun i : Fin n => f (i.castLE (Nat.le_add_right n k))
    let r := fun i : Fin k => f (i.natAdd n)
    exact (h f).symm.trans <| (law (f := f)).trans <|
      (congrArg (fun x => x >>= fun as => List.ofFnM r >>= fun bs => pure (as ++ bs)) (h l)).trans
      (congrArg (fun x => last n l >>= fun as => x >>= fun bs => pure (as ++ bs)) (h r))
  · intro law k α n m _ _ f
    let l := fun i : Fin n => f (i.castLE (Nat.le_add_right n k))
    let r := fun i : Fin k => f (i.natAdd n)
    exact (h f).trans <| (law f).trans <|
      (congrArg (fun x => x >>= fun as => last k r >>= fun bs => pure (as ++ bs)) (h l).symm).trans
      (congrArg (fun x => List.ofFnM l >>= fun as => x >>= fun bs => pure (as ++ bs)) (h r).symm)

/-- A single action is mapped directly to its singleton list for every lawful monad. -/
theorem singleton [LawfulMonad m] (f : Fin 1 → m α) :
    List.ofFnM f = (fun x => [x]) <$> f 0 := by
  unfold List.ofFnM
  rw [Fin.foldlM_succ, Fin.foldlM_zero]
  change List.reverse <$> (((fun x => [x]) <$> f 0) >>= pure) = _
  rw [bind_pure, ← LawfulFunctor.comp_map]
  rfl

theorem lastAtZero [LawfulMonad m] (f : Fin 1 → m α) :
    List.ofFnM f = (do
      let as ← List.ofFnM fun i : Fin 0 => f i.castSucc
      let a ← f (Fin.last 0)
      pure (as ++ [a])) := by
  rw [singleton, List.ofFnM_zero, pure_bind]
  exact (bind_pure_comp _ _).symm

end OmegaChecks.InitBoundaries.FiniteSequence
