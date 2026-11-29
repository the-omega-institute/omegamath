module
import all Init.Data.Array.OfFn
import all Init.Data.Vector.OfFn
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


namespace Arrays

/-- Agreement of continuations after a particular monad binds the action. -/
def BindCongruence (m : Type u → Type v) [Monad m] : Prop :=
  ∀ {A B : Type u} (x : m A) (f g : A → m B), (∀ a, f a = g a) → x >>= f = x >>= g

private theorem observeStep [LawfulMonad m] (agree : BindCongruence m)
    {β γ δ : Type u} (act : m α) (push : α → β) (rest : β → m γ) (view : γ → δ) :
    view <$> ((push <$> act) >>= rest) = (act >>= fun a => view <$> rest (push a)) := by
  rw [← bind_pure_comp view, bind_assoc, ← bind_pure_comp push, bind_assoc]
  apply agree
  intro a
  exact (pure_bind _ _).trans (bind_pure_comp _ _)


private theorem consumeStep [LawfulMonad m] (agree : BindCongruence m)
    {β γ : Type u} (act : m α) (push : α → β) (rest : β → m γ) :
    ((push <$> act) >>= rest) = (act >>= fun a => rest (push a)) := by
  rw [← bind_pure_comp, bind_assoc]
  apply agree
  intro a
  exact pure_bind _ _

private abbrev collect (f : Fin n → m α) (xs : Array α) : m (Array α) :=
  Fin.foldlM n (fun as i => as.push <$> f i) xs

private theorem collectStep [LawfulMonad m] (agree : BindCongruence m)
    (f : Fin (n+1) → m α) (xs : Array α) :
    collect f xs = (f 0 >>= fun a => collect (fun i => f i.succ) (xs.push a)) := by
  unfold collect
  rw [Fin.foldlM_succ]
  exact consumeStep agree _ _ _

private theorem collectPrefix [LawfulMonad m] (agree : BindCongruence m)
    (f : Fin n → m α) (xs ys : Array α) :
    collect f (xs ++ ys) = (xs ++ ·) <$> collect f ys := by
  induction n generalizing ys with
  | zero =>
    unfold collect
    rw [Fin.foldlM_zero, map_pure]
  | succ n ih =>
    rw [collectStep agree, show collect f ys = _ from congrFun (Fin.foldlM_succ _) ys, observeStep agree]
    apply agree
    intro a
    exact (congrArg (collect fun i => f i.succ) Array.push_append).trans (ih _ _)

theorem firstOfBindCongruence [LawfulMonad m] (agree : BindCongruence m) (f : Fin (n+1) → m α) :
    Array.ofFnM f = (do
      let a ← f 0
      let as ← Array.ofFnM fun i => f i.succ
      pure (#[a] ++ as)) := by
  change collect f #[] = _
  rw [collectStep agree]
  apply agree
  intro a
  have h := collectPrefix agree (fun i : Fin n => f i.succ) #[a] #[]
  rw [Array.append_empty] at h
  exact h.trans (bind_pure_comp _ _).symm

private theorem collectLast [LawfulMonad m] (agree : BindCongruence m)
    (f : Fin (n+1) → m α) (xs : Array α) :
    collect f xs = (collect (fun i => f i.castSucc) xs >>= fun as => as.push <$> f (Fin.last n)) := by
  induction n generalizing xs with
  | zero =>
    rw [collectStep agree]
    unfold collect
    rw [Fin.foldlM_zero, Fin.foldlM_zero, pure_bind]
    exact bind_pure_comp _ _
  | succ n ih =>
    rw [collectStep agree, collectStep agree, bind_assoc]
    apply agree
    intro a
    exact ih (fun i => f i.succ) (xs.push a)

theorem lastOfBindCongruence [LawfulMonad m] (agree : BindCongruence m) (f : Fin (n+1) → m α) :
    Array.ofFnM f = (do
      let as ← Array.ofFnM fun i => f i.castSucc
      let a ← f (Fin.last n)
      pure (as.push a)) := by
  apply (collectLast agree f #[]).trans
  apply agree
  intro as
  exact (bind_pure_comp _ _).symm

private theorem collectAdd [LawfulMonad m] (agree : BindCongruence m)
    (f : Fin (n+k) → m α) (xs : Array α) :
    collect f xs = (collect (fun i : Fin n => f (i.castLE (Nat.le_add_right n k))) xs >>= fun as =>
      collect (fun i : Fin k => f (i.natAdd n)) as) := by
  induction k generalizing xs with
  | zero =>
    change collect f xs = (collect f xs >>= fun as => Fin.foldlM 0 _ as)
    rw [Fin.foldlM_zero, bind_pure]
  | succ k ih =>
    rw [collectLast agree, ih, bind_assoc]
    apply agree
    intro as
    exact (collectLast agree (fun i : Fin (k+1) => f (i.natAdd n)) as).symm

theorem additionOfBindCongruence [LawfulMonad m] (agree : BindCongruence m) (f : Fin (n+k) → m α) :
    Array.ofFnM f = (do
      let as ← Array.ofFnM fun i : Fin n => f (i.castLE (Nat.le_add_right n k))
      let bs ← Array.ofFnM fun i : Fin k => f (i.natAdd n)
      pure (as ++ bs)) := by
  apply (collectAdd agree f #[]).trans
  apply agree
  intro as
  have h := collectPrefix agree (fun i : Fin k => f (i.natAdd n)) as #[]
  rw [Array.append_empty] at h
  exact h.trans (bind_pure_comp _ _).symm

/-- The list stores the same prefix in reverse order while the array pushes at the end. -/
theorem observeAccumulators [LawfulMonad m] (agree : BindCongruence m) (f : Fin n → m α)
    (xs : Array α) (ys : List α) (h : xs.toList = ys.reverse) :
    Array.toList <$> Fin.foldlM n (fun as i => as.push <$> f i) xs =
      List.reverse <$> Fin.foldlM n (fun bs i => (· :: bs) <$> f i) ys := by
  induction n generalizing xs ys with
  | zero =>
    rw [Fin.foldlM_zero, Fin.foldlM_zero, map_pure, map_pure, h]
  | succ n ih =>
    rw [Fin.foldlM_succ, Fin.foldlM_succ]
    dsimp only
    rw [observeStep agree, observeStep agree]
    apply agree
    intro a
    apply ih
    exact Array.toList_push.trans ((congrArg (· ++ [a]) h).trans List.reverse_cons.symm)

theorem toListOfBindCongruence [LawfulMonad m] (agree : BindCongruence m) (f : Fin n → m α) :
    Array.toList <$> Array.ofFnM f = List.ofFnM f :=
  observeAccumulators agree f #[] [] rfl

/-- Both concrete representations can be recovered through their projections. -/
def FromList : Prop :=
  ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m] {n} (f : Fin n → m α),
    Array.ofFnM f = Array.mk <$> List.ofFnM f

theorem toListEquivalence : (type_of% @Array.toList_ofFnM.{u,v}) ↔ FromList.{u,v} := by
  have cancel {F : Type u → Type v} [Functor F] [LawfulFunctor F] {A B : Type u}
      (pack : A → B) (view : B → A) (v : F A) (h : view ∘ pack = id) :
      view <$> (pack <$> v) = v := by
    rw [← LawfulFunctor.comp_map, h, id_map]
  constructor
  · intro law m α _ _ n f
    exact (cancel Array.toList Array.mk _ rfl).symm.trans (congrArg (Array.mk <$> ·) (law (f := f)))
  · intro law n m α _ _ f
    exact (congrArg (Array.toList <$> ·) (law f)).trans (cancel Array.mk Array.toList _ rfl)

theorem singleton [LawfulMonad m] (f : Fin 1 → m α) :
    Array.ofFnM f = (fun a => #[a]) <$> f 0 := by
  unfold Array.ofFnM
  rw [Fin.foldlM_succ, Fin.foldlM_zero]
  exact bind_pure _

theorem toListSingleton [LawfulMonad m] (f : Fin 1 → m α) :
    Array.toList <$> Array.ofFnM f = List.ofFnM f := by
  rw [singleton, FiniteSequence.singleton, ← LawfulFunctor.comp_map]
  rfl

end Arrays

namespace Vectors

/-- Constructing an array from the list traversal recovers the underlying vector data. -/
def FromList : Prop :=
  ∀ {m : Type u → Type v} {α : Type u} [Monad m] [LawfulMonad m] {n} (f : Fin n → m α),
    Vector.toArray <$> Vector.ofFnM f = Array.mk <$> List.ofFnM f

theorem toListEquivalence : (type_of% @Vector.toList_ofFnM.{u,v}) ↔ FromList.{u,v} := by
  constructor
  · intro h m α mon law n f
    exact (LawfulFunctor.comp_map (f := m) Vector.toList Array.mk _).trans
      (congrArg (Array.mk <$> ·) (h (f := f)))
  · intro h n m α mon law f
    have a := congrArg (Array.toList <$> ·) (h f)
    rw [← LawfulFunctor.comp_map, ← LawfulFunctor.comp_map] at a
    exact a.trans (id_map _)

theorem vectorListOfArray (projection : type_of% @Vector.toArray_ofFnM.{u,v})
    (list : type_of% @Array.toList_ofFnM.{u,v}) : type_of% @Vector.toList_ofFnM.{u,v} := by
  apply toListEquivalence.mpr
  intro m α _ _ n f
  exact (projection (f := f)).trans ((Arrays.toListEquivalence.mp @list) f)

theorem vectorArrayOfList (vector : type_of% @Vector.toList_ofFnM.{u,v})
    (array : type_of% @Array.toList_ofFnM.{u,v}) : type_of% @Vector.toArray_ofFnM.{u,v} := by
  intros
  exact ((toListEquivalence.mp @vector) _).trans ((Arrays.toListEquivalence.mp @array) _).symm

theorem arrayListOfVector (projection : type_of% @Vector.toArray_ofFnM.{u,v})
    (list : type_of% @Vector.toList_ofFnM.{u,v}) : type_of% @Array.toList_ofFnM.{u,v} := by
  apply Arrays.toListEquivalence.mpr
  intro m α _ _ n f
  exact (projection (f := f)).symm.trans ((toListEquivalence.mp @list) f)

end Vectors

def equivalences : List (Lean.Name × Lean.Name × Lean.Name) := [
  (``List.ofFnM_succ, ``FirstAgreement, ``firstEquivalence),
  (``List.ofFnM_succ_last, ``LastAgreement, ``lastEquivalence),
  (``Array.toList_ofFnM, ``Arrays.FromList, ``Arrays.toListEquivalence),
  (``Vector.toList_ofFnM, ``Vectors.FromList, ``Vectors.toListEquivalence)]

end OmegaChecks.InitBoundaries.FiniteSequence
