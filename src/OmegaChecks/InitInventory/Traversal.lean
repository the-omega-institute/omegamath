module
public import Lean
import Lean.Replay
import all Lean.Util.CollectAxioms
import all Init.Data.Iterators.Basic
import all Init.Data.Array.Basic
import Init.Data.Array.Monadic
import all Init.Data.Nat.Bitwise.Basic
import all Init.Data.List.Control
import all Init.Data.List.ToArray
import Init.Data.Array.Lemmas
import Init.Data.Vector.Lemmas
import all Init.Data.Array.MapIdx
import all Init.Data.List.MapIdx
import all Init.Data.Iterators.Consumers.Monadic.Loop
import all Init.Prelude
import all Init.Data.List.Monadic
import Init.Data.Option.Monadic
public import OmegaChecks.InitPort.StrictReplay
public import OmegaChecks.InitInventory.Extensionality

public section

open Lean
namespace OmegaChecks.InitBoundaries
universe u v w z

namespace MonadicTraversal

private def action {T : Type w} (k : T → T) (b : Option T) (flag : Bool) : ReaderM T (Option T) :=
  match flag with
  | false => fun x => some x
  | true => fun _ => b.map k

private theorem agree {T : Type w} {f g : T → T} (h : ∀ x, f x = g x)
    (b : Option T) (flag : Bool) : action f b flag = action g b flag := by
  cases flag with
  | false => rfl
  | true =>
    cases b with
    | none => rfl
    | some x => exact congrArg (fun y (_ : T) => some y) (h x)

private def extract {T : Type w} (r : ReaderM T (Option T)) (x : T) : T := (r x).getD x

private abbrev marked := { _b : Bool // True }

private def forward : List marked := [⟨false, trivial⟩, ⟨true, trivial⟩]
private def backward : List marked := [⟨true, trivial⟩, ⟨false, trivial⟩]

private theorem lawful (T : Type w) : LawfulMonad (ReaderM T) where
  id_map := by intros; rfl
  comp_map := by intros; rfl
  seq_pure := by intros; rfl
  seq_assoc := by intros; rfl
  map_pure := by intros; rfl
  map_const := by intros; rfl
  seqLeft_eq := by intros; rfl
  seqRight_eq := by intros; rfl
  pure_seq := by intros; rfl
  bind_pure_comp := by intros; rfl
  bind_map := by intros; rfl
  pure_bind := by intros; rfl
  bind_assoc := by intros; rfl

/-- A two-element left fold observes the callback on every reader input. -/
public theorem fromListFoldl (law : type_of% @List.foldlM_subtype.{max 1 u v,max 1 u v,0}) :
    type_of% @funext.{u,v} := by
  apply funextFromEndomorphisms
  intro T f g h
  have eq := @law (ReaderM T) Bool (Option T) _ _ forward
    (fun b a => action f b a.val) (action g) none (fun b a _ => agree h b a)
  exact congrArg extract eq

public theorem fromListFoldr (law : type_of% @List.foldrM_subtype.{max 1 u v,max 1 u v,0}) :
    type_of% @funext.{u,v} := by
  apply funextFromEndomorphisms
  intro T f g h
  have eq := @law (ReaderM T) Bool (Option T) _ (lawful T) _ backward
    (fun a b => action f b a.val) (fun a b => action g b a) none (fun a _ b => agree h b a)
  exact congrArg extract eq

open Lean in
run_cmd
  for n in [``fromListFoldl, ``fromListFoldr] do
    unless (← collectAxioms n).isEmpty do throwError "monadic traversal witness {n} uses axioms"

/-- A full array left fold on marked inputs recovers the list fold rule. -/
public theorem fromArrayFoldl (rule : type_of% @Array.foldlM_subtype.{max 1 u v,max 1 u v,0}) :
    type_of% @funext.{u,v} := by
  apply fromListFoldl
  intro m α β mon p xs f g x agree
  have eq := @rule m α β xs.length mon p xs.toArray f g x agree rfl
  change xs.toArray.foldlM f x = xs.toArray.unattach.foldlM g x 0 xs.toArray.size at eq
  rw [← Array.foldlM_toList (xs := xs.toArray)] at eq
  rw [← Array.size_unattach (xs := xs.toArray), ← Array.foldlM_toList, Array.toList_unattach] at eq
  exact eq

/-- A full array right fold on marked inputs recovers the list fold rule. -/
public theorem fromArrayFoldr (rule : type_of% @Array.foldrM_subtype.{max 1 u v,max 1 u v,0}) :
    type_of% @funext.{u,v} := by
  apply fromListFoldr
  intro m α β mon laws p xs f g x agree
  have eq := @rule m α β xs.length mon laws p xs.toArray f g x agree rfl
  change xs.toArray.foldrM f x = xs.toArray.unattach.foldrM g x xs.toArray.size 0 at eq
  rw [← Array.foldrM_toList (xs := xs.toArray)] at eq
  rw [← Array.size_unattach (xs := xs.toArray), ← Array.foldrM_toList, Array.toList_unattach] at eq
  exact eq

namespace IndexedMap

/-- Two successive effects, with the conversion to an array performed after the list traversal. -/
def PairConversion := ∀ {m : Type u → Type v} [Monad m] [LawfulMonad m] {β : Type u} (x y : m β),
  (x >>= fun a => y >>= fun b => pure #[a, b]) =
    List.toArray <$> (x >>= fun a => y >>= fun b => pure [a, b])

/-- For one action the conversion follows from composition of functor maps. -/
theorem singleton [Monad m] [LawfulMonad m] (x : m β) :
    (x >>= fun a => pure #[a]) = List.toArray <$> (x >>= fun a => pure [a]) := by
  rw [bind_pure_comp, bind_pure_comp, ← LawfulFunctor.comp_map]
  rfl

private def pick {m : Type u → Type v} {β : Type u} (x y : m β) : Bool → m β
  | false => x
  | true => y

theorem fromList (rule : type_of% @List.mapIdxM_toArray.{u,v,0}) : PairConversion.{u,v} := by
  intro m mon law β x y
  exact rule (l := [false, true]) (f := fun _ b => pick x y b)

private theorem arrayAfterList [Monad m] [LawfulMonad m] (x : m (Array β)) :
    List.toArray <$> (Array.toList <$> x) = x := by
  rw [← LawfulFunctor.comp_map]
  exact id_map x

theorem fromArray (rule : type_of% @Array.toList_mapIdxM.{u,v,0}) : PairConversion.{u,v} := by
  intro m mon law β x y
  have eq := rule (xs := #[false, true]) (f := fun _ b => pick x y b)
  exact (arrayAfterList _).symm.trans (congrArg (List.toArray <$> ·) eq)

/-- The bounded callbacks specialize to the same two effects at indices zero and one. -/
example (rule : type_of% @List.mapFinIdxM_toArray.{u,v,0}) : PairConversion.{u,v} := by
  intro m mon law β x y
  exact rule (l := [false, true]) (f := fun _ b _ => pick x y b)

example (rule : type_of% @Array.toList_mapFinIdxM.{u,v,0}) : PairConversion.{u,v} := by
  intro m mon law β x y
  have eq := rule (xs := #[false, true]) (f := fun _ b _ => pick x y b)
  exact (arrayAfterList _).symm.trans (congrArg (List.toArray <$> ·) eq)

end IndexedMap

namespace SingletonAll

private def direct {m : Type → Type} [Monad m] (test : m Bool) : m Bool := do
  match ← test with
  | true => pure true
  | false => pure false

private def negatedAny {m : Type → Type} [Monad m] (test : m Bool) : m Bool := do
  let failed : m Bool := do return !(← test)
  let anyFailed : m Bool := do if (← failed) then pure true else pure false
  return !(← anyFailed)

/-- The two one-element tests with an arbitrary effectful Boolean predicate. -/
def Singleton := ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (test : m Bool),
  direct test = negatedAny test

private abbrev readBool : ReaderM Bool Bool := read

/-- The list branches on the input. The array searches for a failed predicate
and negates the result. -/
def ReaderEquality : Prop := direct readBool = negatedAny readBool

private theorem pointwise (b : Bool) : direct readBool b = negatedAny readBool b := by cases b <;> rfl

theorem onReader (h : Singleton) : ReaderEquality := @h (ReaderM Bool) _ (lawful Bool) readBool

/-- Negating the Boolean reader before and after its constructor split. -/
def ListReaderEquality : Prop :=
  direct readBool = ((! ·) <$> direct ((! ·) <$> readBool) : ReaderM Bool Bool)

private theorem listPointwise (b : Bool) :
    direct readBool b = !direct ((! ·) <$> readBool) b := by cases b <;> rfl

theorem ofListNegation (rule : type_of% @List.allM_eq_not_anyM_not.{0,0}) : ListReaderEquality := by
  letI := lawful Bool
  with_unfolding_all exact rule (m := ReaderM Bool) (p := fun _ : Unit => readBool) (as := [()])

example (rule : type_of% @Array.allM_toList.{0,0}) : Singleton := by
  intro m mon law test
  with_unfolding_all exact rule (as := #[()]) (p := fun _ => test)

example (rule : type_of% @List.allM_toArray.{0,0}) : Singleton := by
  intro m mon law test
  with_unfolding_all exact (rule (l := [()]) (p := fun _ => test)).symm

example (rule : type_of% @List.allM_toArray'.{0,0}) : Singleton := by
  intro m mon law test
  with_unfolding_all exact (rule (l := [()]) (p := fun _ => test) rfl).symm

run_cmd
  let env ← getEnv
  for name in [``ReaderEquality, ``ListReaderEquality] do
    let some (.defnInfo law) := env.find? name | throwError "missing reader equation {name}"
    let some (_, left, right) := law.value.eq? | throwError "expected a reader equation"
    if Kernel.isDefEqGuarded env {} left right then
      throwError "the two singleton allM readers in {name} are definitionally equal"
  for name in [``pointwise, ``onReader, ``listPointwise, ``ofListNegation] do
    unless (← collectAxioms name).isEmpty do throwError "singleton allM witness {name} uses axioms"

end SingletonAll

namespace SingletonSearch

/- The forward monadic search correspondences are open. Each public law specializes to
one of these reader equations. Constructor cases establish pointwise agreement. -/
private abbrev Acc (α : Type) := Option (Option α) × Unit

private def finish {m : Type → Type} [Monad m] {α : Type} (step : m (ForInStep (Acc α))) : m (Option α) := do
  let result ← (step >>= fun | .done x => pure x | .yield x => pure x)
  match result.1 with
  | some x => pure x
  | none => pure none

private def boolStep {m : Type → Type} [Monad m] (test : m Bool) : m (ForInStep (Acc Unit)) := do
  if (← test) then return .done (some (some ()), ())
  else return .yield (none, ())

/-- The pinned wildcard matcher tests bit `x.ctorIdx` of the mask `2`. Specializing
the first argument of bitwise and to `1` eliminates its termination proof. -/
private def wildcardGuard (x : Option Bool) : Prop :=
  let n := Nat.shiftRight 2 x.ctorIdx
  let masked := if _h : n = 0 then 0
    else if _h : decide (n % 2 = 1) = true then 1 else 0
  masked ≠ 1

set_option smartUnfolding false
attribute [local semireducible] Nat.bitwise
example : wildcardGuard = (fun x => Nat.hasNotBit 2 x.ctorIdx) := by
  delta Nat.hasNotBit Nat.land Nat.bitwise Nat.bitwise._unary wildcardGuard
  rfl

private noncomputable def optionStep {m : Type → Type} [Monad m] (test : m (Option Bool)) : m (ForInStep (Acc Bool)) := do
  let result ← test
  let motive (x : Option Bool) :=
    (wildcardGuard x → m (ForInStep (Acc Bool))) → m (ForInStep (Acc Bool))
  Option.rec (motive := motive) (fun tail => tail Nat.zero_ne_one)
    (fun b _ => pure (.done (some (some b), ()))) result
    (fun _ => pure (.yield (none, ())))

private def boolResult {m : Type → Type} [Monad m] (test : m Bool) : m (Option Unit) := do
  match (← test) with | true => pure (some ()) | false => pure none

private def optionResult {m : Type → Type} [Monad m] (test : m (Option Bool)) : m (Option Bool) := do
  match (← test) with
  | some b => return some b
  | none => return none

private abbrev readBool : ReaderM Bool Bool := read
private abbrev readOption : ReaderM (Option Bool) (Option Bool) := read
/-- The two singleton Boolean searches as complete reader functions. -/
def BoolFusion : Prop := finish (boolStep readBool) = boolResult readBool
/-- The two singleton option searches as complete reader functions. -/
def OptionFusion : Prop := finish (optionStep readOption) = optionResult readOption

private def taggedPredicate : ReaderM Bool (Option Unit) := do
  let tagged ← (do return if (← readBool) then some () else none)
  match tagged with
  | some a => return some a
  | none => return none

/-- On a singleton, the conversion equates the direct Boolean branch with an
option branch on the tagged result of that same predicate. -/
def PredicateFusion : Prop := boolResult readBool = taggedPredicate

example (b : Bool) : boolResult readBool b = taggedPredicate b := by cases b <;> rfl

theorem predicateOfList (rule : type_of% @List.findM?_eq_findSomeM?.{0}) : PredicateFusion := by
  letI := lawful Bool
  with_unfolding_all exact rule (m := ReaderM Bool) (p := fun _ : Unit => readBool) (as := [()])

def BoolSingleton := ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (p : m Bool),
  finish (boolStep p) = boolResult p
def OptionSingleton := ∀ {m : Type → Type} [Monad m] [LawfulMonad m] (p : m (Option Bool)),
  finish (optionStep p) = optionResult p

theorem boolOfSingleton (h : BoolSingleton) : BoolFusion :=
  @h (ReaderM Bool) _ (lawful Bool) readBool
theorem optionOfSingleton (h : OptionSingleton) : OptionFusion :=
  @h (ReaderM (Option Bool)) _ (lawful _) readOption

example (h : type_of% @List.findM?_toArray.{0}) : BoolSingleton := by
  intro m mon laws p
  exact @h m Unit mon laws (fun _ => p) [()]

example (h : type_of% @List.findSomeM?_toArray.{0,0,0}) : OptionSingleton := by
  intro m mon laws p
  exact @h m Unit Bool mon laws (fun _ => p) [()]

example (h : type_of% @Array.findM?_toList.{0}) : BoolSingleton := by
  intro m mon laws p
  exact (@h m Unit mon laws (fun _ => p) #[()]).symm

example (h : type_of% @Array.findSomeM?_toList.{0,0,0}) : OptionSingleton := by
  intro m mon laws p
  exact (@h m Unit Bool mon laws (fun _ => p) #[()]).symm

example (b : Bool) : finish (boolStep readBool) b = boolResult readBool b := by cases b <;> rfl
example (v : Option Bool) : finish (optionStep readOption) v = optionResult readOption v := by cases v <;> rfl

run_cmd
  let env ← getEnv
  for name in [``BoolFusion, ``OptionFusion, ``PredicateFusion] do
    let some (.defnInfo law) := env.find? name | throwError "missing singleton search law {name}"
    let some (_, left, right) := law.value.eq? | throwError "expected an equality in {name}"
    if Kernel.isDefEqGuarded env {} left right then
      throwError "the two readers in {name} are now definitionally equal"
  for witness in [``boolOfSingleton, ``optionOfSingleton, ``predicateOfList] do
    unless (← collectAxioms witness).isEmpty do throwError "singleton search witness {witness} uses axioms"

end SingletonSearch

namespace VectorSearch

/-- Every array has a vector of its own size with that array as its projection. -/
private theorem acrossSizes {α : Type u} (P : Array α → Prop) :
    (∀ {n} (v : Vector α n), P v.toArray) ↔ ∀ a, P a :=
  ⟨fun h a => h a.toVector, fun h {_} v => h v.toArray⟩

abbrev ArrayAll := type_of% @Array.allM_toList.{u,v}
abbrev ArrayFind := type_of% @Array.findM?_toList.{0}
abbrev ArrayFindSome := type_of% @Array.findSomeM?_toList.{u,v,w}

/-- The vector predicate search has the same universe restrictions as the array law. -/
theorem allIff : (type_of% @Vector.allM_toList.{u,v}) ↔ ArrayAll.{u,v} := by
  constructor
  · intro h m α mon laws p xs
    exact (acrossSizes (fun a : Array α => a.toList.allM p = a.allM p)).mp (fun v => h (xs := v)) xs
  · intro h m α n mon laws p xs
    exact h (as := xs.toArray)

/-- The Boolean-valued vector search restricts the array law to `Type → Type`. -/
theorem findIff : (type_of% @Vector.findM?_toList) ↔ ArrayFind := by
  constructor
  · intro h m α mon laws p xs
    exact (acrossSizes (fun a : Array α => a.toList.findM? p = a.findM? p)).mp (fun v => h (xs := v)) xs
  · intro h m α n mon laws p xs
    exact h (xs := xs.toArray)

theorem findSomeIff : (type_of% @Vector.findSomeM?_toList.{u,v,w}) ↔ ArrayFindSome.{u,v,w} := by
  constructor
  · intro h m α β mon laws f xs
    exact (acrossSizes (fun a : Array α => a.toList.findSomeM? f = a.findSomeM? f)).mp (fun v => h (xs := v)) xs
  · intro h m α β n mon laws f xs
    exact h (xs := xs.toArray)

run_cmd
  unless (← collectAxioms ``acrossSizes).isEmpty do
    throwError "the vector projection equivalence depends on axioms"

end VectorSearch

namespace ReverseSearch

abbrev PredicateList := type_of% @List.findM?_eq_findSomeM?.{w}
abbrev ForwardOptionList := type_of% @List.findSomeM?_toArray.{u,v,w}
abbrev ReverseBoolList := type_of% @List.findRevM?_toArray.{w}
abbrev ForwardBoolList := type_of% @List.findM?_toArray.{w}

/-- Boolean search on a reversed array is equivalent to tagging the predicate's
result as an option in list search. Reversal reaches every input list. -/
theorem predicateIff : ReverseBoolList.{w} ↔ PredicateList.{w} := by
  constructor
  · intro reverse m α mon laws p xs
    let tag (a : α) : m (Option α) := do return if ← p a then some a else none
    have search := (reverse p xs.reverse).symm.trans (List.findSomeRevM?_toArray tag xs.reverse)
    exact (congrArg (fun l => List.findM? p l) (List.reverse_reverse xs)).symm.trans
      (search.trans (congrArg (fun l => List.findSomeM? tag l) (List.reverse_reverse xs)))
  · intro conversion m α mon laws p xs
    exact (List.findSomeRevM?_toArray (fun a => do return if ← p a then some a else none) xs).trans
      conversion.symm

private theorem arrayIff {α : Type u} {γ : Sort v} (backward forward : Array α → γ)
    (onList : List α → γ) (conversion : ∀ xs : List α, backward xs.toArray = onList xs.reverse) :
    (∀ arr, backward arr = forward arr.reverse) ↔ ∀ xs : List α, forward xs.toArray = onList xs := by
  constructor
  · intro backwardRule xs
    have search := (backwardRule xs.reverse.toArray).symm.trans (conversion xs.reverse)
    have arrayEq := (List.reverse_toArray (l := xs.reverse)).trans (congrArg List.toArray (List.reverse_reverse xs))
    exact (congrArg forward arrayEq).symm.trans (search.trans (congrArg onList (List.reverse_reverse xs)))
  · intro forwardRule arr
    cases arr with
    | mk xs =>
      exact (conversion xs).trans ((forwardRule xs.reverse).symm.trans
        (congrArg forward (List.reverse_toArray (l := xs)).symm))

/-- The option-valued array reversal law requires exactly the forward
array-to-list conversion. The reverse array-to-list conversion is already ported. -/
theorem optionIff : (type_of% @Array.findSomeRevM?_eq_findSomeM?_reverse.{u,v,w}) ↔
    ForwardOptionList.{u,v,w} := by
  constructor
  · intro reverse m α β mon laws f xs
    exact (arrayIff (Array.findSomeRevM? f) (Array.findSomeM? f) (List.findSomeM? f)
      (List.findSomeRevM?_toArray f)).mp (fun _ => reverse) xs
  · intro forward m α β mon laws f xs
    exact (arrayIff (Array.findSomeRevM? f) (Array.findSomeM? f) (List.findSomeM? f)
      (List.findSomeRevM?_toArray f)).mpr (forward f) xs

/-- Given the reverse Boolean conversion, the array reversal law requires
exactly the forward Boolean conversion. -/
theorem boolIff (backward : ReverseBoolList.{w}) :
    (type_of% @Array.findRevM?_eq_findM?_reverse.{w}) ↔ ForwardBoolList.{w} := by
  constructor
  · intro reverse m α mon laws f xs
    exact (arrayIff (Array.findRevM? f) (Array.findM? f) (List.findM? f)
      (backward f)).mp (fun _ => reverse) xs
  · intro forward m α mon laws f xs
    exact (arrayIff (Array.findRevM? f) (Array.findM? f) (List.findM? f)
      (backward f)).mpr (forward f) xs

abbrev BoolForwardOfBackward := ReverseBoolList.{w} → ForwardBoolList.{w}

theorem boolOfArray (reverse : type_of% @Array.findRevM?_eq_findM?_reverse.{w}) :
    BoolForwardOfBackward.{w} := fun backward => (boolIff backward).mp reverse

namespace RetainedResult

/-- The bounded strict traversal reconstructs a successful option from its payload. -/
def rebuild {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α → m (Option β)) (xs : Array α) : (i : Nat) → i ≤ xs.size → m (Option β) :=
  Nat.rec (motive := fun i => i ≤ xs.size → _) (fun _ => pure none)
    (fun i prev hi => f xs[i] >>= fun r => Option.casesOn r (prev (Nat.le_of_lt hi)) (fun b => pure (some b)))

def search {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m]
    (f : α → m (Option β)) (xs : Array α) : m (Option β) :=
  rebuild f xs xs.size (Nat.le_refl _)

/-- Returning a successful input or rebuilding it agrees inside an arbitrary bind. -/
def Branches (m : Type v → Type w) [Monad m] :=
  ∀ {β : Type v} (act rest : m (Option β)),
    (act >>= fun r => Option.casesOn r rest (fun b => pure (some b))) =
    (act >>= fun r => Option.casesOn r rest (fun _ => pure r))

theorem sufficient {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (branches : Branches m)
    (f : α → m (Option β)) (as : Array α) :
    search f as = (private_decl% @Array.findSomeRevM?.find) f as as.size (Nat.le_refl _) := by
  have loop (i : Nat) (h : i ≤ as.size) : rebuild f as i h = Array.findSomeRevM?.find f as i h := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Array.findSomeRevM?.find.eq_2]
      unfold Array.findSomeRevM?.find.match_1
      exact (branches _ _).trans (congrArg
        (fun rest => f as[i] >>= fun r => Option.casesOn r rest (fun _ => pure r))
        (ih (Nat.le_of_lt h)))
  exact loop _ _

/-- The original loop equation and the published list comparison already impose
this law on a singleton with an arbitrary action. -/
theorem necessary (loop : type_of% (private_decl% @Array.findSomeRevM?.eq_1.{u,v,w}))
    {β : Type v} {m : Type v → Type w} [Monad m] [LawfulMonad m] (action : m (Option β)) :
    (action >>= fun r => Option.casesOn r (pure none) (fun b => pure (some b))) =
    (action >>= fun r => Option.casesOn r (pure none) (fun _ => pure r)) := by
  let f := fun (_ : PUnit.{u+1}) => action
  have onList : List.findSomeM? f [PUnit.unit].reverse =
      (action >>= fun r => Option.casesOn r (pure none) (fun b => pure (some b))) := by
    rw [List.reverse_singleton, List.findSomeM?_cons, List.findSomeM?_nil]
    unfold List.findSomeM?_cons.match_1
    rfl
  refine onList.symm.trans ((List.findSomeRevM?_toArray f [PUnit.unit]).symm.trans ((loop f #[PUnit.unit]).trans ?_))
  change Array.findSomeRevM?.find f #[PUnit.unit] 1 _ = _
  rw [Array.findSomeRevM?.find.eq_2, Array.findSomeRevM?.find.eq_1]
  unfold Array.findSomeRevM?.find.match_1
  rfl

open InitKernelPort OmegaChecks.InitPort

def replay (source strictEnv : Environment) : IO Unit := do
  let roots := #[``sufficient, ``necessary]
  let mut kernel := strictEnv.toKernelEnv
  for root in roots do kernel ← restoreEvidence source kernel root
  let actual := portName `Array.findSomeRevM?
  let model := portName ``search
  let some operation := kernel.find? actual | throw <| IO.userError s!"missing {actual}"
  let levels := operation.levelParams.map Level.param
  unless Kernel.isDefEqGuarded (Environment.ofKernelEnv kernel) {} (.const actual levels) (.const model levels) do
    throw <| IO.userError s!"bounded search does not convert to {actual}"
  discard <| replayStrict kernel (roots.map portName)

end RetainedResult

end ReverseSearch

end MonadicTraversal

namespace RangeMap

open Std.PRange

@[instance_reducible] private def successor {T : Type w} (f : T → T) : UpwardEnumerable T where
  succ? x := some (f x)
  succMany? _ x := some x

private theorem endomorphisms {T : Type w}
    (commutes : type_of% @UpwardEnumerable.Map.succ?_toFun'.{w,w})
    {f g : T → T} (agree : ∀ x, f x = g x) : f = g := by
  let φ : @UpwardEnumerable.Map T T (successor g) (successor f) :=
    @UpwardEnumerable.Map.mk T T (successor g) (successor f) id (fun {_ _} h => h)
      (fun x => congrArg some (agree x)) (fun _ _ => rfl)
  have e := @commutes T T (successor g) (successor f) φ
  exact congrArg (fun k x => (k x).getD x) e

/-- The function equality for successor-preserving maps entails dependent function extensionality. -/
public theorem funextFromSuccMap (commutes : type_of% @UpwardEnumerable.Map.succ?_toFun'.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} :=
  funextFromEndomorphisms (endomorphisms commutes)

open Lean in
run_cmd
  unless (← collectAxioms ``funextFromSuccMap).isEmpty do
    throwError "the range-map extensionality witness depends on axioms"

end RangeMap

namespace IteratorLoopCongruence

open Std Std.Iterators

private abbrev State := ULift.{u} Bool

private def wrap {α : Type u} (x : α) : Shrink α :=
  cast (congrFun (Std.Internal.idOpaque (α := Type u)).property.symm α) x

@[instance_reducible] private def itInst (T : Type u) : Iterator State.{u} Id T where
  IsPlausibleStep it step := match step with
    | .done => True
    | .yield next _ => it.internalState.down = true ∧ next.internalState.down = false
    | .skip _ => False
  step _ := wrap ⟨.done, trivial⟩

private theorem finite (T : Type u) : letI := itInst T; Finite State.{u} Id := by
  letI := itInst T
  apply Finite.of_finitenessRelation
  let measure := fun it : IterM (α := State.{u}) Id T => Bool.toNat it.internalState.down
  refine ⟨InvImage Nat.lt measure, InvImage.wf _ Nat.lt_wfRel.wf, ?_⟩
  intro it next h
  obtain ⟨step, dest, h⟩ := h
  cases step with
  | yield j b =>
    cases Option.some.inj dest
    change it.internalState.down = true ∧ next.internalState.down = false at h
    change next.internalState.down.toNat < it.internalState.down.toNat
    rw [h.1, h.2]
    exact Nat.zero_lt_one
  | skip j => contradiction
  | done => cases dest

@[instance_reducible] private def reading (T : Type u) :
    letI := itInst T; IteratorLoop State.{u} Id (ReaderM T) := by
  letI := itInst T
  refine ⟨fun _ γ Pl it init f x => ?_⟩
  cases active : it.internalState.down with
  | false => exact init
  | true =>
    have out : it.IsPlausibleIndirectOutput x :=
      .direct ⟨⟨⟨false⟩⟩, ⟨active, rfl⟩⟩
    exact ForInStep.casesOn (f x out init x).val id id

private theorem endomorphisms (combine : type_of% (@Iter.forIn_congr.{u,u}))
    {T : Type u} {f g : T → T} (agree : ∀ x, f x = g x) : f = g := by
  letI := itInst T
  letI := finite T
  letI := reading T
  let i : Iter (α := State.{u}) T := ⟨⟨true⟩⟩
  let finish (y : T) : ReaderM T (ForInStep (Option T)) := fun _ => .done (some y)
  have eq := combine (ita := i) (itb := i) rfl (b := (none : Option T)) rfl
    (f := fun x _ => finish (f x)) (g := fun x _ => finish (g x)) (fun x _ => congrArg finish (agree x))
  exact congrArg (fun (k : T → Option T) x => (k x).getD x) eq


private theorem monadicEndomorphisms (combine : type_of% (@IterM.forIn_congr.{u,u,u}))
    {T : Type u} {f g : T → T} (agree : ∀ x, f x = g x) : f = g := by
  letI := itInst T
  letI := reading T
  letI : MonadLift Id (ReaderM T) := ⟨fun x _ => x⟩
  let i : IterM (α := State.{u}) Id T := ⟨⟨true⟩⟩
  let finish (y : T) : ReaderM T (ForInStep (Option T)) := fun _ => .done (some y)
  have eq := combine (ita := i) (itb := i) rfl (b := (none : Option T)) rfl
    (f := fun x _ => finish (f x)) (g := fun x _ => finish (g x)) (fun x _ => congrArg finish (agree x))
  exact congrArg (fun (k : T → Option T) x => (k x).getD x) eq

private theorem forgetMonadicMembership (combine : type_of% @IterM.forIn'_congr.{u,u,u}) :
    type_of% @IterM.forIn_congr.{u,u,u} := by
  intro α β m n monN monM iterator loop lift γ ita itb w b b' hb f g agree
  cases w
  exact combine rfl hb (fun a _ c => agree a c)

public theorem funextFromMonadicCongr (combine : type_of% @IterM.forIn_congr.{max 1 u v, max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} :=
  funextFromEndomorphisms (monadicEndomorphisms combine)

public theorem funextFromMonadicCongr' (combine : type_of% @IterM.forIn'_congr.{max 1 u v, max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} :=
  funextFromMonadicCongr (forgetMonadicMembership combine)

/-- Membership-dependent loop congruence specializes to ordinary loop congruence. -/
private theorem forgetMembership (combine : type_of% (@Iter.forIn'_congr.{u,u})) :
    type_of% (@Iter.forIn_congr.{u,u}) := by
  intro α β m monad iterator fin loop γ ita itb w b b' hb f g agree
  cases w
  exact combine rfl hb (fun a _ c => agree a c)

/-- A loop on a reader can select an output at each argument of the reader. -/
public theorem funextFromCongr (combine : type_of% @Iter.forIn_congr.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} :=
  funextFromEndomorphisms (endomorphisms combine)

public theorem funextFromCongr' (combine : type_of% @Iter.forIn'_congr.{max 1 u v, max 1 u v}) :
    type_of% @funext.{u,v} :=
  funextFromCongr (forgetMembership combine)

open Lean in
run_cmd
  for n in [``funextFromCongr, ``funextFromCongr', ``funextFromMonadicCongr, ``funextFromMonadicCongr'] do
    unless (← collectAxioms n).isEmpty do throwError "iterator congruence witness {n} uses axioms"

end IteratorLoopCongruence

namespace ArrayLoopCongruence

private def sample (f : T → T) : Option T → Bool → ReaderM T (Option T)
  | _, false => fun x => some x
  | none, true => fun _ => none
  | some a, true => fun _ => some (f a)

private theorem sampleCongr {f g : T → T} (h : ∀ x, f x = g x) :
    ∀ s bit, sample f s bit = sample g s bit := by
  intro s bit
  cases bit with
  | false => rfl
  | true =>
    cases s with
    | none => rfl
    | some x => exact congrArg (fun y _ => some y) (h x)

private def readBack (k : ReaderM T (Option T)) (x : T) := (k x).getD x

private theorem fromLeft (fold : type_of% @Array.foldlM_congr.{u,0,u}) {T : Type u}
    {f g : T → T} (h : ∀ x, f x = g x) : f = g := by
  have e := fold (m := ReaderM T) (xs := #[false,true]) (b := none) rfl (sampleCongr h)
    (start := 0) (stop := 2) rfl rfl
  exact congrArg readBack e

private theorem fromRight (fold : type_of% @Array.foldrM_congr.{0,u,u}) {T : Type u}
    {f g : T → T} (h : ∀ x, f x = g x) : f = g := by
  have e := fold (m := ReaderM T) (xs := #[true,false]) (b := none) (f := fun bit s => sample f s bit)
    (g := fun bit s => sample g s bit) rfl (fun bit s => sampleCongr h s bit)
    (start := 2) (stop := 0) rfl rfl
  exact congrArg readBack e

private def sampleStep (f : T → T) (bit : Bool) (s : Option T) (x : T) : ForInStep (Option T) :=
  .yield (sample f s bit x)

private theorem stepCongr {f g : T → T} (h : ∀ x, f x = g x) (bit : Bool) (s : Option T) :
    sampleStep f bit s = sampleStep g bit s :=
  congrArg (fun k x => ForInStep.yield (k x)) (sampleCongr h s bit)

/-- The pinned array loop using the membership proof from the underlying list. -/
public def arrayLoop {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : Array α) (b : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β :=
  let rec loop (i : Nat) (h : i ≤ as.size) (b : β) : m β := do
    match i, h with
    | 0,   _ => pure b
    | i+1, h =>
      have h' : i < as.size            := Nat.lt_of_lt_of_le (Nat.lt_succ_self i) h
      have : as.size - 1 < as.size     := Nat.sub_lt (Nat.zero_lt_of_lt h') (by decide)
      have : as.size - 1 - i < as.size := Nat.lt_of_le_of_lt (Nat.sub_le (as.size - 1) i) this
      match (← f as[as.size - 1 - i] (Array.Mem.mk (List.getElem_mem this)) b) with
      | ForInStep.done b  => pure b
      | ForInStep.yield b => loop i (Nat.le_of_lt h') b
  loop as.size (Nat.le_refl _) b

public abbrev ArrayCongruence.{levelIn,levelOut} :=
  ∀ {m : Type levelIn → Type levelOut} {α : Type} {β : Type levelIn} [Monad m] {as bs : Array α} (w : as = bs)
    {b b' : β} (_hb : b = b') {f : (a : α) → a ∈ as → β → m (ForInStep β)}
    {g : (a : α) → a ∈ bs → β → m (ForInStep β)},
    (∀ a h s, f a (w.symm ▸ h) s = g a h s) → arrayLoop as b f = arrayLoop bs b' g

public abbrev VectorCongruence.{levelIn,levelOut} :=
  ∀ {m : Type levelIn → Type levelOut} {α : Type} {n : Nat} {β : Type levelIn} [Monad m] {xs ys : Vector α n} (w : xs = ys)
    {b b' : β} (_hb : b = b') {f : (a : α) → a ∈ xs → β → m (ForInStep β)}
    {g : (a : α) → a ∈ ys → β → m (ForInStep β)},
    (∀ a h s, f a (w.symm ▸ h) s = g a h s) → arrayLoop xs.toArray b (fun a ha => f a ((Vector.mem_toArray_iff a xs).mp ha)) =
      arrayLoop ys.toArray b' (fun a ha => g a ((Vector.mem_toArray_iff a ys).mp ha))

private theorem arrayLoop_eq : @arrayLoop = @Array.forIn' := by
  delta arrayLoop Array.forIn' Array.forIn'.loop Array.forIn'.loop._f arrayLoop.loop arrayLoop.loop._f
  rfl
example : ArrayCongruence.{u,u} := by
  unfold ArrayCongruence
  rw [arrayLoop_eq]
  exact @Array.forIn'_congr.{u,u,0}
example : VectorCongruence.{u,u} := by
  unfold VectorCongruence
  rw [arrayLoop_eq]
  exact @Vector.forIn'_congr.{u,u,0}

private theorem fromForIn (combine : ArrayCongruence.{u,u}) {T : Type u}
    {f g : T → T} (h : ∀ x, f x = g x) : f = g := by
  have e := combine (m := ReaderM T) (as := #[false,true]) (b := none) rfl rfl
    (f := fun bit _ => sampleStep f bit) (g := fun bit _ => sampleStep g bit) (fun bit _ s => stepCongr h bit s)
  exact congrArg readBack e

private theorem fromVecForIn (combine : VectorCongruence.{u,u}) {T : Type u}
    {f g : T → T} (h : ∀ x, f x = g x) : f = g := by
  have e := combine (m := ReaderM T) (xs := #v[false,true]) (b := none) rfl rfl
    (f := fun bit _ => sampleStep f bit) (g := fun bit _ => sampleStep g bit) (fun bit _ s => stepCongr h bit s)
  exact congrArg readBack e
public theorem forInCongr (combine : ArrayCongruence.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromForIn combine)

/-- Ignoring the membership proof specializes the array loop to ordinary iteration. -/
abbrev FoldRule {m : Type u → Type v} {α : Type w} {β : Type u}
    [Monad m] (xs : Array α) (f : α → β → m (ForInStep β)) (b : β) : Prop :=
  arrayLoop xs b (fun a _ => f a) = ForInStep.value <$> xs.foldlM (fun s a =>
    match s with | .yield b => f a b | .done b => pure (.done b)) (.yield b)

abbrev YieldRule {m : Type u → Type v} {α : Type w} {β γ : Type u} [Monad m] (xs : Array α)
    (f : α → β → m γ) (g : α → β → γ → β) (b : β) : Prop :=
  arrayLoop xs b (fun a _ s => (fun c => .yield (g a s c)) <$> f a s) =
    xs.foldlM (fun s a => g a s <$> f a s) b

abbrev VectorFoldRule := ∀ {m : Type u → Type v} {α : Type w} {n : Nat} {β : Type u} [Monad m]
    [LawfulMonad m] {xs : Vector α n} (f : α → β → m (ForInStep β)) (b : β), FoldRule xs.toArray f b

abbrev ArrayFoldRule := ∀ {m : Type u → Type v} {α : Type w} {β : Type u} [Monad m]
    [LawfulMonad m] {xs : Array α} (f : α → β → m (ForInStep β)) (b : β), FoldRule xs f b

abbrev VectorYieldRule := ∀ {m : Type u → Type v} {α : Type w} {n : Nat} {β γ : Type u} [Monad m]
    [LawfulMonad m] {xs : Vector α n} (f : α → β → m γ) (g : α → β → γ → β) (b : β), YieldRule xs.toArray f g b

abbrev ArrayYieldRule := ∀ {m : Type u → Type v} {α : Type w} {β γ : Type u} [Monad m]
    [LawfulMonad m] {xs : Array α} (f : α → β → m γ) (g : α → β → γ → β) (b : β), YieldRule xs f g b

example : (type_of% @Vector.forIn_eq_foldlM.{u,v,w}) = VectorFoldRule.{u,v,w} := by
  unfold VectorFoldRule FoldRule
  rw [arrayLoop_eq]
  rfl

example : (type_of% @Array.forIn_eq_foldlM.{u,v,w}) = ArrayFoldRule.{u,v,w} := by
  unfold ArrayFoldRule FoldRule
  rw [arrayLoop_eq]
  rfl

example : (type_of% @Vector.forIn_yield_eq_foldlM.{u,v,w}) = VectorYieldRule.{u,v,w} := by
  unfold VectorYieldRule YieldRule
  rw [arrayLoop_eq]
  rfl

example : (type_of% @Array.forIn_yield_eq_foldlM.{u,v,w}) = ArrayYieldRule.{u,v,w} := by
  unfold ArrayYieldRule YieldRule
  rw [arrayLoop_eq]
  rfl

/-- Every array has a vector of its own size with that array as projection. -/
theorem foldProjection : VectorFoldRule.{u,v,w} ↔ ArrayFoldRule.{u,v,w} :=
  ⟨fun h {_ _ _ _ _ xs} f b => h (xs := xs.toVector) f b,
    fun h {_ _ _ _ _ _ xs} f b => h (xs := xs.toArray) f b⟩

theorem yieldProjection : VectorYieldRule.{u,v,w} ↔ ArrayYieldRule.{u,v,w} :=
  ⟨fun h {_ _ _ _ _ _ xs} f g b => h (xs := xs.toVector) f g b,
    fun h {_ _ _ _ _ _ _ xs} f g b => h (xs := xs.toArray) f g b⟩

run_cmd
  for name in [``foldProjection, ``yieldProjection] do
    unless (← collectAxioms name).isEmpty do
      throwError "vector fold projection {name} depends on axioms"

private theorem appendHead (before : List α) (a : α) (after : List α) :
    (before ++ [a]) ++ after = before ++ a :: after := by
  induction before with
  | nil => rfl
  | cons x _ ih => exact congrArg (x :: ·) ih

public def listLoop {α : Type u} {β : Type v} {m : Type v → Type w} [Monad m] (as : List α) (init : β) (f : (a : α) → a ∈ as → β → m (ForInStep β)) : m β :=
  let rec loop : (as' : List α) → (b : β) → Exists (fun bs => bs ++ as' = as) → m β
    | [], b, _    => pure b
    | a::as', b, h => do
      have : a ∈ as := by
        clear f
        have ⟨bs, h⟩ := h
        subst h
        exact List.mem_append_right _ (List.Mem.head ..)
      match (← f a this b) with
      | ForInStep.done b  => pure b
      | ForInStep.yield b =>
        have : Exists (fun bs => bs ++ as' = as) := have ⟨bs, h⟩ := h; ⟨bs ++ [a], (appendHead bs a as').trans h⟩
        loop as' b this
  loop as init ⟨[], rfl⟩

public abbrev ListCongruence.{levelIn,levelOut} :=
  ∀ {m : Type levelIn → Type levelOut} {α : Type} {β : Type levelIn} [Monad m] {as bs : List α} (w : as = bs)
    {b b' : β} (_hb : b = b') {f : (a : α) → a ∈ as → β → m (ForInStep β)}
    {g : (a : α) → a ∈ bs → β → m (ForInStep β)},
    (∀ a h s, f a (w.symm ▸ h) s = g a h s) → listLoop as b f = listLoop bs b' g

private theorem listLoop_eq : @listLoop = @List.forIn' := by
  delta listLoop List.forIn' listLoop.loop List.forIn'.loop
  rfl
example : ListCongruence.{u,u} := by
  unfold ListCongruence
  rw [listLoop_eq]
  exact @List.forIn'_congr.{u,u,0}
private theorem fromListForIn (combine : ListCongruence.{u,u}) {T : Type u}
    {f g : T → T} (h : ∀ x, f x = g x) : f = g := by
  have e := combine (m := ReaderM T) (as := [false,true]) (b := none) rfl rfl
    (f := fun bit _ => sampleStep f bit) (g := fun bit _ => sampleStep g bit) (fun bit _ s => stepCongr h bit s)
  exact congrArg readBack e
public theorem listForInCongr (combine : ListCongruence.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromListForIn combine)

public theorem vectorForInCongr (combine : VectorCongruence.{max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromVecForIn combine)

public theorem foldlCongr (combine : type_of% @Array.foldlM_congr.{max 1 u v,0,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromLeft combine)

public theorem foldrCongr (combine : type_of% @Array.foldrM_congr.{0,max 1 u v,max 1 u v}) :
    type_of% @funext.{u,v} := funextFromEndomorphisms (fromRight combine)

/-- Start the auxiliary loop on the whole list with an empty prefix. -/
public theorem fromListForInLoop (rule : type_of% @List.forIn'_loop_congr.{max 1 u v,max 1 u v,0}) :
    type_of% @funext.{u,v} := by
  apply listForInCongr
  intro m α β mon as bs w b b' hb f g agree
  subst bs
  subst b'
  rw [listLoop_eq]
  exact rule (as := as) (bs := as) (xs := as) (b := b) ⟨[],rfl⟩ ⟨[],rfl⟩ (fun a h _ s => agree a h s)

open Lean in
run_cmd
  for n in [``foldlCongr, ``foldrCongr, ``forInCongr, ``vectorForInCongr, ``listForInCongr] do
    unless (← collectAxioms n).isEmpty do throwError "array congruence witness {n} uses axioms"

end ArrayLoopCongruence

namespace PublicAlgorithmEquations

/-- Prepend a fixed number of entries, with no assumption on the element type. -/
private def prepend {α : Type u} : (n : Nat) → (Fin n → α) → List α → List α
  | 0, _, xs => xs
  | n + 1, f, xs => f ⟨0, Nat.zero_lt_succ _⟩ :: prepend n (fun i => f i.succ) xs

private theorem prefixAux (n acc : Nat) :
    (fun (α : Type u) (f : Fin n → α) (xs : List α) => (prepend n f xs).lengthTRAux acc) =
    (fun (α : Type u) (_ : Fin n → α) (xs : List α) => xs.lengthTRAux (acc + n)) := by
  induction n generalizing acc with
  | zero => rfl
  | succ n ih =>
    have h := congrArg (fun g => fun (α : Type u) (f : Fin (n + 1) → α) (xs : List α) =>
      g α (fun i => f (Fin.succ i)) xs) (ih (acc + 1))
    change _ = (fun (α : Type u) (_ : Fin (n + 1) → α) (xs : List α) =>
      xs.lengthTRAux (acc.succ + n)) at h
    rw [Nat.succ_add] at h
    exact h

/-- Prepending `n` entries to ordinary length agrees as a function with starting
the tail-recursive accumulator at `n`, uniformly in the element type and suffix. -/
def PrefixLength := ∀ n : Nat,
  (fun (α : Type u) (f : Fin n → α) (xs : List α) => (prepend n f xs).length) =
  (fun (α : Type u) (_ : Fin n → α) (xs : List α) => xs.lengthTRAux n)

theorem ofLength : (type_of% @List.length_eq_lengthTR.{u}) ↔ PrefixLength.{u} := by
  constructor
  · intro h n
    have mapped := congrArg (fun (len : {α : Type u} → List α → Nat) =>
      fun (α : Type u) (f : Fin n → α) (xs : List α) => @len α (prepend n f xs)) h
    have shift := prefixAux.{u} n 0
    rw [Nat.zero_add] at shift
    exact mapped.trans shift
  · intro h
    exact congrArg (fun g => fun {α : Type u} (xs : List α) => g α Fin.elim0 xs) (h 0)

/-- Testing for absence after any optional step, as an equality of the operations
which take the step and the initial value as arguments. -/
def BindClassifier := ∀ (α β : Type u),
  (fun (step : α → Option β) (start : Option α) => !(start.bind step).isSome) =
  (fun (step : α → Option β) (start : Option α) => (start.bind step).isNone)

theorem ofClassifier : (type_of% @Option.not_comp_isSome.{u}) ↔ BindClassifier.{u} := by
  constructor
  · intro law α β
    exact congrArg (fun pred => fun (step : α → Option β) (start : Option α) =>
      pred (start.bind step)) (@law β)
  · intro law α
    exact congrArg (fun fusion => fun o : Option α => fusion id (some o)) (law (Option α) α)

private theorem addShift (k : Nat) :
    (fun n => (n+1)+k) = (fun n => n+(k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg (fun g => fun n => Nat.succ (g n)) ih

/-- Move a fixed number of copies from the replication count to the initial accumulator. -/
def ReplicateAccumulator := ∀ k : Nat,
  (fun (α : Type u) (n : Nat) (a : α) => List.replicateTR.loop a n (List.replicate k a)) =
  (fun _ n a => List.replicate (n+k) a)

theorem ofReplicate : (type_of% @List.replicate_eq_replicateTR.{u}) ↔ ReplicateAccumulator.{u} := by
  constructor
  · intro law k
    induction k with
    | zero => exact congrArg (fun g => fun (α : Type u) n (a : α) => @g α n a) law.symm
    | succ k ih =>
      have shift := congrArg (fun g => fun (α : Type u) n (a : α) => g α (n+1) a) ih
      exact shift.trans (congrArg (fun g => fun (α : Type u) n (a : α) => List.replicate (g n) a) (addShift k))
  · intro law
    exact congrArg (fun g => fun {α : Type u} n (a : α) => g α n a) (law 0).symm

/-- Concatenate any sequence of chunks onto a suffix using the reverse-accumulator algorithm. -/
def AppendChunks :=
  (fun (α : Type u) (chunks : List (List α)) (tail : List α) => chunks.foldr List.append tail) =
  (fun _ chunks tail => chunks.foldr (fun xs acc => List.reverseAux (List.reverseAux xs []) acc) tail)

theorem ofAppend : (type_of% @List.append_eq_appendTR.{u}) ↔ AppendChunks.{u} := by
  constructor
  · intro law
    exact congrArg (fun g => fun (α : Type u) (chunks : List (List α)) tail =>
      chunks.foldr (@g α) tail) law
  · intro law
    exact congrArg (fun g => fun {α : Type u} (xs ys : List α) => g α [xs] ys) law

private def prefixAccumulator {α : Type u} {β : Type v} :
    (k : Nat) → (Fin k → α) → (α → β) → List β → List β
  | 0, _, _, acc => acc
  | k+1, p, f, acc => prefixAccumulator k (fun i => p i.succ) f (f (p ⟨0, Nat.zero_lt_succ _⟩) :: acc)

private theorem runPrefix (k : Nat) :
    (fun (α : Type u) (β : Type v) (f : α → β) (p : Fin k → α) (xs : List α) (acc : List β) =>
      List.mapTR.loop f (prepend k p xs) acc) =
    (fun _ _ f p xs acc => List.mapTR.loop f xs (prefixAccumulator k p f acc)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact congrArg (fun g => fun (α : Type u) (β : Type v) (f : α → β) (p : Fin (k+1) → α) xs acc =>
      g α β f (fun i => p i.succ) xs (f (p ⟨0, Nat.zero_lt_succ _⟩) :: acc)) ih

/-- Resume the map loop after consuming a prefix of arbitrary elements. -/
def MapAfterPrefix := ∀ k : Nat,
  (fun (α : Type u) (β : Type v) (f : α → β) (p : Fin k → α) xs =>
    List.map f (prepend k p xs)) =
  (fun _ _ f p xs => List.mapTR.loop f xs (prefixAccumulator k p f []))

theorem ofMap : (type_of% @List.map_eq_mapTR.{u,v}) ↔ MapAfterPrefix.{v,u} := by
  constructor
  · intro law k
    have mapped := congrArg (fun g => fun (α : Type v) (β : Type u) (f : α → β) (p : Fin k → α) xs =>
      @g α β f (prepend k p xs)) law
    exact mapped.trans (congrArg (fun g => fun (α : Type v) (β : Type u) (f : α → β) (p : Fin k → α) xs =>
      g α β f p xs []) (runPrefix k))
  · intro law
    exact congrArg (fun g => fun {α : Type v} {β : Type u} (f : α → β) xs => g α β f Fin.elim0 xs) (law 0)

/-- Append arbitrary byte chunks to an initial buffer, taking the three array slices of the pinned copy. -/
def ByteCopyChunks :=
  (fun (initial : Array UInt8) (chunks : List (Array UInt8)) =>
    chunks.foldl (fun acc src => Array.mk (acc.toList ++ src.toList)) initial) =
  (fun initial chunks => chunks.foldl (fun acc src =>
    acc.extract 0 acc.size ++ src.extract 0 (0 + src.size) ++
      acc.extract (acc.size + min src.size (src.size - 0)) acc.size) initial)

theorem ofByteCopy : (type_of% @ByteArray.append_eq_fastAppend) ↔ ByteCopyChunks := by
  constructor
  · intro law
    exact congrArg (fun g => fun (initial : Array UInt8) (chunks : List (Array UInt8)) =>
      chunks.foldl (fun a b => (g (ByteArray.mk a) (ByteArray.mk b)).data) initial) law
  · intro law
    exact congrArg (fun g => fun (a b : ByteArray) => ByteArray.mk (g a.data [b.data])) law

end PublicAlgorithmEquations

namespace MonadicCollectionEquations

/-- Mapping the two inverse container conversions across a lawful functor transports
the complete traversal equality in either direction. -/
private theorem mapToArrayIff {m : Type u → Type v} [Functor m] [LawfulFunctor m] {α : Type u}
    (x : m (Array α)) (y : m (List α)) : x = List.toArray <$> y ↔ Array.toList <$> x = y := by
  constructor
  · intro eqn
    rw [eqn, Functor.map_map]
    exact id_map' y
  · intro eqn
    rw [← eqn, Functor.map_map]
    exact (id_map' x).symm

theorem filterM : (type_of% @Array.toList_filterM.{v}) ↔
    (type_of% @List.filterM_toArray.{v}) := by
  constructor
  · intro law m α inst lm l p
    exact (mapToArrayIff _ _).mpr (law (xs := l.toArray) (p := p))
  · intro law m α inst lm xs p
    cases xs with
    | mk l => exact (mapToArrayIff _ _).mp (law (l := l) (p := p))

theorem filterMBound : (type_of% @List.filterM_toArray'.{v}) ↔
    (type_of% @List.filterM_toArray.{v}) := by
  constructor
  · intro law m α inst lm l p
    exact law (l := l) (p := p) rfl
  · intro law m α limit inst lm l p bound
    cases bound
    exact law

/-- Transport across the array/list isomorphism for any array traversal. The
official reverse filter supplies the operation when the law is specialized. -/
abbrev ReverseTraversal :=
  {m : Type → Type v} → {α : Type} → [Monad m] →
    (α → m Bool) → Array α → Nat → Nat → m (Array α)

theorem reverseDirections (run : ReverseTraversal.{v}) :
    (∀ {m : Type → Type v} {α} [Monad m] [LawfulMonad m] {xs : Array α} {p : α → m Bool},
      Array.toList <$> run p xs xs.size 0 = xs.toList.filterRevM p) ↔
    (∀ {m : Type → Type v} {α} [Monad m] [LawfulMonad m] {l : List α} {p : α → m Bool},
      run p l.toArray l.length 0 = List.toArray <$> l.filterRevM p) := by
  constructor
  · intro law m α inst lm l p
    exact (mapToArrayIff _ _).mpr (law (xs := l.toArray) (p := p))
  · intro law m α inst lm xs p
    cases xs with
    | mk l => exact (mapToArrayIff _ _).mp (law (l := l) (p := p))

theorem reverseBound (run : ReverseTraversal.{v}) :
    (∀ {m : Type → Type v} {α start} [Monad m] [LawfulMonad m] {l : List α} {p : α → m Bool},
      start = l.length → run p l.toArray start 0 = List.toArray <$> l.filterRevM p) ↔
    (∀ {m : Type → Type v} {α} [Monad m] [LawfulMonad m] {l : List α} {p : α → m Bool},
      run p l.toArray l.length 0 = List.toArray <$> l.filterRevM p) := by
  constructor
  · intro law m α inst lm l p
    exact law rfl
  · intro law m α limit inst lm l p bound
    cases bound
    exact law

theorem filterRevM : (type_of% @Array.toList_filterRevM.{v}) ↔
    (type_of% @List.filterRevM_toArray.{v}) :=
  reverseDirections (fun p xs start stop => xs.filterRevM p start stop)

theorem filterRevMBound : (type_of% @List.filterRevM_toArray'.{v}) ↔
    (type_of% @List.filterRevM_toArray.{v}) :=
  reverseBound (fun p xs start stop => xs.filterRevM p start stop)

theorem filterMapM : (type_of% @Array.toList_filterMapM.{u,v,w}) ↔
    (type_of% @List.filterMapM_toArray.{u,v,w}) := by
  constructor
  · intro law m α β inst lm l f
    exact (mapToArrayIff _ _).mpr (law (xs := l.toArray) (f := f))
  · intro law m α β inst lm xs f
    cases xs with
    | mk l => exact (mapToArrayIff _ _).mp (law (l := l) (f := f))

theorem filterMapMBound : (type_of% @List.filterMapM_toArray'.{u,v,w}) ↔
    (type_of% @List.filterMapM_toArray.{u,v,w}) := by
  constructor
  · intro law m α β inst lm l f
    exact law (l := l) (f := f) rfl
  · intro law m α β limit inst lm l f bound
    cases bound
    exact law

theorem flatMapM : (type_of% @Array.toList_flatMapM.{u,v,w}) ↔
    (type_of% @List.flatMapM_toArray.{u,v,w}) := by
  constructor
  · intro law m α β inst lm l f
    exact (mapToArrayIff _ _).mpr (law (xs := l.toArray) (f := f))
  · intro law m α β inst lm xs f
    cases xs with
    | mk l => exact (mapToArrayIff _ _).mp (law (l := l) (f := f))

def directComparisons : List (Name × Name × Name) := [
  (``Array.toList_filterM, ``List.filterM_toArray, ``filterM),
  (``List.filterM_toArray', ``List.filterM_toArray, ``filterMBound),
  (``Array.toList_filterMapM, ``List.filterMapM_toArray, ``filterMapM),
  (``List.filterMapM_toArray', ``List.filterMapM_toArray, ``filterMapMBound),
  (``Array.toList_flatMapM, ``List.flatMapM_toArray, ``flatMapM)
]

def comparisons := directComparisons ++ [
  (``Array.toList_filterRevM, ``List.filterRevM_toArray, ``filterRevM),
  (``List.filterRevM_toArray', ``List.filterRevM_toArray, ``filterRevMBound)]

end MonadicCollectionEquations

namespace ListFoldIteration

/-- Attaching membership proofs to the list supplies the evidence expected by the callback. -/
private theorem attachLoop {m : Type u → Type v} [Monad m] [LawfulMonad m] {α : Type w} {β : Type u}
    (l : List α) (init : β) (f : (a : α) → a ∈ l → β → m (ForInStep β)) :
    forIn' l init f = forIn l.attach init (fun a b => f a.1 a.2 b) := by
  have transport (z : List α) (e : z = l) :
      forIn' z init (fun a h b => f a (e ▸ h) b) = forIn' l init f := by
    cases e
    rfl
  let h := List.attach_map_subtype_val l
  exact (transport _ h).symm.trans (List.forIn'_map
    Subtype.val (fun a ha b => f a (h ▸ ha) b))

private theorem foldBranches {m : Type u → Type v} [Monad m] {α : Type w} {β : Type u}
    {P : α → Prop} (l : List {a // P a}) (k : (a : α) → P a → β → m β) :
    (fun b => l.foldlM (fun s p => match p with | ⟨a,h⟩ => k a h s) b) =
      fun b => l.foldlM (fun s p => k p.1 p.2 s) b := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨a,h⟩ := p
    exact congrArg (fun tail b => k a h b >>= tail) ih

theorem plainOfMembership (law : type_of% @List.forIn'_eq_foldlM.{u,v,w}) :
    type_of% @List.forIn_eq_foldlM.{u,v,w} := by
  intro m α β mon lawful l f init
  refine (law (fun a _ => f a) init).trans (congrArg _ ?_)
  let k (s : ForInStep β) (a : α) : m (ForInStep β) :=
    match s with | .yield b => f a b | .done b => pure (.done b)
  refine (congrFun (foldBranches l.attach (fun a _ b => k b a)) _).trans ?_
  exact (List.foldlM_map (f := Subtype.val) (g := k)).symm.trans
    (congrArg (fun xs => xs.foldlM k (.yield init)) (List.attach_map_subtype_val l))

theorem membershipOfPlain (law : type_of% @List.forIn_eq_foldlM.{u,v,w}) :
    type_of% @List.forIn'_eq_foldlM.{u,v,w} := by
  intro m α β mon lawful l f init
  let k (a : α) (h : a ∈ l) (s : ForInStep β) : m (ForInStep β) :=
    match s with | .yield b => f a h b | .done b => pure (.done b)
  refine (attachLoop l init f).trans ((law (l := l.attach) (fun a => f a.1 a.2) init).trans ?_)
  exact congrArg (Functor.map ForInStep.value) (congrFun (foldBranches l.attach k) _).symm

theorem yieldPlainOfMembership (law : type_of% @List.forIn'_yield_eq_foldlM.{u,v,w}) :
    type_of% @List.forIn_yield_eq_foldlM.{u,v,w} := by
  intro m α β γ mon lawful l f g init
  let k (s : β) (a : α) := g a s <$> f a s
  refine (law (fun a _ => f a) (fun a _ => g a) init).trans ?_
  refine (congrFun (foldBranches l.attach (fun a _ b => k b a)) _).trans ?_
  exact (List.foldlM_map (f := Subtype.val) (g := k)).symm.trans
    (congrArg (fun xs => xs.foldlM k init) (List.attach_map_subtype_val l))

theorem yieldMembershipOfPlain (law : type_of% @List.forIn_yield_eq_foldlM.{u,v,w}) :
    type_of% @List.forIn'_yield_eq_foldlM.{u,v,w} := by
  intro m α β γ mon lawful l f g init
  let k (a : α) (h : a ∈ l) (b : β) := g a h b <$> f a h b
  refine (attachLoop l init _).trans ((law (l := l.attach)
    (fun a => f a.1 a.2) (fun a => g a.1 a.2) init).trans ?_)
  exact (congrFun (foldBranches l.attach k) _).symm

/-- On a singleton, the pinned list fold executes the same action as the option loop. -/
theorem optionSome (law : type_of% @List.forIn_eq_foldlM.{u,v,w}) :
    type_of% @Option.forIn_some.{u,v,w} := by
  intro m α β mon lawful a b f
  have h := law (l := [a]) f b
  change _ = ForInStep.value <$> (f a b >>= pure) at h
  rw [bind_pure] at h
  exact h.trans (bind_pure_comp _ _).symm

theorem optionYield (law : type_of% @List.forIn_yield_eq_foldlM.{u,v,w}) :
    type_of% @Option.forIn_yield_eq_elim.{u,v,w} := by
  intro m α β γ mon lawful o f g init
  cases o with
  | none => rfl
  | some a =>
    have h := law (l := [a]) f g init
    exact h.trans (bind_pure _)

open InitKernelPort OmegaChecks.InitPort

def replay (source strictEnv : Environment) : IO Unit := do
  let roots := #[``plainOfMembership, ``membershipOfPlain, ``yieldPlainOfMembership, ``yieldMembershipOfPlain,
    ``optionSome, ``optionYield]
  let mut kernel := strictEnv.toKernelEnv
  for root in roots do kernel ← restoreEvidence source kernel root
  discard <| replayStrict kernel (roots.map portName)

end ListFoldIteration

end OmegaChecks.InitBoundaries
