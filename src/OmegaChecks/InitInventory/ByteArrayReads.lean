module
public import Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Basic
public import Init.Data.UInt.Lemmas
public import Lean
import OmegaChecks.InitPort.StrictReplay

/-! Bounds required by the first read of the two machine-word byte array helpers. -/

namespace OmegaChecks.InitBoundaries.ByteArrayReads

private def last : USize :=
  USize.ofFin ⟨1, by
    cases USize.size_eq with
    | inl h => rw [h]; decide
    | inr h => rw [h]; decide⟩

private theorem less : (0 : USize) < last :=
  Nat.zero_lt_succ 0

private theorem ne : (0 : USize) ≠ last := fun e =>
  Nat.noConfusion (congrArg USize.toNat e)

public theorem noForInBound (read : ∀ (xs : ByteArray) (stop i : USize), i < stop → i.toNat < xs.size) : False :=
  Nat.not_lt_zero _ (read ByteArray.empty last 0 less)

public theorem noFoldBound (read : ∀ (xs : ByteArray) (i stop : USize), i ≠ stop → i.toNat < xs.size) : False :=
  Nat.not_lt_zero _ (read ByteArray.empty 0 last ne)

/-- The running branch of the pinned fold is the false branch of its Boolean equality. -/
public theorem noFoldBranchBound
    (read : ∀ (xs : ByteArray) (i stop : USize), ¬ ((i == stop) = true) → i.toNat < xs.size) : False := by
  apply noFoldBound
  intro xs i stop h
  exact read xs i stop fun eq => h (eq_of_beq eq)

/-- Every choice for an out-of-bounds byte agrees with the pinned read on its domain. -/
private def readWithDefault (d : UInt8) (xs : ByteArray) (i : USize) : UInt8 :=
  if h : i.toNat < xs.size then xs.uget i h else d

private theorem readWithDefault_inBounds (d : UInt8) (xs : ByteArray) (i : USize) (h : i.toNat < xs.size) :
    readWithDefault d xs i = xs.uget i h := dite_eq_left h

/-- The for-in worker with an arbitrary total byte read and the pinned early exit. -/
public def forInWith (read : ByteArray → USize → UInt8) : type_of% @ByteArray.forInUnsafe.loop.{v,w} := by
  intro β m mm xs f stop i b
  let rec scan (fuel : Nat) (i : USize) (b : β) : m β :=
    match fuel with
    | 0 => pure b
    | fuel + 1 => do
      match ← f (read xs i) b with
      | .done c => pure c
      | .yield c => scan fuel (i + 1) c
  exact scan (stop.toNat - i.toNat) i b

public def foldCount (i stop : USize) : Nat :=
  if i.toNat ≤ stop.toNat then stop.toNat - i.toNat else USize.size - i.toNat + stop.toNat

/-- The machine counter wraps when the initial index is above the independent stop. -/
public def foldWith (read : ByteArray → USize → UInt8) : type_of% @ByteArray.foldlMUnsafe.fold.{v,w} := by
  intro β m mm f xs i stop b
  let rec scan (fuel : Nat) (i : USize) (b : β) : m β :=
    match fuel with
    | 0 => pure b
    | fuel + 1 => do scan fuel (i + 1) (← f b (read xs i))
  exact scan (foldCount i stop) i b

private theorem addressBeforeWrap {address width : Nat} (h : address < width) :
    address % width = address := by
  cases address with
  | zero => rfl
  | succ _ => exact ite_eq_right (Nat.not_le_of_gt h)

private theorem intervalEnd {start stop : Nat} (h : start ≤ stop) :
    start + (stop - start) = stop := by
  induction start generalizing stop with
  | zero => exact Nat.zero_add _
  | succ i ih =>
    cases stop with
    | zero => exact False.elim (Nat.not_succ_le_zero _ h)
    | succ s =>
      rw [Nat.succ_sub_succ_eq_sub, Nat.succ_add]
      exact congrArg Nat.succ (ih (Nat.le_of_succ_le_succ h))

private theorem emptyDistance {stop start : Nat} (h : stop ≤ start) : stop - start = 0 := by
  induction start generalizing stop with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ i ih =>
    cases stop with
    | zero => exact Nat.zero_sub _
    | succ j => exact (Nat.succ_sub_succ_eq_sub j i).trans (ih (Nat.le_of_succ_le_succ h))

private theorem boundOfLastRead {start stop width size : Nat} (step : start < stop)
    (fits : stop ≤ width) (reads : ∀ k < stop - start, (start + k) % width < size) :
    stop ≤ size := by
  have finish := intervalEnd (Nat.le_of_lt step)
  cases distance : stop - start with
  | zero => exact False.elim (Nat.not_le_of_gt step (Nat.le_of_sub_eq_zero distance))
  | succ k =>
    have last : (start + k).succ = stop := (congrArg (start + ·) distance).symm.trans finish
    have inRange : start + k < width := Nat.le_trans (Nat.le_of_eq last) fits
    have valid := reads k (distance ▸ Nat.lt_succ_self _)
    exact last ▸ (addressBeforeWrap inRange ▸ valid)

/-- Every read in a non-wrapping run is valid exactly when the run is empty or its
exclusive endpoint is within the array. An early return can visit a shorter prefix. -/
public theorem forInReadDomain (xs : ByteArray) (i stop : USize) :
    (∀ k < stop.toNat - i.toNat, (i.toNat + k) % USize.size < xs.size) ↔
      stop.toNat ≤ i.toNat ∨ stop.toNat ≤ xs.size := by
  constructor
  · intro reads
    cases Nat.lt_or_ge i.toNat stop.toNat with
    | inl step => exact Or.inr (boundOfLastRead step (Nat.le_of_lt stop.toNat_lt_size) reads)
    | inr empty => exact Or.inl empty
  · intro domain k step
    cases Nat.lt_or_ge i.toNat stop.toNat with
    | inr empty => exact False.elim (Nat.not_lt_zero _ (emptyDistance empty ▸ step))
    | inl forward =>
      have before : i.toNat + k < stop.toNat :=
        intervalEnd (Nat.le_of_lt forward) ▸ Nat.add_lt_add_left step i.toNat
      have small := Nat.lt_trans before stop.toNat_lt_size
      exact (addressBeforeWrap small).symm ▸ Nat.lt_of_lt_of_le before
        (domain.resolve_left (Nat.not_le_of_gt forward))

/-- A wrapping fold visits the last machine address before reaching its independent
endpoint. An unwrapped fold has the same address interval as the for-in worker. -/
public theorem foldReadDomain (xs : ByteArray) (i stop : USize) :
    (∀ k < foldCount i stop, (i.toNat + k) % USize.size < xs.size) ↔
      (if i.toNat ≤ stop.toNat then stop.toNat ≤ i.toNat ∨ stop.toNat ≤ xs.size
       else USize.size ≤ xs.size) := by
  by_cases forward : i.toNat ≤ stop.toNat
  · have count : foldCount i stop = stop.toNat - i.toNat := ite_eq_left forward
    rw [count, ite_eq_left forward]
    exact forInReadDomain xs i stop
  · have count : foldCount i stop = USize.size - i.toNat + stop.toNat := ite_eq_right forward
    rw [count, ite_eq_right forward]
    constructor
    · intro reads
      exact boundOfLastRead i.toNat_lt_size (Nat.le_refl _) fun k step =>
        reads k (Nat.lt_of_lt_of_le step (Nat.le_add_right _ _))
    · intro domain k _
      exact Nat.lt_of_lt_of_le (Nat.mod_lt _ USize.size_pos) domain

private def covers (xs : ByteArray) (i : USize) : Nat → Prop
  | 0 => True
  | n + 1 => i.toNat < xs.size ∧ covers xs (i + 1) n

private theorem coversLinear (xs : ByteArray) (fuel : Nat) (i : USize)
    (size : i.toNat + fuel ≤ xs.size) (word : i.toNat + fuel ≤ USize.size) : covers xs i fuel := by
  induction fuel generalizing i with
  | zero => trivial
  | succ n ih =>
    refine ⟨Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_add_right _ _)) size, ?_⟩
    cases n with
    | zero => trivial
    | succ k =>
      have fits : i.toNat + 1 < USize.size := Nat.lt_of_lt_of_le
        (Nat.succ_lt_succ (Nat.lt_succ_of_le (Nat.le_add_right _ k))) word
      have one : (1 : USize).toNat = 1 := addressBeforeWrap (show 1 < USize.size from by
        cases USize.size_eq with
        | inl e => rw [e]; decide
        | inr e => rw [e]; decide)
      have next : (i + 1).toNat = i.toNat + 1 := (USize.toNat_add i 1).trans
        ((congrArg (fun n => (i.toNat + n) % USize.size) one).trans (addressBeforeWrap fits))
      apply ih
      · rw [next, Nat.add_right_comm i.toNat 1]; exact size
      · rw [next, Nat.add_right_comm i.toNat 1]; exact word

private theorem coversWord {xs : ByteArray} (h : USize.size ≤ xs.size) (n : Nat) (i : USize) :
    covers xs i n := by
  induction n generalizing i with
  | zero => trivial
  | succ n ih => exact ⟨Nat.lt_of_lt_of_le i.toNat_lt_size h, ih (i + 1)⟩

private theorem coversForIn {xs : ByteArray} {i stop : USize}
    (h : stop.toNat ≤ i.toNat ∨ stop.toNat ≤ xs.size) : covers xs i (stop.toNat - i.toNat) := by
  cases Nat.lt_or_ge i.toNat stop.toNat with
  | inr done => rw [emptyDistance done]; trivial
  | inl more =>
    have endPos := intervalEnd (Nat.le_of_lt more)
    exact coversLinear xs _ i (endPos.symm ▸ h.resolve_left (Nat.not_le_of_gt more))
      (endPos.symm ▸ Nat.le_of_lt stop.toNat_lt_size)

section
variable {p q : ByteArray → USize → UInt8} {xs : ByteArray}
variable (same : ∀ (i : USize), i.toNat < xs.size → p xs i = q xs i)

include same
private theorem forInScan_eq {β : Type v} {m : Type v → Type w} [Monad m]
    (f : UInt8 → β → m (ForInStep β)) (fuel : Nat) (i : USize) (h : covers xs i fuel) :
    forInWith.scan p xs f fuel i = forInWith.scan q xs f fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    change (fun b => f (p xs i) b >>= fun s => match s with
      | .done c => pure c
      | .yield c => forInWith.scan p xs f n (i + 1) c) = _
    rw [same i h.1, ih (i + 1) h.2]
    rfl

private theorem foldScan_eq {β : Type v} {m : Type v → Type w} [Monad m]
    (f : β → UInt8 → m β) (fuel : Nat) (i : USize) (h : covers xs i fuel) :
    foldWith.scan p f xs fuel i = foldWith.scan q f xs fuel i := by
  induction fuel generalizing i with
  | zero => rfl
  | succ n ih =>
    change (fun b => f b (p xs i) >>= fun c => foldWith.scan p f xs n (i + 1) c) = _
    rw [same i h.1, ih (i + 1) h.2]
    rfl

/-- Any two total extensions of the same in-bounds byte reader preserve the entire
for-in action on its read domain, including callbacks that exit early. -/
public theorem forIn_eq_on_read_domain {β : Type v} {m : Type v → Type w} [Monad m]
    (f : UInt8 → β → m (ForInStep β)) (stop i : USize)
    (h : stop.toNat ≤ i.toNat ∨ stop.toNat ≤ xs.size) :
    @forInWith p β m _ xs f stop i = @forInWith q β m _ xs f stop i :=
  forInScan_eq same f _ i (coversForIn h)

/-- The fold agrees as a function of its initial accumulator through the complete
word interval, including a wrap when all word addresses are valid. -/
public theorem fold_eq_on_read_domain {β : Type v} {m : Type v → Type w} [Monad m]
    (f : β → UInt8 → m β) (i stop : USize)
    (h : if i.toNat ≤ stop.toNat then stop.toNat ≤ i.toNat ∨ stop.toNat ≤ xs.size
         else USize.size ≤ xs.size) : @foldWith p β m _ f xs i stop = @foldWith q β m _ f xs i stop := by
  apply foldScan_eq same
  unfold foldCount
  by_cases forward : i.toNat ≤ stop.toNat
  · rw [ite_eq_left forward] at h ⊢
    exact coversForIn h
  · rw [ite_eq_right forward] at h ⊢
    exact coversWord h _ _

end

/-- The same index and empty array distinguish two total extensions through both
original callback types. Both underlying readers agree with every in-bounds read. -/
public theorem distinctTotalExtensions {a b : UInt8} (different : a ≠ b) :
    ∃ (p q : ByteArray → USize → UInt8) (stop : USize), stop.toNat = 1 ∧
      (∀ (xs : ByteArray) (i : USize) (h : i.toNat < xs.size),
        p xs i = xs.uget i h ∧ q xs i = xs.uget i h) ∧
      @forInWith p UInt8 Id _ ByteArray.empty (fun byte _ => .done byte) stop 0 0 ≠
        @forInWith q UInt8 Id _ ByteArray.empty (fun byte _ => .done byte) stop 0 0 ∧
      @foldWith p UInt8 Id _ (fun _ byte => byte) ByteArray.empty 0 stop 0 ≠
        @foldWith q UInt8 Id _ (fun _ byte => byte) ByteArray.empty 0 stop 0 :=
  ⟨readWithDefault a, readWithDefault b, last, rfl,
    fun xs i h => ⟨readWithDefault_inBounds a xs i h, readWithDefault_inBounds b xs i h⟩,
    different, different⟩

open Lean Meta

private partial def readArgs? (body : IR.FnBody) : Option (Array IR.Arg) :=
  match body with
  | .vdecl _ .uint8 (.fap `ByteArray.uget args) _ => some args
  | _ => if body.isTerminal then none else readArgs? body.body

private partial def guardedRead (body : IR.FnBody) (test yes : Name)
    (testArgs readArgs : Array IR.Arg) : Bool :=
  match body with
  | .vdecl x .uint8 (.fap called args) (.case `UInt8 y .uint8 branches) =>
    match branches with
    | #[.ctor whenFalse first, .ctor whenTrue second] =>
      x == y && called == test && args == testArgs &&
        whenFalse.name == `Bool.false && whenTrue.name == `Bool.true &&
        readArgs? first == (if yes == `Bool.false then some readArgs else none) &&
        readArgs? second == (if yes == `Bool.true then some readArgs else none)
    | _ => false
  | _ => !body.isTerminal && guardedRead body.body test yes testArgs readArgs

private def checkNativeReads : MetaM Unit := do
  let env ← getEnv
  let some (.extern _ params .uint8 ⟨[.standard `all entry]⟩) := IR.findEnvDecl env `ByteArray.uget
    | throwError "missing byte-array machine-word read"
  unless entry == "lean_byte_array_uget" && params.map (fun p => (p.ty, p.borrow)) ==
      #[(.object, true), (.usize, false), (.erased, false)] do
    throwError "unexpected native byte read signature for {entry}"
  for (worker, indexed) in [(`ByteArray.forInUnsafe.loop, true), (`ByteArray.foldlMUnsafe.fold, false)] do
    let inner := worker ++ `_redArg
    let some wrapper := IR.findEnvDecl env worker | throwError "missing native wrapper {worker}"
    let some (.fdecl _ params _ body _) := IR.findEnvDecl env inner | throwError "missing native loop {inner}"
    let #[_, arrayOrCallback, callbackOrArray, a, b, _] := params | throwError "unexpected parameters of {inner}"
    let (array, cursor, stop, test, readBranch) := if indexed then
      (arrayOrCallback, b, a, `USize.decLt, `Bool.true) else (callbackOrArray, a, b, `USize.decEq, `Bool.false)
    unless (IR.collectUsedDecls env [wrapper]).contains inner && guardedRead body test readBranch
        #[.var cursor.x, .var stop.x] #[.var array.x, .var cursor.x, .erased] do
      throwError "unexpected guarded machine-word read in {worker}"

run_meta checkNativeReads

private def first : USize := USize.ofFin ⟨0, USize.size_pos⟩

private def firstByte (run : type_of% @ByteArray.forInUnsafe.loop.{0,0}) (stop : USize) : UInt8 :=
  @run UInt8 Id _ ByteArray.empty (fun byte _ => ForInStep.done byte) stop first 0

private def foldByte (run : type_of% @ByteArray.foldlMUnsafe.fold.{0,0}) (stop : USize) : UInt8 :=
  Except.casesOn (motive := fun _ => UInt8)
    (@run UInt8 (Except UInt8) _ (fun _ byte => .error byte) ByteArray.empty first stop 0) id id

private def observeEmptyRead (official : Environment) (workerName : Name) : MetaM Expr := do
  let name := if workerName == `ByteArray.forInUnsafe.loop then ``firstByte else ``foldByte
  let probe ← getConstInfo name
  let worker := mkConst workerName [0, 0]
  let call := fun stop => deltaExpand (probe.value!.beta #[worker, mkConst stop])
    (fun n => n == ``first || n == ``last) (allowOpaque := true)
  let done ← call ``first
  unless Kernel.isDefEqGuarded official {} done (mkApp (mkConst `UInt8.ofNat) (mkNatLit 0)) do
    throwError "zero-stop {workerName} did not return its initial byte"
  call ``last

/-- The first callback returns the read byte immediately, using a completed step
or an exception. Both stop-one observations have a False recursor at their head. -/
private def checkEmptyReads : MetaM Unit := do
  let official ← importModules #[{module := `Init.Data.ByteArray.Basic}, {module := `Init.Data.UInt.Lemmas}]
    {} (level := .exported)
  let byte := fun n => mkApp (mkConst `UInt8.ofNat) (mkNatLit n)
  for workerName in [`ByteArray.forInUnsafe.loop, `ByteArray.foldlMUnsafe.fold] do
    let read ← observeEmptyRead official workerName
    let reduced ← ofExceptKernelException (Kernel.whnf official {} read)
    unless reduced.isAppOfArity `False.rec 3 do
      throwError "unexpected empty-read reduction of {workerName}: {reduced.getAppFn}"
    let refutation := reduced.getAppArgs[1]!
    let type ← withEnv official (inferType refutation)
    unless Kernel.isDefEqGuarded official {} type (mkConst `False) &&
        refutation.getUsedConstants.contains `lcProof do
      throwError "the {workerName} empty read does not expose the impossible bound"
    let some invalid := refutation.find? (·.isAppOfArity `lcProof 1)
      | throwError "missing bounds proof in the empty-read observation"
    let bound := invalid.appArg!
    let closedBound := mkApp2 (mkConst `Nat.lt) (mkRawNatLit 0) (mkRawNatLit 0)
    unless Kernel.isDefEqGuarded official {} bound closedBound do
      throwError "the bound in the empty-read observation of {workerName} is not 0 < 0"
    -- Replace every occurrence, including the proof embedded in the motive of False.rec.
    withLocalDeclD `bound closedBound fun h => do
      let ctx ← getLCtx
      let result := reduced.replace fun t => if t.equal invalid then some h else none
      let argument := result.getAppArgs[1]!
      let resultType ← ofExceptKernelException (Kernel.check official ctx result)
      let argumentType ← ofExceptKernelException (Kernel.check official ctx argument)
      unless !result.getUsedConstants.contains `lcProof && argument.containsFVar h.fvarId! &&
          Kernel.isDefEqGuarded official ctx resultType (mkConst `UInt8) &&
          Kernel.isDefEqGuarded official ctx argumentType (mkConst `False) &&
          Kernel.isDefEqGuarded official ctx result read do
        throwError "abstracting the exact bound did not reconstruct the public {workerName} observation"
      let required ← mkArrow closedBound (mkConst `False)
      let env ← getEnv
      let name := `OmegaChecks.InitBoundaries.ByteArrayReads.emptyReadRefutation
      let safe (body : Expr) := env.toKernelEnv.addDeclCore 0 1000 (.thmDecl {
        name, levelParams := [], type := required, value := body, all := [name] }) none
      let witness ← mkLambdaFVars #[h] argument
      let retainingUnsafe ← mkLambdaFVars #[h] refutation
      unless (safe witness).isOk && !(safe retainingUnsafe).isOk do
        throwError "safe checking did not distinguish the supplied bound from lcProof in {workerName}"
    for n in [:256] do
      if Kernel.isDefEqGuarded official {} reduced (byte n) then
        throwError "{workerName} computes literal byte {n} on the empty array"

run_meta checkEmptyReads

/-- A checked logical major premise for an empty-read reduction would supply all sorts. -/
public def eliminateEmptyRead (major : False) : type_of% @sorryAx.{u} := fun _ _ => False.elim major

/-- Read the closed major premise from the public observation. In either kernel,
every application of this recursor requires a proof of its empty inductive. -/
public def certifyEmptyMajor (visible full witnesses : Environment) (source : ConstantInfo) : MetaM Unit := do
  let name := source.name
  unless [`ByteArray.forInUnsafe.loop, `ByteArray.foldlMUnsafe.fold].contains name && source.isUnsafe &&
      visible.getModuleIdxFor? name == visible.getModuleIdx? `Init.Data.ByteArray.Basic &&
      (visible.find? name).any (fun ci => ci.type.equal source.type && ci.value?.isSome) do
    throwError "missing public unsafe byte worker {name}"
  let read ← observeEmptyRead visible name
  let value ← ofExceptKernelException (Kernel.whnf visible {} read)
  let recName := `False.rec
  let some (.recInfo kernelRec) := visible.find? recName | throwError "missing public False recursor"
  unless value.isAppOfArity recName 3 && kernelRec.getMajorIdx == 1 do
    throwError "missing False major from public observation of {name}"
  let major := value.getAppArgs[kernelRec.getMajorIdx]!
  let observed := Declaration.defnDecl {
    name := `OmegaChecks.InitBoundaries.ByteArrayReads.pinnedEmptyMajor
    levelParams := []
    value := major
    type := mkConst `False
    hints := .opaque
    safety := .unsafe }
  unless !major.hasFVar && !major.hasLooseBVars && (visible.toKernelEnv.addDeclCore 0 1000 observed none).isOk &&
      !(Kernel.check visible {} major).isOk do
    throwError "the public empty-read major of {name} must typecheck at False only with its pinned unsafe dependency"
  let some (.recInfo strictRec) := full.find? (InitKernelPort.portName recName) | throwError "missing strict False recursor"
  let some (.inductInfo empty) := full.find? (InitKernelPort.portName `False) | throwError "missing strict False"
  unless empty.ctors.isEmpty && strictRec.all == [empty.name] && strictRec.getMajorIdx == 1 &&
      strictRec.type.bindingBody!.bindingDomain!.isConstOf empty.name &&
      Kernel.isDefEqGuarded full {} strictRec.type (InitKernelPort.translate InitKernelPort.portName kernelRec.type) do
    throwError "the strict recursor has a different major premise"
  let witness := ``eliminateEmptyRead
  let kernel ← OmegaChecks.InitPort.restoreEvidence witnesses full.toKernelEnv witness
  let some restored := kernel.find? (InitKernelPort.portName witness) | throwError "missing strict empty-read decoder"
  let some ax := visible.find? `sorryAx | throwError "missing pinned sorryAx type"
  let expected := InitKernelPort.translate InitKernelPort.portName (ax.type.instantiateLevelParams ax.levelParams
    (restored.levelParams.map Level.param))
  unless restored.type.isForall && restored.type.bindingDomain!.isConstOf empty.name &&
      Kernel.isDefEqGuarded (Environment.ofKernelEnv kernel) {} restored.type.bindingBody! expected do
    throwError "the strict empty-read major does not imply the pinned sorryAx type"
  discard <| OmegaChecks.InitPort.replayStrict kernel #[restored.name, strictRec.name]

/-- Recover the bound and its branch condition from the worker's own uget call and
match them against the zero-axiom empty-array counterexample. -/
public def readAxiom (witnesses : Environment) (source : ConstantInfo) : MetaM Name := do
  let indexed := source.name == `ByteArray.forInUnsafe.loop
  let .defnInfo d := source | throwError "expected a byte array worker"
  unless (indexed || d.name == `ByteArray.foldlMUnsafe.fold) && d.safety == .unsafe do
    throwError "unexpected byte array worker {source.name}"
  lambdaTelescope d.value fun xs body => do
    unless xs.size == 8 && body.isAppOfArity `ite 5 do throwError "unexpected byte array loop guard"
    let args := body.getAppArgs
    let branch := args[if indexed then 3 else 4]!
    let other := args[if indexed then 4 else 3]!
    let some read := branch.find? (·.isAppOfArity `ByteArray.uget 3)
      | throwError "expected a byte array read"
    unless (other.find? (·.isAppOfArity `ByteArray.uget 3)).isNone && read.appArg!.isAppOfArity `lcProof 1 do
      throwError "unexpected guard or proof of byte array read"
    let array := xs[if indexed then 3 else 4]!
    let i := xs[if indexed then 6 else 5]!
    let stop := xs[if indexed then 5 else 6]!
    unless read.getAppArgs[0]! == array && read.getAppArgs[1]! == i do
      throwError "unexpected byte array read arguments"
    let test := if indexed then args[1]! else mkNot args[1]!
    let bound := ← mkArrow test read.appArg!.appArg!
    let law ← mkForallFVars (if indexed then #[array, stop, i] else #[array, i, stop]) bound
    let name := if indexed then ``noForInBound else ``noFoldBranchBound
    let some proof := witnesses.find? name | throwError "missing bound refutation {name}"
    unless proof.type.isForall && proof.type.bindingBody!.isConstOf `False &&
        Kernel.isDefEqGuarded (← getEnv) {} proof.type.bindingDomain! law do
      throwError "byte array branch differs from {name}"
    return `lcProof

end OmegaChecks.InitBoundaries.ByteArrayReads
