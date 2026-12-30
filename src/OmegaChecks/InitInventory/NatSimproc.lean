module
public import Init.Data.Nat.Simproc
public import OmegaChecks.InitPort.StrictReplay
public import OmegaChecks.InitInventory.EqualityNormalization
import all OmegaChecks.InitInventory.EqualityNormalization
public import OmegaChecks.InitInventory.OrderedAlgebra
import all OmegaChecks.InitInventory.OrderedAlgebra
public import OmegaChecks.InitInventory.NatOffsetReflection
import all OmegaChecks.InitInventory.NatOffsetReflection

/-! Boolean forms and proposition equality boundaries for pinned natural-number offset rewrites. -/

public section
namespace OmegaChecks.InitBoundaries.NatSimproc

private theorem extend (x : Nat) {a b : Nat} (h : a ≤ b) : x + b = (x + (b - a)) + a :=
  ((Nat.add_assoc ..).trans (congrArg (x + ·) (Nat.sub_add_cancel h))).symm

theorem addEqAddLE (a c : Nat) {b d : Nat} (h : b ≤ d) :
    decide (a + b = c + d) = decide (a = c + (d - b)) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [extend c h]
  exact Nat.add_right_cancel_iff

theorem addEqAddGE (a c : Nat) {b d : Nat} (h : d ≤ b) :
    decide (a + b = c + d) = decide (a + (b - d) = c) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [extend a h]
  exact Nat.add_right_cancel_iff

theorem addLEAddLE (a c : Nat) {b d : Nat} (h : b ≤ d) :
    decide (a + b ≤ c + d) = decide (a ≤ c + (d - b)) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [extend c h]
  exact Nat.add_le_add_iff_right

theorem addLEAddGE (a c : Nat) {b d : Nat} (h : d ≤ b) :
    decide (a + b ≤ c + d) = decide (a + (b - d) ≤ c) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [extend a h]
  exact Nat.add_le_add_iff_right

theorem addEqGT (a : Nat) {b c : Nat} (h : c < b) : decide (a + b = c) = false :=
  decide_eq_false (Nat.ne_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_left ..)))

theorem eqAddGT {a : Nat} (b : Nat) {c : Nat} (h : a < c) : decide (a = b + c) = false :=
  decide_eq_false (Nat.ne_of_lt (Nat.lt_of_lt_of_le h (Nat.le_add_left ..)))

private theorem strip {b c : Nat} (h : b ≤ c) : c = c - b + b := (Nat.sub_add_cancel h).symm

theorem addEqLE (a : Nat) {b c : Nat} (h : b ≤ c) :
    decide (a + b = c) = decide (a = c - b) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [strip h]
  exact Nat.add_right_cancel_iff

theorem eqAddLE {a : Nat} (b : Nat) {c : Nat} (h : c ≤ a) :
    decide (a = b + c) = decide (b = a - c) := by
  apply decide_eq_decide.mpr
  conv => lhs; rw [strip h]
  exact Nat.add_right_cancel_iff.trans eq_comm

theorem addLELE (a : Nat) {b c : Nat} (h : b ≤ c) :
    decide (a + b ≤ c) = decide (a ≤ c - b) :=
  decide_eq_decide.mpr (Nat.le_sub_iff_add_le h).symm

theorem addLEGT (a : Nat) {b c : Nat} (h : c < b) : decide (a + b ≤ c) = false :=
  decide_eq_false (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_left ..)))

theorem leAddLE (a : Nat) {b c : Nat} (h : a ≤ c) : decide (a ≤ b + c) = true :=
  decide_eq_true (Nat.le_trans h (Nat.le_add_left ..))

theorem leAddGE (a : Nat) {b c : Nat} (_ : c ≤ a) :
    decide (a ≤ b + c) = decide (a - c ≤ b) :=
  decide_eq_decide.mpr Nat.sub_le_iff_le_add.symm

open Lean InitKernelPort OmegaChecks.InitPort in
def replay (source strict : Environment) : IO Unit := do
  let roots := #[``addEqAddLE, ``addEqAddGE, ``addLEAddLE, ``addLEAddGE,
    ``addEqGT, ``eqAddGT, ``addEqLE, ``eqAddLE, ``addLELE, ``addLEGT, ``leAddLE, ``leAddGE]
  let mut kernel := strict.toKernelEnv
  for name in roots do kernel ← restoreEvidence source kernel name
  discard <| replayStrict kernel (roots.map portName)


namespace PropositionOffsets

open ConstructorNormalization NaturalCancellation

/- The two pinned high-level cancellation bodies reach propext. Use primitive
   successor subtraction, including in the argument that recovers cancellation. -/
private theorem peel (x n : Nat) : x + n - n = x := by
  induction n with
  | zero => rfl
  | succ n ih => exact (Nat.succ_sub_succ_eq_sub (x + n) n).trans ih

private theorem restore {x k : Nat} (h : k ≤ x) : x - k + k = x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    cases x with
    | zero => exact False.elim (Nat.not_succ_le_zero k h)
    | succ x =>
      exact congrArg Nat.succ
        ((congrArg (fun t : Nat => t + k) (Nat.succ_sub_succ_eq_sub x k)).trans
          (@ih x (Nat.le_of_succ_le_succ h)))

private theorem extendRight (x : Nat) {i j : Nat} (h : i ≤ j) :
    x + j = (x + (j - i)) + i :=
  ((Nat.add_assoc x (j - i) i).trans (congrArg (fun t : Nat => x + t) (restore h))).symm

private theorem cancelLe (step : SuccLeEq) (k x y : Nat) :
    (x + k ≤ y + k) = (x ≤ y) := by
  induction k with
  | zero => rfl
  | succ k ih => exact (step (x + k) (y + k)).trans ih

/- Equality cancellation. An offset of one suffices to recover the successor rule. -/
theorem addEqAddLEIff : (type_of% @Nat.Simproc.add_eq_add_le) ↔ AddCancel := by
  constructor
  · intro rule
    exact addCancelOfSucc (fun x y => @rule x y 1 1 (Nat.le_refl 1))
  · intro cancel a c b d h
    exact (congrArg (fun t : Nat => a + b = t) (extendRight c h)).trans
      (cancel b a (c + (d - b)))

theorem addEqAddGEIff : (type_of% @Nat.Simproc.add_eq_add_ge) ↔ AddCancel := by
  constructor
  · intro rule
    exact addCancelOfSucc (fun x y => @rule x y 1 1 (Nat.le_refl 1))
  · intro cancel a c b d h
    exact (congrArg (fun t : Nat => t = c + d) (extendRight a h)).trans
      (cancel d (a + (b - d)) c)

theorem addEqLEIff : (type_of% @Nat.Simproc.add_eq_le) ↔ AddCancel := by
  constructor
  · intro rule n x y
    exact (@rule x n (y + n) (Nat.le_add_left n y)).trans
      (congrArg (fun t : Nat => x = t) (peel y n))
  · intro cancel a b c h
    exact (congrArg (fun t : Nat => a + b = t) (restore h).symm).trans
      (cancel b a (c - b))

def NatSwap : Prop := ∀ x y : Nat, (x = y) = (y = x)

/-- This orientation requires both cancellation and exchange of the operands. -/
def SwappedCancellation : Prop := AddCancel ∧ NatSwap

/-- Zero offset recovers the exchange of the two operands in this orientation. -/
theorem eqAddLEIff : (type_of% @Nat.Simproc.eq_add_le) ↔ SwappedCancellation := by
  constructor
  · intro rule
    have swap : NatSwap := fun x y => @rule x y 0 (Nat.zero_le x)
    refine ⟨?_, swap⟩
    intro n x y
    exact (@rule (x + n) y n (Nat.le_add_left n x)).trans
      ((congrArg (fun t : Nat => y = t) (peel x n)).trans (swap y x))
  · rintro ⟨cancel, swap⟩ a b c h
    exact (congrArg (fun t : Nat => t = b + c) (restore h).symm).trans
      ((cancel c (a - c) b).trans (swap (a - c) b))

/- The two negative equalities have opposite orientations. -/
def FalseWhenGT : Prop := ∀ x y : Nat, y < x → (x = y) = False
def FalseWhenLT : Prop := ∀ x y : Nat, x < y → (x = y) = False

theorem addEqGTIff : (type_of% @Nat.Simproc.add_eq_gt) ↔ FalseWhenGT := by
  constructor
  · intro rule x y h
    exact (congrArg (fun t : Nat => t = y) (Nat.zero_add x).symm).trans (@rule 0 x y h)
  · intro neg a b c h
    exact neg (a + b) c (Nat.lt_of_lt_of_le h (Nat.le_add_left b a))

theorem eqAddGTIff : (type_of% @Nat.Simproc.eq_add_gt) ↔ FalseWhenLT := by
  constructor
  · intro rule x y h
    exact (congrArg (fun t : Nat => x = t) (Nat.zero_add y).symm).trans (@rule x 0 y h)
  · intro neg a b c h
    exact neg a (b + c) (Nat.lt_of_lt_of_le h (Nat.le_add_left c b))

/- Four order-preserving rewrites share the successor cancellation principle. -/
theorem addLEAddLEIff : (type_of% @Nat.Simproc.add_le_add_le) ↔ SuccLeEq := by
  constructor
  · exact fun rule x y => @rule x y 1 1 (Nat.le_refl 1)
  · intro step a c b d h
    exact (congrArg (fun t : Nat => a + b ≤ t) (extendRight c h)).trans
      (cancelLe step b a (c + (d - b)))

theorem addLEAddGEIff : (type_of% @Nat.Simproc.add_le_add_ge) ↔ SuccLeEq := by
  constructor
  · exact fun rule x y => @rule x y 1 1 (Nat.le_refl 1)
  · intro step a c b d h
    exact (congrArg (fun t : Nat => t ≤ c + d) (extendRight a h)).trans
      (cancelLe step d (a + (b - d)) c)

theorem addLELEIff : (type_of% @Nat.Simproc.add_le_le) ↔ SuccLeEq := by
  constructor
  · intro rule x y
    exact (@rule x 1 (y + 1) (Nat.le_add_left 1 y)).trans
      (congrArg (fun t : Nat => x ≤ t) (peel y 1))
  · intro step a b c h
    exact (congrArg (fun t : Nat => a + b ≤ t) (restore h).symm).trans
      (cancelLe step b a (c - b))

theorem leAddGEIff : (type_of% @Nat.Simproc.le_add_ge) ↔ SuccLeEq := by
  constructor
  · intro rule x y
    exact (@rule (x + 1) y 1 (Nat.le_add_left 1 x)).trans
      (congrArg (fun t : Nat => t ≤ y) (peel x 1))
  · intro step a b c h
    exact (congrArg (fun t : Nat => t ≤ b + c) (restore h).symm).trans
      (cancelLe step c (a - c) b)

/- Reuse the two principles shared by the six positive and five negative Grind rules. -/
theorem addLEGTIff : (type_of% @Nat.Simproc.add_le_gt) ↔ NatOffsetReflection.Negative := by
  constructor
  · intro rule x y h
    exact (congrArg (fun t : Nat => t ≤ y) (Nat.zero_add x).symm).trans
      (@rule 0 x y (Nat.gt_of_not_le h))
  · intro neg a b c h
    exact neg (a + b) c (Nat.not_le_of_gt (Nat.lt_of_lt_of_le h (Nat.le_add_left b a)))

theorem leAddLEIff : (type_of% @Nat.Simproc.le_add_le) ↔ NatOffsetReflection.Positive := by
  constructor
  · intro rule x y h
    exact (congrArg (fun t : Nat => x ≤ t) (Nat.zero_add y).symm).trans (@rule x 0 y h)
  · intro pos a b c h
    exact pos a (b + c) (Nat.le_trans h (Nat.le_add_left c b))

open Lean InitKernelPort OmegaChecks.InitPort in
/-- Verify the complete pinned statement and replay each translated equivalence
in an empty kernel before recording its condition in the inventory. -/
def replayEquivalences (official source strict : Environment) : IO (NameMap (Name × Name)) := do
  let owner := `Init.Data.Nat.Simproc
  let some ownerIdx := official.getModuleIdx? owner
    | throw <| IO.userError s!"missing pinned module {owner}"
  let some witnessOwner := source.getModuleIdx? `OmegaChecks.InitInventory.NatSimproc
    | throw <| IO.userError "missing NatSimproc witness module"
  let entries : List (Name × Name × Name) := [
    (``Nat.Simproc.add_eq_gt, ``FalseWhenGT, ``addEqGTIff),
    (``Nat.Simproc.eq_add_gt, ``FalseWhenLT, ``eqAddGTIff),
    (``Nat.Simproc.add_eq_add_le, ``AddCancel, ``addEqAddLEIff),
    (``Nat.Simproc.add_eq_add_ge, ``AddCancel, ``addEqAddGEIff),
    (``Nat.Simproc.add_eq_le, ``AddCancel, ``addEqLEIff),
    (``Nat.Simproc.eq_add_le, ``SwappedCancellation, ``eqAddLEIff),
    (``Nat.Simproc.add_le_add_le, ``SuccLeEq, ``addLEAddLEIff),
    (``Nat.Simproc.add_le_add_ge, ``SuccLeEq, ``addLEAddGEIff),
    (``Nat.Simproc.add_le_le, ``SuccLeEq, ``addLELEIff),
    (``Nat.Simproc.add_le_gt, ``NatOffsetReflection.Negative, ``addLEGTIff),
    (``Nat.Simproc.le_add_le, ``NatOffsetReflection.Positive, ``leAddLEIff),
    (``Nat.Simproc.le_add_ge, ``SuccLeEq, ``leAddGEIff)]
  let mut verified : NameMap (Name × Name) := {}
  for (name, condition, witness) in entries do
    let some (.thmInfo rule) := official.find? name
      | throw <| IO.userError s!"missing pinned Nat offset theorem {name}"
    let some (.thmInfo proof) := source.find? witness
      | throw <| IO.userError s!"missing Nat offset witness {witness}"
    unless official.getModuleIdxFor? name == some ownerIdx &&
        source.getModuleIdxFor? witness == some witnessOwner &&
        rule.levelParams.isEmpty && proof.levelParams.isEmpty do
      throw <| IO.userError s!"unexpected Nat offset owner or universe for {name}"
    let expected := mkApp2 (mkConst ``Iff) rule.type (mkConst condition)
    unless (Kernel.check source {} expected).isOk &&
        Kernel.isDefEqGuarded source {} proof.type expected do
      throw <| IO.userError s!"incorrect Nat offset equivalence for {name}"
    let kernel ← restoreEvidence source strict.toKernelEnv witness
    let root := portName witness
    let some (.thmInfo translated) := kernel.find? root
      | throw <| IO.userError s!"missing strict proof {root}"
    unless Kernel.isDefEqGuarded (Environment.ofKernelEnv kernel) {} translated.type
        (translate portName expected) do
      throw <| IO.userError s!"incorrect strict Nat offset equivalence for {name}"
    let count ← replayStrict kernel #[root]
    IO.println s!"Replayed {owner}/{name} equivalent to {condition}: {count} declarations, zero axioms."
    verified := verified.insert name (condition, witness)
  return verified

end PropositionOffsets
end OmegaChecks.InitBoundaries.NatSimproc
