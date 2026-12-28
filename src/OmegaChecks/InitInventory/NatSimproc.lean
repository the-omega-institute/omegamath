module
public import Init.Data.Nat.Simproc
public import OmegaChecks.InitPort.StrictReplay

/-! Boolean forms of the pinned natural-number offset rewrites. -/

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

end OmegaChecks.InitBoundaries.NatSimproc
