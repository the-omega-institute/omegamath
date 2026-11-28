module
public import OmegaChecks.InitInventory.EnvelopeProjection
import all OmegaChecks.InitInventory.EnvelopeProjection
public import OmegaChecks.InitInventory.OrderedAlgebra
import all OmegaChecks.InitInventory.OrderedAlgebra
public import Init.GrindInstances.Ring.Int
import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.StrictReplay

/-! The first coordinate orders integer pairs strictly. At equal first coordinates
the weak comparison can forget the second coordinate when a proposition holds.

The two-world model tests the nonnegative product, signed square, linear square
and sum-of-squares consequences in `WeakRingOrder.witnesses` for the ten
`Init.Grind.Ordered.Ring` declarations. It uses the pinned ring interface and
the forced order laws at both worlds. Excluded middle for offset comparison
also has a direct, bidirectional reduction at universe zero. -/

open Lean.Grind Std
namespace OmegaChecks.InitBoundaries.WeakRingComparison

public abbrev R := Int × Int
attribute [local instance] EnvelopeProjection.productRing Ring.zsmul

@[expose] public def compare (p : Prop) (a b : R) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧ (b.2 ≤ a.2 ∨ p)

private theorem compareRefl (p : Prop) (a : R) : compare p a a :=
  .inr ⟨rfl, .inl (Int.le_refl _)⟩

private theorem compareTrans {p : Prop} {a b c : R}
    (h : compare p a b) (k : compare p b c) : compare p a c := by
  rcases h with h | ⟨ab, h⟩ <;> rcases k with k | ⟨bc, k⟩
  · exact .inl (Int.lt_trans h k)
  · exact .inl (bc ▸ h)
  · exact .inl (ab ▸ k)
  · refine .inr ⟨ab.trans bc, ?_⟩
    exact h.elim (fun h => k.imp_left (fun k => Int.le_trans k h)) Or.inr

private theorem compareTotal (p : Prop) (a b : R) : compare p a b ∨ compare p b a := by
  rcases Int.lt_trichotomy a.1 b.1 with h | h | h
  · exact .inl (.inl h)
  · cases Int.le_total b.2 a.2 with
    | inl k => exact .inl (.inr ⟨h, .inl k⟩)
    | inr k => exact .inr (.inr ⟨h.symm, .inl k⟩)
  · exact .inr (.inl h)

private theorem compareAdd (p : Prop) (a b c : R) :
    compare p a b ↔ compare p (a+c) (b+c) := by
  constructor
  · rintro (h | ⟨h, k⟩)
    · exact .inl (Int.add_lt_add_right h _)
    · exact .inr ⟨congrArg (· + c.1) h, k.imp_left (fun h => Int.add_le_add_right h _)⟩
  · rintro (h | ⟨h, k⟩)
    · exact .inl (Int.lt_of_add_lt_add_right h)
    · have same := Int.le_antisymm (Int.le_of_add_le_add_right (Int.le_of_eq h))
        (Int.le_of_add_le_add_right (Int.le_of_eq h.symm))
      exact .inr ⟨same, k.imp_left Int.le_of_add_le_add_right⟩

@[instance_reducible] private def weak (p : Prop) : LE R := ⟨compare p⟩
@[instance_reducible] private def strict : LT R := ⟨fun a b => a.1 < b.1⟩

private theorem linear (p : Prop) : @IsLinearPreorder R (weak p) := by
  letI := weak p
  exact { le_refl := compareRefl p, le_trans := fun _ _ _ => compareTrans, le_total := compareTotal p }

private theorem lawful {p : Prop} (dense : ¬¬p) : @LawfulOrderLT R strict (weak p) := by
  letI := weak p
  letI := strict
  refine ⟨fun a b => ?_⟩
  change a.1 < b.1 ↔ compare p a b ∧ ¬ compare p b a
  constructor
  · intro h
    exact ⟨.inl h, fun r => r.elim (Int.lt_asymm h) (fun eq => Int.lt_irrefl _ (eq.1 ▸ h))⟩
  · rintro ⟨h, no⟩
    exact h.elim id (fun k => False.elim (dense fun hp => no (.inr ⟨k.1.symm, .inr hp⟩)))

private theorem ordered (p : Prop) :
    letI := weak p; letI := strict; letI := linear p; OrderedRing R := by
  letI := weak p
  letI := strict
  letI := linear p
  exact { add_le_left_iff := fun c => compareAdd p _ _ c,
          zero_lt_one := Int.zero_lt_one,
          mul_lt_mul_of_pos_left := fun h k => Int.mul_lt_mul_of_pos_left h k,
          mul_lt_mul_of_pos_right := fun h k => Int.mul_lt_mul_of_pos_right h k }

/-- Stability of the weak comparison on linearly preordered rings eliminates double negation. -/
public theorem eliminateDoubleNegation (stable : WeakRingOrder.StableRingLE.{0}) (p : Prop)
    (dense : ¬¬p) : p := by
  letI := weak p
  letI := strict
  letI := linear p
  letI := lawful dense
  letI := ordered p
  let a : R := (0, 0)
  let b : R := (0, 1)
  have k : compare p a b := stable a b (fun no => dense fun hp => no (.inr ⟨rfl, .inr hp⟩))
  exact k.elim (fun h => False.elim (Int.lt_irrefl 0 h))
    (fun pair => pair.2.resolve_left (by decide))

/-- At universe zero, offset comparison on linearly preordered rings is equivalent to
excluded middle. The implication into excluded middle uses the zero offset. -/
public theorem offsetExcludedMiddle :
    (type_of% @Order.le_of_not_lt_k.{0}) ↔ (type_of% @Classical.em) := by
  constructor
  · intro rule p
    exact eliminateDoubleNegation (WeakRingOrder.offsetRule.mp rule) (p ∨ ¬p)
      (fun no => no (.inr fun hp => no (.inl hp)))
  · intro em
    apply WeakRingOrder.offsetRule.mpr
    intro α _ _ _ _ _ _ a b nn
    exact (em (a ≤ b)).elim id (fun no => False.elim (nn no))

namespace TwoWorlds

/-- Root equality distinguishes both integers. The leaf observes only the first. -/
@[expose] public def observe (w : Bool) (a : Int × Int) : Int × Int :=
  bif w then (a.1, a.1) else a

public theorem compose (w v : Bool) (later : w = true → v = true) (a : R) :
    observe v (observe w a) = observe v a := by
  cases w <;> cases v
  · rfl
  · rfl
  · exact False.elim (Bool.false_ne_true (later rfl))
  · rfl

public theorem ringMap (w : Bool) (a b : R) (n : Nat) (z : Int) :
    observe w (a + b) = observe w a + observe w b ∧
    observe w (a * b) = observe w a * observe w b ∧
    observe w (-a) = -observe w a ∧ observe w (a - b) = observe w a - observe w b ∧
    observe w (OfNat.ofNat (α := R) n) = OfNat.ofNat n ∧
    observe w (Ring.intCast.intCast z : R) = Ring.intCast.intCast z ∧
    observe w (a ^ n) = observe w a ^ n ∧
    observe w (Semiring.nsmul.smul n a) = Semiring.nsmul.smul n (observe w a) ∧
    observe w (z • a) = z • observe w a := by
  cases w <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[expose] public def le (w : Bool) (a b : Int × Int) : Prop := compare (w = true) a b

public theorem comparisonObserved (w : Bool) (a b : R) :
    le w a b ↔ le false (observe w a) (observe w b) := by
  cases w with
  | false => exact Iff.rfl
  | true =>
    constructor
    · rintro (h | ⟨h, _⟩)
      · exact .inl h
      · exact .inr ⟨h, .inl (Int.le_of_eq h.symm)⟩
    · rintro (h | ⟨h, _⟩)
      · exact .inl h
      · exact .inr ⟨h, .inr rfl⟩

private theorem mono {w v : Bool} (later : w = true → v = true) {a b : R}
    (ab : le w a b) : le v a b :=
  ab.imp_right (fun k => ⟨k.1, k.2.imp_right later⟩)

private theorem antisymm (w : Bool) {a b : R} (ab : le w a b) (ba : le w b a) :
    observe w a = observe w b := by
  rcases ab with h | ⟨first, hab⟩
  · exact False.elim (ba.elim (Int.lt_asymm h) (fun k => Int.lt_irrefl _ (k.1 ▸ h)))
  rcases ba with h | ⟨_, hba⟩
  · exact False.elim (Int.lt_irrefl _ (first ▸ h))
  cases w with
  | false =>
    exact Prod.ext first (Int.le_antisymm (hba.resolve_right Bool.false_ne_true)
      (hab.resolve_right Bool.false_ne_true))
  | true => exact Prod.ext first first

/-- The forced strict order uses every future comparison and reduces to the first coordinate. -/
public theorem strictSpec (w : Bool) (a b : R) :
    (a.1 < b.1) ↔ le w a b ∧ ∀ v, (w = true → v = true) → ¬ le v b a := by
  constructor
  · intro h
    exact ⟨.inl h, fun _ _ r => r.elim (Int.lt_asymm h) (fun k => Int.lt_irrefl _ (k.1 ▸ h))⟩
  · rintro ⟨ab, no⟩
    exact ab.elim id (fun k => False.elim (no true (fun _ => rfl) (.inr ⟨k.1.symm, .inr rfl⟩)))

public theorem orderLaws (w : Bool) (a b c : R) :
    le w a a ∧ (le w a b → le w b c → le w a c) ∧
    (le w a b → le w b a → observe w a = observe w b) ∧
    (le w a b ∨ le w b a) ∧ (le w a b ↔ le w (a+c) (b+c)) ∧
    (∀ v, (w = true → v = true) → le w a b → le v a b) :=
  ⟨compareRefl _ _, compareTrans, antisymm w, compareTotal _ _ _, compareAdd _ _ _ _,
   fun _ later => mono later⟩

public theorem productLaws (a b c : R) :
    (0 : R).1 < (1 : R).1 ∧
    (a.1 < b.1 → (0 : R).1 < c.1 → (c*a).1 < (c*b).1) ∧
    (a.1 < b.1 → (0 : R).1 < c.1 → (a*c).1 < (b*c).1) :=
  ⟨Int.zero_lt_one, fun h k => Int.mul_lt_mul_of_pos_left h k,
    fun h k => Int.mul_lt_mul_of_pos_right h k⟩

/-- At the root (0,-1) is weakly nonnegative while its square (0,1) is negative. -/
public theorem square :
    let a : R := (0, -1)
    le false 0 a ∧ ¬ le false 0 (a*a) ∧ ¬ le false 0 (a^2) ∧
    ¬ le false 0 ([a].foldr (fun x s => x^2 + s) 0) := by
  let a : R := (0, -1)
  have no : ¬ le false 0 ((0, 1) : R) := fun h =>
    h.elim (Int.lt_irrefl 0) (fun k => k.2.elim (by decide) Bool.false_ne_true)
  exact ⟨.inr ⟨rfl, .inl (by decide)⟩, no, no, no⟩

end TwoWorlds

open Lean InitKernelPort OmegaChecks.InitPort

/-- Check the universe-zero offset equivalence and the ring comparison witnesses with
the operations shipped in the strict library. -/
public def replay (source strictEnv : Environment) : IO Unit := do
  let mut kernel := strictEnv.toKernelEnv
  let mut roots := #[``offsetExcludedMiddle, ``TwoWorlds.compose, ``TwoWorlds.ringMap,
    ``TwoWorlds.comparisonObserved, ``TwoWorlds.strictSpec, ``TwoWorlds.orderLaws,
    ``TwoWorlds.productLaws, ``TwoWorlds.square]
  for (name, _, witness) in WeakRingOrder.witnesses do
    if source.getModuleIdxFor? name == source.getModuleIdx? `Init.Grind.Ordered.Ring then
      roots := roots.push witness
  for root in roots do
    kernel ← restoreEvidence source kernel root
  let _ ← replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.WeakRingComparison
