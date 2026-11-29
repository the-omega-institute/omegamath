module
public import Init.Grind.Module.OfNatModule
import all Init.Grind.Module.Envelope
import Lean
meta import OmegaChecks.InitInventory.Replay

public section
namespace OmegaChecks.InitBoundaries.ModuleEnvelopeExact
open Lean.Grind IntModule.OfNatModule
universe u v

/-- The two embedding equalities in the pinned interface transport disequality
to arbitrary quotient variables. On the images themselves, the exact condition
is double-negated injectivity. -/
abbrev ReflectsDisequality : Prop := ∀ {α : Type u} [NatModule α] [AddRightCancel α]
  {a b : α}, toQ a = toQ b → ¬¬ (a = b)

theorem ofDiseqIff : (type_of% @IntModule.OfNatModule.of_diseq.{u}) ↔ ReflectsDisequality.{u} :=
  ⟨fun law {_} _ _ {_ _} eq ne => law rfl rfl ne eq,
   fun reflect {_} _ _ {_ _ _ _} ha hb ne eq => reflect (ha.trans (eq.trans hb.symm)) ne⟩

section
variable {α : Type u} [NatModule α] [AddRightCancel α] (a : α)

private theorem row (x : α × α) : r α (a, 0) x ↔ a + x.2 = x.1 := by
  obtain ⟨b, c⟩ := x
  constructor
  · rintro ⟨k, h⟩
    exact (AddRightCancel.add_right_cancel _ _ k h).trans (AddCommMonoid.zero_add b)
  · intro h
    exact ⟨0, congrArg (· + 0) (h.trans (AddCommMonoid.zero_add b).symm)⟩

/-- Deciding this single row of the representative relation suffices to separate
the image of a from every other embedded value. -/
theorem injectiveAt (dec : ∀ b c : α, Decidable (a + c = b)) {b : α} (eq : toQ a = toQ b) : a = b := by
  letI (x : α × α) : Decidable (r α (a,0) x) := @decidable_of_iff' _ _ (row a x) (dec x.1 x.2)
  let observe : Q α → Bool := Quot.lift (fun x => decide (r α (a,0) x)) fun _ _ h =>
    decide_eq_decide.mpr ⟨fun hx => r_trans hx h, fun hy => r_trans hy (r_sym h)⟩
  have seen := congrArg observe eq
  change decide (r α (a,0) (a,0)) = decide (r α (a,0) (b,0)) at seen
  have related := _root_.of_decide_eq_true (seen.symm.trans (decide_eq_true (r_rfl (a,0))))
  exact (AddCommMonoid.add_zero a).symm.trans ((row a (b,0)).mp related)

/-- For the negative official conclusion, a double-negated row decision suffices. -/
theorem ofDiseqOfRow (dec : ¬¬ Nonempty (∀ b c : α, Decidable (a + c = b)))
    {b : α} {qa qb : Q α} (ha : toQ a = qa) (hb : toQ b = qb) (ne : a ≠ b) : qa ≠ qb :=
  fun eq => dec fun ⟨test⟩ => ne (injectiveAt a test (ha.trans (eq.trans hb.symm)))

end
section
variable {α : Type u} [NatModule α]

private theorem middle (a b c : α) : a + (b + c) = b + (a + c) :=
  (AddCommMonoid.add_assoc a b c).symm.trans
    ((congrArg (· + c) (AddCommMonoid.add_comm a b)).trans (AddCommMonoid.add_assoc b a c))

/-- A branch on representatives respects the official envelope relation exactly when
adding one common summand to its two coordinates preserves the branch. -/
theorem respectsIffShift {β : Sort v} (f : α × α → β) :
    (∀ p q, r α p q → f p = f q) ↔ (∀ a b k, f (a + k, b + k) = f (a, b)) := by
  constructor
  · intro respects a b k
    apply respects
    refine ⟨0, congrArg (· + 0) ?_⟩
    calc (a + k) + b = b + (a + k) := AddCommMonoid.add_comm _ _
         _ = b + (k + a) := congrArg (b + ·) (AddCommMonoid.add_comm a k)
         _ = (b + k) + a := (AddCommMonoid.add_assoc b k a).symm
  · rintro shift ⟨a, b⟩ ⟨c, d⟩ ⟨k, h⟩
    apply (shift a b (d + k)).symm.trans
    apply Eq.trans _ (shift c d (b + k))
    apply congrArg f
    apply Prod.ext
    · exact (AddCommMonoid.add_assoc a d k).symm.trans
        (h.trans ((AddCommMonoid.add_assoc b c k).trans (middle b c k)))
    · exact middle b d k

/-- The public pair relation needs soundness only for translations by the diagonal. -/
abbrev Diagonal (α : Type u) [NatModule α] : Prop :=
  ∀ a b k : α, Q.mk (a + k, b + k) = Q.mk (a, b)

theorem relatedOfDiagonal (shift : Diagonal α) {p q : α × α} (h : r α p q) :
    Q.mk p = Q.mk q := ((respectsIffShift Q.mk).mpr shift) p q h

/-- A supplied translation law gives the canonical operations by the primitive quotient lifts. -/
@[expose] def liftNeg (shift : Diagonal α) : Q α → Q α :=
  Quot.lift (fun (a, b) => Q.mk (b, a)) ((respectsIffShift _).mpr fun a b k => shift b a k)

@[expose] def liftNat (shift : Diagonal α) (n : Nat) : Q α → Q α :=
  Quot.lift (fun (a, b) => Q.mk (n • a, n • b)) <| (respectsIffShift _).mpr fun a b k => by
    change Q.mk (n • (a + k), n • (b + k)) = Q.mk (n • a, n • b)
    rw [NatModule.nsmul_add, NatModule.nsmul_add]
    exact shift _ _ _

private theorem slide (a k c : α) : a + k + c = a + c + k :=
  (AddCommMonoid.add_assoc a k c).trans
    ((congrArg (a + ·) (AddCommMonoid.add_comm k c)).trans (AddCommMonoid.add_assoc a c k).symm)

private def liftBinary (f : α × α → α × α → Q α)
    (left : ∀ a b k q, f (a + k, b + k) q = f (a, b) q)
    (right : ∀ p c d k, f p (c + k, d + k) = f p (c, d)) (x y : Q α) : Q α :=
  let inner (p : α × α) := Quot.lift (f p) ((respectsIffShift _).mpr (right p))
  Quot.lift (fun p => inner p y) ((respectsIffShift _).mpr fun a b k => by
    induction y using Quot.ind with | _ q => exact left a b k q) x

def liftAdd (shift : Diagonal α) : Q α → Q α → Q α :=
  liftBinary (fun (a, b) (c, d) => Q.mk (a + c, b + d))
    (fun a b k (c, d) => by
      change Q.mk (a + k + c, b + k + d) = Q.mk (a + c, b + d)
      rw [slide a k c, slide b k d]
      exact shift _ _ _)
    (fun (a, b) c d k => by
      change Q.mk (a + (c + k), b + (d + k)) = Q.mk (a + c, b + d)
      rw [← AddCommMonoid.add_assoc, ← AddCommMonoid.add_assoc]
      exact shift _ _ _)

def liftSub (shift : Diagonal α) : Q α → Q α → Q α :=
  liftBinary (fun (a, b) (c, d) => Q.mk (a + d, c + b))
    (fun a b k (c, d) => by
      change Q.mk (a + k + d, c + (b + k)) = Q.mk (a + d, c + b)
      rw [slide a k d, ← AddCommMonoid.add_assoc]
      exact shift _ _ _)
    (fun (a, b) c d k => by
      change Q.mk (a + (d + k), c + k + b) = Q.mk (a + d, c + b)
      rw [← AddCommMonoid.add_assoc, slide c k b]
      exact shift _ _ _)

def liftInt (shift : Diagonal α) (n : Int) : Q α → Q α :=
  Quot.lift (fun (a, b) => if n < 0 then Q.mk (n.natAbs • b, n.natAbs • a)
      else Q.mk (n.natAbs • a, n.natAbs • b)) ((respectsIffShift _).mpr fun a b k => by
    dsimp only
    rw [NatModule.nsmul_add, NatModule.nsmul_add]
    by_cases sign : n < 0
    · rw [ite_eq_left sign, ite_eq_left sign]
      exact shift _ _ _
    · rw [ite_eq_right sign, ite_eq_right sign]
      exact shift _ _ _)

theorem liftAdd_mk (shift : Diagonal α) (a b c d : α) :
    liftAdd shift (Q.mk (a, b)) (Q.mk (c, d)) = Q.mk (a + c, b + d) := by rfl

theorem liftNeg_mk (shift : Diagonal α) (a b : α) :
    liftNeg shift (Q.mk (a, b)) = Q.mk (b, a) := by rfl

theorem liftSub_mk (shift : Diagonal α) (a b c d : α) :
    liftSub shift (Q.mk (a, b)) (Q.mk (c, d)) = Q.mk (a + d, c + b) := by rfl

theorem liftNat_mk (shift : Diagonal α) (n : Nat) (a b : α) :
    liftNat shift n (Q.mk (a, b)) = Q.mk (n • a, n • b) := by rfl

theorem liftInt_mk (shift : Diagonal α) (n : Int) (a b : α) :
    liftInt shift n (Q.mk (a, b)) =
    (if n < 0 then Q.mk (n.natAbs • b, n.natAbs • a) else Q.mk (n.natAbs • a, n.natAbs • b)) := by rfl

/-- The pinned addition and negation on representatives, together with cancellation,
already imply the translation law for every pair. -/
theorem diagonalOfCancellation (add : Q α → Q α → Q α) (neg : Q α → Q α)
    (ha : ∀ a b c d : α, add (Q.mk (a, b)) (Q.mk (c, d)) = Q.mk (a + c, b + d))
    (hn : ∀ a b : α, neg (Q.mk (a, b)) = Q.mk (b, a))
    (hc : ∀ x, add (neg x) x = Q.mk (0, 0)) : Diagonal α := by
  intro a b k
  have base := hc (Q.mk (k, 0))
  rw [hn, ha, AddCommMonoid.zero_add, AddCommMonoid.add_zero] at base
  calc Q.mk (a + k, b + k) = add (Q.mk (a, b)) (Q.mk (k, k)) := (ha _ _ _ _).symm
       _ = add (Q.mk (a, b)) (Q.mk (0, 0)) := congrArg (add (Q.mk (a, b))) base
       _ = Q.mk (a, b) := by rw [ha, AddCommMonoid.add_zero, AddCommMonoid.add_zero]

theorem cancelOfDiagonal (shift : Diagonal α) (x : Q α) :
    liftAdd shift (liftNeg shift x) x = Q.mk (0, 0) := by
  induction x using Quot.ind with
  | _ p =>
    obtain ⟨a, b⟩ := p
    change Q.mk (b + a, a + b) = Q.mk (0, 0)
    rw [AddCommMonoid.add_comm b a]
    have d := shift 0 0 (a + b)
    rw [AddCommMonoid.zero_add] at d
    exact d

theorem diagonalIffCancellation : Diagonal α ↔
    ∃ (add : Q α → Q α → Q α) (neg : Q α → Q α),
      (∀ a b c d : α, add (Q.mk (a, b)) (Q.mk (c, d)) = Q.mk (a + c, b + d)) ∧
      (∀ a b : α, neg (Q.mk (a, b)) = Q.mk (b, a)) ∧
      (∀ x, add (neg x) x = Q.mk (0, 0)) := by
  constructor
  · intro shift
    exact ⟨liftAdd shift, liftNeg shift, liftAdd_mk shift, liftNeg_mk shift, cancelOfDiagonal shift⟩
  · rintro ⟨add, neg, ha, hn, hc⟩
    exact diagonalOfCancellation add neg ha hn hc

end

open Lean in
run_cmd
  let env ← getEnv
  let ops := [(``IntModule.OfNatModule.add, ``liftAdd), (``IntModule.OfNatModule.neg, ``liftNeg),
    (``IntModule.OfNatModule.sub, ``liftSub), (``IntModule.OfNatModule.nsmul, ``liftNat),
    (``IntModule.OfNatModule.zsmul, ``liftInt)]
  for (name, replacement) in ops do
    let ci ← getConstInfo replacement
    let levels := ci.levelParams.map Level.param
    Elab.Command.liftTermElabM <| Meta.forallBoundedTelescope ci.type (some 3) fun args _ => do
      let #[carrier, inst, _] := args | throwError "expected a carrier, module instance and diagonal law"
      let candidate := mkAppN (mkConst replacement levels) args
      let pinned := mkApp2 (mkConst name levels) carrier inst
      unless Kernel.isDefEqGuarded env (← getLCtx) candidate pinned do
        throwError "conditional lift differs from pinned operation {name}"
  let official ← importModules #[{module := `Init}] {} (level := .private)
  let _ ← replayBoundaryDependencies official env [``respectsIffShift, ``relatedOfDiagonal, ``diagonalIffCancellation,
    ``liftAdd_mk, ``liftSub_mk, ``liftNat_mk, ``liftInt_mk, ``liftNeg_mk]

end OmegaChecks.InitBoundaries.ModuleEnvelopeExact
