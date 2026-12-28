module
public import Init.Grind.Module.OfNatModule
import all Init.Grind.Module.Envelope
import all OmegaChecks.InitInventory.Quotient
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

private theorem translated (a b k : α) : r α (a + k, b + k) (a, b) := by
  refine ⟨0, congrArg (· + 0) ?_⟩
  calc (a + k) + b = b + (a + k) := AddCommMonoid.add_comm _ _
       _ = b + (k + a) := congrArg (b + ·) (AddCommMonoid.add_comm a k)
       _ = (b + k) + a := (AddCommMonoid.add_assoc b k a).symm

/-- A branch on representatives respects the official envelope relation exactly when
adding one common summand to its two coordinates preserves the branch. -/
theorem respectsIffShift {β : Sort v} (f : α × α → β) :
    (∀ p q, r α p q → f p = f q) ↔ (∀ a b k, f (a + k, b + k) = f (a, b)) := by
  constructor
  · intro respects a b k
    exact respects _ _ (translated a b k)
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

/-- The individual coherence premises of the five lifts in the pinned implementation. -/
abbrev UnaryCoherence (f : α × α → Q α) := ∀ a b, r α a b → f a = f b

abbrev BinaryCoherence (f : α × α → α × α → Q α) :=
  ∀ {a b c d}, r α a c → r α b d → f a b = f c d

abbrev NegCoherence (α : Type u) [NatModule α] :=
  UnaryCoherence (fun (a, b) => Q.mk (α := α) (b, a))
abbrev NatCoherence (α : Type u) [NatModule α] (n : Nat) :=
  UnaryCoherence (fun (a, b) => Q.mk (α := α) (n • a, n • b))
abbrev IntCoherence (α : Type u) [NatModule α] (n : Int) :=
  UnaryCoherence (fun (a, b) => if n < 0 then Q.mk (α := α) (n.natAbs • b, n.natAbs • a)
    else Q.mk (n.natAbs • a, n.natAbs • b))
abbrev AddCoherence (α : Type u) [NatModule α] :=
  BinaryCoherence (fun (a, b) (c, d) => Q.mk (α := α) (a + c, b + d))
abbrev SubCoherence (α : Type u) [NatModule α] :=
  BinaryCoherence (fun (a, b) (c, d) => Q.mk (α := α) (a + d, c + b))

private theorem unaryOfLift (s : Diagonal α) (op : Q α → Q α) :
    UnaryCoherence (fun p => op (Q.mk p)) :=
  fun _ _ h => congrArg op (relatedOfDiagonal s h)

private theorem binaryOfLift (s : Diagonal α) (op : Q α → Q α → Q α) :
    BinaryCoherence (fun p q => op (Q.mk p) (Q.mk q)) :=
  fun {_} {b} {c} {_} h₁ h₂ =>
    (congrArg (fun x => op x (Q.mk b)) (relatedOfDiagonal s h₁)).trans
      (congrArg (op (Q.mk c)) (relatedOfDiagonal s h₂))

theorem negCoherenceIff : NegCoherence α ↔ Diagonal α := by
  constructor
  · intro h a b k
    exact h _ _ (translated b a k)
  · intro s
    exact unaryOfLift s (liftNeg s)

theorem natCoherenceIff : (∀ n, NatCoherence α n) ↔ Diagonal α := by
  constructor
  · intro h a b k
    have e := h 1 _ _ (translated a b k)
    change Q.mk (1 • (a + k), 1 • (b + k)) = Q.mk (1 • a, 1 • b) at e
    simpa only [NatModule.one_nsmul] using e
  · intro s n
    exact unaryOfLift s (liftNat s n)

theorem intCoherenceIff : (∀ n, IntCoherence α n) ↔ Diagonal α := by
  constructor
  · intro h a b k
    have e := h 1 _ _ (translated a b k)
    change Q.mk (1 • (a + k), 1 • (b + k)) = Q.mk (1 • a, 1 • b) at e
    simpa only [NatModule.one_nsmul] using e
  · intro s n
    exact unaryOfLift s (liftInt s n)

theorem addCoherenceIff : AddCoherence α ↔ Diagonal α := by
  constructor
  · intro h a b k
    have e := h (translated a b k) (show r α (0,0) (0,0) from ⟨0, rfl⟩)
    change Q.mk ((a + k) + 0, (b + k) + 0) = Q.mk (a + 0, b + 0) at e
    simpa only [AddCommMonoid.add_zero] using e
  · intro s
    exact binaryOfLift s (liftAdd s)

theorem subCoherenceIff : SubCoherence α ↔ Diagonal α := by
  constructor
  · intro h a b k
    have e := h (translated a b k) (show r α (0,0) (0,0) from ⟨0, rfl⟩)
    change Q.mk ((a + k) + 0, 0 + (b + k)) = Q.mk (a + 0, 0 + b) at e
    simpa only [AddCommMonoid.add_zero, AddCommMonoid.zero_add] using e
  · intro s
    exact binaryOfLift s (liftSub s)

/-- Cancellation and the prescribed computations on representatives force diagonal
invariance for any choice of target carrier and point constructor. -/
theorem translatesOfCancellation {α : Type u} [Add α] [Zero α] {β : Sort v}
    (zeroAdd : ∀ x : α, 0 + x = x) (addZero : ∀ x : α, x + 0 = x)
    (point : α × α → β) (add : β → β → β) (neg : β → β)
    (ha : ∀ a b c d : α, add (point (a, b)) (point (c, d)) = point (a + c, b + d))
    (hn : ∀ a b : α, neg (point (a, b)) = point (b, a))
    (hc : ∀ x, add (neg x) x = point (0, 0)) : ∀ a b k : α, point (a + k, b + k) = point (a, b) := by
  intro a b k
  have base := hc (point (k, 0))
  rw [hn, ha, zeroAdd, addZero] at base
  calc point (a + k, b + k) = add (point (a, b)) (point (k, k)) := (ha _ _ _ _).symm
       _ = add (point (a, b)) (point (0, 0)) := congrArg (add (point (a, b))) base
       _ = point (a, b) := by rw [ha, addZero, addZero]

/-- The pinned addition and negation on representatives, together with cancellation,
already imply the translation law for every pair. -/
theorem diagonalOfCancellation (add : Q α → Q α → Q α) (neg : Q α → Q α)
    (ha : ∀ a b c d : α, add (Q.mk (a, b)) (Q.mk (c, d)) = Q.mk (a + c, b + d))
    (hn : ∀ a b : α, neg (Q.mk (a, b)) = Q.mk (b, a))
    (hc : ∀ x, add (neg x) x = Q.mk (0, 0)) : Diagonal α :=
  translatesOfCancellation AddCommMonoid.zero_add AddCommMonoid.add_zero Q.mk add neg ha hn hc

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

open RepresentativeQuotient in
/-- With representatives as quotient points, no addition and negation can realize both
pinned constructor rules and the cancellation law on all inputs. -/
theorem incompatibleRepresentativeLaws (rel : Nat × Nat → Nat × Nat → Prop)
    (add : Nat × Nat → Nat × Nat → Nat × Nat) (neg : Nat × Nat → Nat × Nat)
    (ha : ∀ a b c d : Nat, add (a, b) (c, d) = (a + c, b + d))
    (hn : ∀ a b : Nat, neg (a, b) = (b, a))
    (hc : ∀ x, add (neg x) x = (0, 0)) : False :=
  refuteEnvelopeCancellation rel
    (translatesOfCancellation Nat.zero_add Nat.add_zero (point rel) add neg ha hn hc 0 0 1)

open Lean in
run_cmd
  let env ← getEnv
  let ops := [(``IntModule.OfNatModule.add, ``liftAdd, ``AddCoherence),
    (``IntModule.OfNatModule.neg, ``liftNeg, ``NegCoherence), (``IntModule.OfNatModule.sub, ``liftSub, ``SubCoherence),
    (``IntModule.OfNatModule.nsmul, ``liftNat, ``NatCoherence), (``IntModule.OfNatModule.zsmul, ``liftInt, ``IntCoherence)]
  for (name, replacement, coherence) in ops do
    let ci ← getConstInfo replacement
    let levels := ci.levelParams.map Level.param
    Elab.Command.liftTermElabM <| Meta.forallBoundedTelescope ci.type (some 3) fun args _ => do
      let #[carrier, inst, _] := args | throwError "expected a carrier, module instance and diagonal law"
      let candidate := mkAppN (mkConst replacement levels) args
      let pinned := mkApp2 (mkConst name levels) carrier inst
      unless Kernel.isDefEqGuarded env (← getLCtx) candidate pinned do
        throwError "conditional lift differs from pinned operation {name}"
    let upstream ← getConstInfo name
    let scalar := name == ``IntModule.OfNatModule.nsmul || name == ``IntModule.OfNatModule.zsmul
    let binary := name == ``IntModule.OfNatModule.add || name == ``IntModule.OfNatModule.sub
    Elab.Command.liftTermElabM <| Meta.lambdaTelescope (upstream.instantiateValueLevelParams! levels) fun xs body => do
      let expectedHead := if binary then ``Q.liftOn₂ else ``Quot.liftOn
      unless body.getAppFn.isConstOf expectedHead do throwError "unexpected quotient lift in {name}: {body}"
      let obligation ← Meta.inferType body.getAppArgs.back!
      let obligationType := mkAppN (mkConst coherence levels) (xs.extract 0 (if scalar then 3 else 2))
      unless Kernel.isDefEqGuarded env (← getLCtx) obligation obligationType do
        throwError "incorrect coherence premise for {name}"
  let official ← importModules #[{module := `Init}] {} (level := .private)
  let _ ← replayBoundaryDependencies official env [``respectsIffShift, ``relatedOfDiagonal, ``diagonalIffCancellation,
    ``negCoherenceIff, ``natCoherenceIff, ``intCoherenceIff, ``addCoherenceIff, ``subCoherenceIff,
    ``incompatibleRepresentativeLaws,
    ``liftAdd_mk, ``liftSub_mk, ``liftNat_mk, ``liftInt_mk, ``liftNeg_mk]

end OmegaChecks.InitBoundaries.ModuleEnvelopeExact
