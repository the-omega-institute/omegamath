module
public import Init.Grind.Ordered.Field
public import OmegaChecks.InitInventory.OrderedAlgebra
import all OmegaChecks.InitInventory.OrderedAlgebra
public import Init.GrindInstances.Ring.Rat
import Init.Data.Rat.Lemmas
import Init.Data.AC
public import OmegaChecks.InitPort.StrictReplay
meta import OmegaChecks.InitPort.StrictReplay

/-! At the root the ring consists of rational polynomials modulo ε³. The leaf
forgets both infinitesimal coefficients. Root comparison first orders the
constant term, then the negative quadratic coefficient, then the linear one.
All weak comparisons in the ordered field module fail at the root on explicit
arguments. In the quotient construction each of the nine exact signatures
eliminates double negation for arbitrary propositions, with propositional
extensionality and quotient soundness supplied as explicit parameters. Both
the reductions and the two-world counterexamples replay in the empty kernel. -/

namespace OmegaChecks.InitBoundaries.OrderedFieldModel
public section

abbrev R := Rat × Rat × Rat

@[expose] def scalar (q : Rat) : R := (q, 0, 0)
@[expose] def add (x y : R) : R := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)
@[expose] def neg (x : R) : R := (-x.1, -x.2.1, -x.2.2)
@[expose] def mul (x y : R) : R :=
  (x.1*y.1, x.1*y.2.1 + x.2.1*y.1, x.1*y.2.2 + (x.2.1*y.2.1 + x.2.2*y.1))

@[expose] def inv (x : R) : R :=
  if x.1 = 0 then neg x else
    let d := x.1⁻¹
    let b := -(d * (x.2.1 * d))
    (d, b, -(d * (x.2.1 * b + x.2.2 * d)))

theorem triple {x y : R} : x.1 = y.1 → x.2.1 = y.2.1 → x.2.2 = y.2.2 → x = y :=
  fun a b c => Prod.ext a (Prod.ext b c)

local instance : Std.Associative (HMul.hMul : Rat → Rat → Rat) := ⟨Rat.mul_assoc⟩
local instance : Std.Commutative (HMul.hMul : Rat → Rat → Rat) := ⟨Rat.mul_comm⟩

local macro "coordinates" : tactic => `(tactic|
  apply triple <;> dsimp only [add, mul, neg, scalar, Prod.fst, Prod.snd] <;>
  (conv => lhs; simp only [Rat.mul_add, Rat.add_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero,
    Rat.zero_add, Rat.mul_one, Rat.one_mul, Rat.neg_add_cancel]) <;>
  (conv => rhs; simp only [Rat.mul_add, Rat.add_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero,
    Rat.zero_add, Rat.mul_one, Rat.one_mul, Rat.neg_add_cancel]) <;> ac_rfl)

theorem addAssociative (a b c : R) : add (add a b) c = add a (add b c) := by coordinates
theorem addCommutative (a b : R) : add a b = add b a := by coordinates
theorem addZero (a : R) : add a (scalar 0) = a := by coordinates
theorem addNegative (a : R) : add (neg a) a = scalar 0 := by coordinates
theorem mulAssociative (a b c : R) : mul (mul a b) c = mul a (mul b c) := by coordinates
theorem mulCommutative (a b : R) : mul a b = mul b a := by coordinates
theorem mulOne (a : R) : mul a (scalar 1) = a := by coordinates
theorem mulZero (a : R) : mul a (scalar 0) = scalar 0 := by coordinates
theorem distribute (a b c : R) : mul a (add b c) = add (mul a b) (mul a c) := by coordinates

private theorem cancelTerm {a : Rat} (ha : a ≠ 0) (t : Rat) : a * (-(a⁻¹*t)) + t = 0 := by
  rw [Rat.mul_neg, ← Rat.mul_assoc, Rat.mul_inv_cancel _ ha, Rat.one_mul, Rat.neg_add_cancel]

theorem mulInverse (x : R) (h : x.1 ≠ 0) : mul x (inv x) = scalar 1 := by
  unfold inv
  rw [ite_eq_right (fun h' => False.elim (h h'))]
  exact triple (Rat.mul_inv_cancel _ h) (cancelTerm h _) (cancelTerm h _)

private theorem inverseOfZeroConstant (x : R) (h : x.1 = 0) : inv x = neg x :=
  ite_eq_left h

theorem inverseConstant (x : R) : (inv x).1 = x.1⁻¹ := by
  by_cases h : x.1 = 0
  · rw [inverseOfZeroConstant x h]
    change -x.1 = x.1⁻¹
    rw [h, Rat.neg_zero, Rat.inv_zero]
  · rw [inv, ite_eq_right (fun k => False.elim (h k))]

theorem invZero : inv (scalar 0) = scalar 0 := by decide +kernel

theorem inverseInvolutive (x : R) : inv (inv x) = x := by
  by_cases h : x.1 = 0
  · rw [inverseOfZeroConstant x h]
    have zero : (neg x).1 = 0 := (congrArg Neg.neg h).trans Rat.neg_zero
    rw [inverseOfZeroConstant _ zero]
    exact triple (Rat.neg_neg _) (Rat.neg_neg _) (Rat.neg_neg _)
  · have ni : (inv x).1 ≠ 0 := fun zero => h ((Rat.inv_inv x.1).symm.trans
        ((congrArg Inv.inv ((inverseConstant x).symm.trans zero)).trans Rat.inv_zero))
    calc
      _ = mul (inv (inv x)) (scalar 1) := (mulOne _).symm
      _ = mul (inv (inv x)) (mul (inv x) x) := congrArg (mul _) ((mulInverse x h).symm.trans (mulCommutative ..))
      _ = mul (mul (inv x) (inv (inv x))) x := (mulAssociative ..).symm.trans (congrArg (mul · x) (mulCommutative ..))
      _ = x := (congrArg (mul · x) (mulInverse _ ni)).trans ((mulCommutative ..).trans (mulOne _))

private theorem ratTri (a b : Rat) : a < b ∨ a = b ∨ b < a := by
  by_cases eq : a = b
  · exact .inr (.inl eq)
  · exact Rat.le_total.elim (fun le => .inl (Rat.lt_of_le_of_ne le eq))
      (fun ge => .inr (.inr (Rat.lt_of_le_of_ne ge (fun e => eq e.symm))))

private theorem ltTrans {a b c : Rat} (ab : a < b) (bc : b < c) : a < c :=
  Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans (Rat.le_of_lt ab) (Rat.le_of_lt bc),
    fun ca => (Rat.lt_iff_le_and_not_ge.mp ab).2 (Rat.le_trans (Rat.le_of_lt bc) ca)⟩

@[expose] def tie (x y : R) : Prop := y.2.2 < x.2.2 ∨ y.2.2 = x.2.2 ∧ x.2.1 ≤ y.2.1
@[expose] def weak (p : Prop) (x y : R) : Prop := x.1 < y.1 ∨ x.1 = y.1 ∧ (p ∨ tie x y)

private theorem tieTotal (a b : R) : tie a b ∨ tie b a := by
  rcases ratTri b.2.2 a.2.2 with lt | eq | gt
  · exact .inl (.inl lt)
  · exact Rat.le_total.elim (fun le => .inl (.inr ⟨eq, le⟩)) (fun ge => .inr (.inr ⟨eq.symm, ge⟩))
  · exact .inr (.inl gt)

private theorem tieTrans {a b c : R} (ab : tie a b) (bc : tie b c) : tie a c := by
  rcases ab with h | ⟨ab, h⟩ <;> rcases bc with k | ⟨bc, k⟩
  · exact .inl (ltTrans k h)
  · exact .inl (bc ▸ h)
  · exact .inl (ab ▸ k)
  · exact .inr ⟨bc.trans ab, Rat.le_trans h k⟩

private theorem tieBoth {a b : R} (h : tie a b) (k : tie b a) : a.2 = b.2 := by
  rcases h with h | ⟨ab, h⟩ <;> rcases k with k | ⟨ba, k⟩
  · exact False.elim (Rat.lt_irrefl (ltTrans h k))
  · exact False.elim (Rat.lt_irrefl (ba ▸ h))
  · exact False.elim (Rat.lt_irrefl (ab ▸ k))
  · exact Prod.ext (Rat.le_antisymm h k) ba

private theorem tieAdd (a b c : R) : tie a b ↔ tie (add a c) (add b c) :=
  ⟨(·.elim (fun h => .inl (Rat.add_lt_add_right.mpr h))
      (fun h => .inr ⟨congrArg (· + c.2.2) h.1, Rat.add_le_add_right.mpr h.2⟩)),
   (·.elim (fun h => .inl (Rat.add_lt_add_right.mp h))
      (fun h => .inr ⟨Rat.add_right_cancel _ h.1, Rat.add_le_add_right.mp h.2⟩))⟩

theorem weakRefl (p : Prop) (a : R) : weak p a a := .inr ⟨rfl, .inr (.inr ⟨rfl, Rat.le_refl⟩)⟩
theorem weakTotal (p : Prop) (a b : R) : weak p a b ∨ weak p b a := by
  rcases ratTri a.1 b.1 with h | eq | k
  · exact .inl (.inl h)
  · exact (tieTotal a b).elim (fun t => .inl (.inr ⟨eq, .inr t⟩)) (fun t => .inr (.inr ⟨eq.symm, .inr t⟩))
  · exact .inr (.inl k)

theorem weakTrans {p : Prop} {a b c : R} (ab : weak p a b) (bc : weak p b c) : weak p a c := by
  rcases ab with h | ⟨ab, h⟩ <;> rcases bc with k | ⟨bc, k⟩
  · exact .inl (ltTrans h k)
  · exact .inl (bc ▸ h)
  · exact .inl (ab ▸ k)
  · exact .inr ⟨ab.trans bc, h.elim Or.inl (fun h => k.imp_right (tieTrans h))⟩

theorem weakBoth {p : Prop} {a b : R} (h : weak p a b) (k : weak p b a) : a = b ∨ p ∧ a.1 = b.1 := by
  rcases h with h | ⟨ab, h⟩ <;> rcases k with k | ⟨ba, k⟩
  · exact False.elim (Rat.lt_irrefl (ltTrans h k))
  · exact False.elim (Rat.lt_irrefl (ba ▸ h))
  · exact False.elim (Rat.lt_irrefl (ab ▸ k))
  · exact h.elim (fun hp => .inr ⟨hp, ab⟩) (fun h => k.elim (fun hp => .inr ⟨hp, ab⟩)
      (fun k => .inl (Prod.ext ab (tieBoth h k))))

theorem weakAdd (p : Prop) (a b c : R) : weak p a b ↔ weak p (add a c) (add b c) :=
  ⟨(·.elim (fun h => .inl (Rat.add_lt_add_right.mpr h))
      (fun h => .inr ⟨congrArg (· + c.1) h.1, h.2.imp_right (tieAdd a b c).mp⟩)),
   (·.elim (fun h => .inl (Rat.add_lt_add_right.mp h))
      (fun h => .inr ⟨Rat.add_right_cancel _ h.1, h.2.imp_right (tieAdd a b c).mpr⟩))⟩

/-- At a stage where the proposition is dense, strict comparison is exactly
the strict comparison of constant coefficients. -/
theorem strictIff {p : Prop} (dense : ¬¬p) (a b : R) :
    a.1 < b.1 ↔ weak p a b ∧ ¬weak p b a := by
  constructor
  · intro ab
    exact ⟨.inl ab, fun ba => ba.elim (fun h => Rat.lt_irrefl (ltTrans ab h))
      (fun h => Rat.lt_irrefl (h.1 ▸ ab))⟩
  · rintro ⟨le, no⟩
    exact le.elim id fun h => False.elim (dense fun hp => no (.inr ⟨h.1.symm, .inl hp⟩))


/- The quotient identifying equal constant terms under p internalizes the
projection to the leaf. Its use of quotient soundness and proposition
extensionality is explicit in the resulting logical reductions. -/
private def rel (p : Prop) (a b : R) := a = b ∨ p ∧ a.1 = b.1

private def setoid (p : Prop) : Setoid R where
  r := rel p
  iseqv := {
    refl := fun _ => .inl rfl
    symm := fun h => h.elim (fun e => .inl e.symm) (fun x => .inr ⟨x.1, x.2.symm⟩)
    trans := fun h k => h.elim (fun e => e ▸ k) fun ⟨hp, a⟩ =>
      k.elim (fun e => e ▸ .inr ⟨hp, a⟩) fun ⟨_, b⟩ => .inr ⟨hp, a.trans b⟩ }

private abbrev Q (p : Prop) := Quotient (setoid p)
private def mk (p : Prop) (x : R) : Q p := Quotient.mk _ x
private def constant (p : Prop) : Q p → Rat :=
  Quotient.lift Prod.fst (fun _ _ h => h.elim (congrArg Prod.fst) And.right)

theorem negScale (i : Int) (x : R) : mul (scalar ((-i : Int) : Rat)) x =
    neg (mul (scalar (i : Rat)) x) := by
  apply triple <;> dsimp only [mul, neg, scalar, Prod.fst, Prod.snd] <;>
    (conv => lhs; simp only [Rat.intCast_neg, Rat.neg_mul, Rat.zero_mul, Rat.add_zero]) <;>
    (conv => rhs; simp only [Rat.zero_mul, Rat.add_zero])

/-- All quotient operations in the model use setoids on small types. -/
abbrev Sound := type_of% @Quotient.sound.{1}
abbrev TruthExt := ∀ {a b : Prop}, (a ↔ b) → a = b

section QuotientModel
variable [sound : Inhabited Sound] [ext : Inhabited TruthExt]

omit ext in
private theorem soundAt (p : Prop) {a b : R} (h : rel p a b) : mk p a = mk p b := by
  let witness : Sound := sound.default
  exact @witness R (setoid p) a b h

omit sound in
private theorem extAt {a b : Prop} (h : a ↔ b) : a = b := (ext.default : TruthExt) h

private def op₁ (p : Prop) (f : R → R) (g : Rat → Rat) (hf : ∀ x, (f x).1 = g x.1) :
    Q p → Q p :=
  Quotient.lift (fun x => mk p (f x)) fun x y h => soundAt p <|
    h.elim (fun e => .inl (congrArg f e))
      (fun ⟨hp, e⟩ => .inr ⟨hp, (hf x).trans ((congrArg g e).trans (hf y).symm)⟩)

private def op₂ (p : Prop) (f : R → R → R) (g : Rat → Rat → Rat)
    (hf : ∀ x y, (f x y).1 = g x.1 y.1) (a b : Q p) : Q p :=
  Quotient.liftOn₂ a b (fun x y => mk p (f x y)) fun x₁ y₁ x₂ y₂ h k => soundAt p <|
    (setoid p).iseqv.trans
      (h.elim (fun e => .inl (congrArg (f · y₁) e))
        (fun ⟨hp, e⟩ => .inr ⟨hp, (hf x₁ y₁).trans ((congrArg (g · _) e).trans (hf x₂ y₁).symm)⟩))
      (k.elim (fun e => .inl (congrArg (f x₂) e))
        (fun ⟨hp, e⟩ => .inr ⟨hp, (hf x₂ y₁).trans ((congrArg (g _ ·) e).trans (hf x₂ y₂).symm)⟩))

private def qa (p : Prop) := op₂ p add (·+·) fun _ _ => rfl
private def qm (p : Prop) := op₂ p mul (·*·) fun _ _ => rfl
private def qn (p : Prop) := op₁ p neg (- ·) fun _ => rfl
private def qi (p : Prop) := op₁ p inv (·⁻¹) inverseConstant
private def castQ (p : Prop) (q : Rat) := mk p (scalar q)
private def powQ (p : Prop) (a : Q p) : Nat → Q p
  | 0 => castQ p 1
  | n+1 => qm p (powQ p a n) a

private instance ringQ (p : Prop) : Lean.Grind.CommRing (Q p) where
  add := qa p
  mul := qm p
  neg := qn p
  sub a b := qa p a (qn p b)
  npow := ⟨powQ p⟩
  ofNat n := ⟨castQ p (OfNat.ofNat n)⟩
  natCast := ⟨fun n => castQ p (n : Rat)⟩
  intCast := ⟨fun i => castQ p (i : Rat)⟩
  nsmul := ⟨fun n a => qm p (castQ p (n : Rat)) a⟩
  zsmul := ⟨fun i a => qm p (castQ p (i : Rat)) a⟩
  add_zero a := Quotient.inductionOn a (fun a => congrArg (mk p) (addZero a))
  add_comm a b := Quotient.inductionOn₂ a b fun a b => congrArg (mk p) (addCommutative a b)
  add_assoc a b c := Quotient.inductionOn₃ a b c fun a b c => congrArg (mk p) (addAssociative a b c)
  mul_assoc a b c := Quotient.inductionOn₃ a b c fun a b c => congrArg (mk p) (mulAssociative a b c)
  mul_comm a b := Quotient.inductionOn₂ a b fun a b => congrArg (mk p) (mulCommutative a b)
  mul_one a := Quotient.inductionOn a fun a => congrArg (mk p) (mulOne a)
  one_mul a := Quotient.inductionOn a fun a => congrArg (mk p) ((mulCommutative ..).trans (mulOne a))
  mul_zero a := Quotient.inductionOn a fun a => congrArg (mk p) (mulZero a)
  zero_mul a := Quotient.inductionOn a fun a => congrArg (mk p) ((mulCommutative ..).trans (mulZero a))
  left_distrib a b c := Quotient.inductionOn₃ a b c fun a b c => congrArg (mk p) (distribute a b c)
  right_distrib a b c := Quotient.inductionOn₃ a b c fun a b c => congrArg (mk p) <|
    (mulCommutative ..).trans ((distribute c a b).trans (congr (congrArg add (mulCommutative c a)) (mulCommutative c b)))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel a := Quotient.inductionOn a fun a => congrArg (mk p) (addNegative a)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul z a := Quotient.inductionOn a fun a => congrArg (mk p) (negScale z a)
  ofNat_succ n := congrArg (mk p) (triple (Lean.Grind.Semiring.ofNat_succ (α := Rat) n) (Rat.add_zero _).symm (Rat.add_zero _).symm)
  intCast_neg i := congrArg (mk p) (triple (Rat.intCast_neg i) Rat.neg_zero.symm Rat.neg_zero.symm)

private def zpowQ (p : Prop) (a : Q p) : Int → Q p
  | .ofNat n => powQ p a n
  | .negSucc n => qi p (powQ p a (n+1))

omit ext in
/-- In the quotient under a dense proposition, nonzero is precisely nonzero constant term. -/
private theorem nonzeroIff {p : Prop} (dense : ¬¬p) (a : R) :
    mk p a ≠ castQ p 0 ↔ a.1 ≠ 0 :=
  ⟨fun apart eq => dense (fun hp => apart (soundAt p (.inr ⟨hp, eq⟩))),
   fun nz eq => nz (congrArg (constant p) eq)⟩

@[instance_reducible] private def fieldQ (p : Prop) (dense : ¬¬p) : Lean.Grind.Field (Q p) where
  toCommRing := ringQ p
  inv := qi p
  div a b := qm p a (qi p b)
  div_eq_mul_inv _ _ := rfl
  zpow := ⟨zpowQ p⟩
  zero_ne_one h := (by decide : (0 : Rat) ≠ 1) (congrArg (constant p) h)
  inv_zero := congrArg (mk p) invZero
  mul_inv_cancel := by
    intro a
    exact Quotient.inductionOn a fun x hx => congrArg (mk p) (mulInverse x ((nonzeroIff dense x).mp hx))
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a z := by
    cases z with
    | ofNat n =>
      cases n with
      | zero => exact congrArg (mk p) (by decide +kernel : scalar 1 = inv (scalar 1))
      | succ n => rfl
    | negSucc n =>
      have round (v : Q p) : qi p (qi p v) = v := Quotient.inductionOn v fun x => congrArg (mk p) (inverseInvolutive x)
      exact (round (powQ p a (n + 1))).symm


omit sound ext in
private theorem relatedWeak {p : Prop} {a b : R} : rel p a b → weak p a b :=
  (·.elim (fun eq => eq ▸ weakRefl _ _) (fun h => .inr ⟨h.2, .inl h.1⟩))

private instance leQ (p : Prop) : LE (Q p) := ⟨fun a b =>
  Quotient.liftOn₂ a b (weak p) (fun _ _ _ _ sa sb => extAt
    ⟨fun h => weakTrans (relatedWeak ((setoid p).iseqv.symm sa)) (weakTrans h (relatedWeak sb)),
     fun h => weakTrans (relatedWeak sa) (weakTrans h (relatedWeak ((setoid p).iseqv.symm sb)))⟩)⟩

private instance ltQ (p : Prop) : LT (Q p) := ⟨fun a b => constant p a < constant p b⟩

private instance linearQ (p : Prop) : Std.IsLinearOrder (Q p) where
  le_refl a := Quotient.inductionOn a (weakRefl p)
  le_trans a b c := Quotient.inductionOn₃ a b c fun _ _ _ => weakTrans
  le_antisymm a b := Quotient.inductionOn₂ a b fun _ _ h k => soundAt p (weakBoth h k)
  le_total a b := Quotient.inductionOn₂ a b (weakTotal p)

omit sound in
private theorem lawfulQ (p : Prop) (dense : ¬¬p) : Std.LawfulOrderLT (Q p) where
  lt_iff a b := Quotient.inductionOn₂ a b (strictIff dense)

private instance orderedQ (p : Prop) : Lean.Grind.OrderedRing (Q p) where
  add_le_left_iff := by
    intro a b c
    exact Quotient.inductionOn₃ a b c (weakAdd p)
  zero_lt_one := (by decide +kernel : (0 : Rat) < 1)
  mul_lt_mul_of_pos_left := by
    intro a b c
    exact Quotient.inductionOn₃ a b c fun _ _ _ => Rat.mul_lt_mul_of_pos_left
  mul_lt_mul_of_pos_right := by
    intro a b c
    exact Quotient.inductionOn₃ a b c fun _ _ _ => Rat.mul_lt_mul_of_pos_right

@[expose] def epsilon : R := (0, 1, 0)
@[expose] def unit : R := (1, 1, 0)
@[expose] def minusUnit : R := neg unit

omit sound in
private theorem liftWeak {p : Prop} {a b : R} (h : weak False a b) : mk p a ≤ mk p b :=
  h.imp_right (fun h => ⟨h.1, h.2.imp_left False.elim⟩)

omit sound in
private theorem recover {p : Prop} {a b : R} (fails : ¬weak False a b) (h : mk p a ≤ mk p b) : p := by
  change weak p a b at h
  rcases h with lt | ⟨eq, hp | t⟩
  · exact False.elim (fails (.inl lt))
  · exact hp
  · exact False.elim (fails (.inr ⟨eq, .inr t⟩))


private instance (a b : R) : Decidable (weak False a b) := by unfold weak tie; infer_instance

open Lean.Grind.Field.IsOrdered

include sound ext in
theorem inverseNonnegative (rule : type_of% @inv_nonneg_iff.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := scalar 0) (b := inv epsilon) (by decide +kernel)
  exact ((rule (a := mk p epsilon)).mpr (liftWeak (a := scalar 0) (b := epsilon) (by decide +kernel)))

include sound ext in
theorem inverseNonpositive (rule : type_of% @inv_nonpos_iff.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := inv (neg epsilon)) (b := scalar 0) (by decide +kernel)
  exact ((rule (a := mk p (neg epsilon))).mpr (liftWeak (a := neg epsilon) (b := scalar 0) (by decide +kernel)))

include sound ext in
theorem multiplyPositiveLeft (rule : type_of% @mul_le_mul_iff_of_pos_left.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := mul unit (scalar 0)) (b := mul unit (epsilon)) (by decide +kernel)
  exact (rule (a := mk p (scalar 0)) (b := mk p (epsilon)) (c := mk p unit)
    (by decide +kernel : 0 < (1 : Rat))).mpr (liftWeak (a := scalar 0) (b := epsilon) (by decide +kernel))

include sound ext in
theorem multiplyNegativeLeft (rule : type_of% @mul_le_mul_iff_of_neg_left.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := mul minusUnit (epsilon)) (b := mul minusUnit (scalar 0)) (by decide +kernel)
  exact (rule (a := mk p (epsilon)) (b := mk p (scalar 0)) (c := mk p minusUnit)
    (by decide +kernel : (-1 : Rat) < 0)).mpr (liftWeak (a := scalar 0) (b := epsilon) (by decide +kernel))

include sound ext in
theorem multiplyPositiveRight (rule : type_of% @mul_le_mul_iff_of_pos_right.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := mul (scalar 0) unit) (b := mul (epsilon) unit) (by decide +kernel)
  exact (rule (a := mk p (scalar 0)) (b := mk p (epsilon)) (c := mk p unit)
    (by decide +kernel : 0 < (1 : Rat))).mpr (liftWeak (a := scalar 0) (b := epsilon) (by decide +kernel))

include sound ext in
theorem multiplyNegativeRight (rule : type_of% @mul_le_mul_iff_of_neg_right.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := mul (epsilon) minusUnit) (b := mul (scalar 0) minusUnit) (by decide +kernel)
  exact (rule (a := mk p (epsilon)) (b := mk p (scalar 0)) (c := mk p minusUnit)
    (by decide +kernel : (-1 : Rat) < 0)).mpr (liftWeak (a := scalar 0) (b := epsilon) (by decide +kernel))

include sound ext in
theorem dividePositive (rule : type_of% @le_mul_inv_iff_mul_le.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := epsilon) (b := mul (scalar 0) (inv unit)) (by decide +kernel)
  exact (rule (mk p epsilon) (mk p (scalar 0)) (c := mk p unit) (by decide +kernel : 0 < (1 : Rat))).mpr
    (liftWeak (a := mul epsilon unit) (b := scalar 0) (by decide +kernel))

include sound ext in
theorem divideNegative (rule : type_of% @le_mul_inv_iff_le_mul_of_neg.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := epsilon) (b := mul (scalar 0) (inv minusUnit)) (by decide +kernel)
  exact (rule (mk p epsilon) (mk p (scalar 0)) (c := mk p minusUnit) (by decide +kernel : (-1 : Rat) < 0)).mpr
    (liftWeak (a := scalar 0) (b := mul epsilon minusUnit) (by decide +kernel))

include sound ext in
theorem divideNegativeRight (rule : type_of% @mul_inv_le_iff_mul_le_of_neg.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := fieldQ p dense
  letI := lawfulQ p dense
  apply recover (a := mul epsilon minusUnit) (b := scalar 0) (by decide +kernel)
  exact (rule (mk p (scalar 0)) (mk p epsilon) (b := mk p minusUnit) (by decide +kernel : (-1 : Rat) < 0)).mp
    (liftWeak (a := mul (scalar 0) (inv minusUnit)) (b := epsilon) (by decide +kernel))



open Lean.Grind WeakRingOrder

private theorem productAtRoot (rule : NonnegativeProducts.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  have sign := liftWeak (p := p) (a := scalar 0) (b := epsilon) (by decide +kernel)
  apply recover (a := scalar 0) (b := mul epsilon epsilon) (by decide +kernel)
  exact rule sign sign

private theorem signedAtRoot (rule : SignedSquare.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  apply recover (a := scalar 0) (b := mul epsilon epsilon) (by decide +kernel)
  exact rule (.inl (liftWeak (p := p) (a := scalar 0) (b := epsilon) (by decide +kernel)))

private theorem squareAtRoot (rule : LinearSquare.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  apply recover (a := scalar 0) (b := mul epsilon epsilon) (by decide +kernel)
  exact rule (mk p epsilon)

private theorem sumAtRoot (rule : SumOfSquares.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  apply recover (a := scalar 0) (b := add (mul (mul (scalar 1) epsilon) epsilon) (scalar 0)) (by decide +kernel)
  exact rule [mk p epsilon]

theorem ringNonnegativeLeft (rule : type_of% @OrderedRing.mul_le_mul_of_nonneg_left.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromLeft rule)

theorem ringNonnegativeRight (rule : type_of% @OrderedRing.mul_le_mul_of_nonneg_right.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromRight rule)

theorem ringNonpositiveLeft (rule : type_of% @OrderedRing.mul_le_mul_of_nonpos_left.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromLeftNeg rule)

theorem ringNonpositiveRight (rule : type_of% @OrderedRing.mul_le_mul_of_nonpos_right.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromRightNeg rule)

theorem ringNegativeProduct (rule : type_of% @OrderedRing.mul_nonneg_of_nonpos_of_nonpos.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromTwoNonpositive rule)

theorem ringMixedRight (rule : type_of% @OrderedRing.mul_nonpos_of_nonneg_of_nonpos.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromMixedRight rule)

theorem ringMixedLeft (rule : type_of% @OrderedRing.mul_nonpos_of_nonpos_of_nonneg.{0}) : ∀ p : Prop, ¬¬p → p :=
  productAtRoot (fromMixedLeft rule)

theorem ringNonnegativeProduct (rule : type_of% @OrderedRing.mul_nonneg.{0}) : ∀ p : Prop, ¬¬p → p :=
  signedAtRoot (signedSquareOfProduct rule)

theorem ringProductSigns (rule : type_of% @OrderedRing.mul_nonneg_iff.{0}) : ∀ p : Prop, ¬¬p → p :=
  squareAtRoot (squareOfProductSigns rule)

theorem ringSquare (rule : type_of% @OrderedRing.sq_nonneg.{0}) : ∀ p : Prop, ¬¬p → p :=
  sumAtRoot (sumsOfSquares rule)


omit sound in
private theorem denseCone (p : Prop) (dense : ¬¬p) : ¬¬ mk p epsilon ≤ mk p (scalar 0) :=
  fun denied => dense fun hp => denied (.inr ⟨rfl, .inl hp⟩)

theorem moduleCone (rule : type_of% @Linarith.not_lt_norm.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  apply recover (a := epsilon) (b := scalar 0) (by decide +kernel)
  exact (linearRule.mp rule) (mk p epsilon) (denseCone p dense)

theorem ringCone (rule : type_of% @CommRing.not_lt_norm.{0}) (p : Prop) (dense : ¬¬p) : p := by
  letI := lawfulQ p dense
  apply recover (a := epsilon) (b := scalar 0) (by decide +kernel)
  exact (commRingRule.mp rule) (mk p epsilon) (denseCone p dense)

end QuotientModel


/-- Weak comparison is the complement of the opposite strict comparison as
soon as the particular weak comparison is stable under double negation. -/
theorem stableComparison {α : Type u} [LE α] [LT α] [Std.IsLinearPreorder α] [Std.LawfulOrderLT α]
    {a b : α} (stable : ¬¬a ≤ b → a ≤ b) : a ≤ b ↔ ¬b < a := by
  constructor
  · exact fun le lt => ((Std.LawfulOrderLT.lt_iff _ _).mp lt).2 le
  · intro no
    apply stable
    intro denied
    cases Std.IsLinearPreorder.le_total a b with
    | inl le => exact denied le
    | inr le => exact no ((Std.LawfulOrderLT.lt_iff _ _).mpr ⟨le, denied⟩)

/-- The weak equivalence needs stability only at the two comparisons involved. -/
theorem dualComparison {α : Type u} [LE α] [LT α] [Std.IsLinearPreorder α] [Std.LawfulOrderLT α]
    {a b c d : α} (ab : ¬¬a ≤ b → a ≤ b) (cd : ¬¬c ≤ d → c ≤ d)
    (strict : b < a ↔ d < c) : a ≤ b ↔ c ≤ d :=
  (stableComparison ab).trans ((Iff.intro (fun no lt => no (strict.mpr lt))
    (fun no lt => no (strict.mp lt))).trans (stableComparison cd).symm)

open Lean.Grind.Field.IsOrdered

theorem inverseNonnegativeIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @inv_nonneg_iff.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨inverseNonnegative, fun dne {_} _ _ _ _ _ _ {a} =>
    dualComparison (dne _) (dne _) (inv_neg_iff)⟩

theorem inverseNonpositiveIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @inv_nonpos_iff.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨inverseNonpositive, fun dne {_} _ _ _ _ _ _ {a} =>
    dualComparison (dne _) (dne _) (inv_pos_iff)⟩

theorem multiplyPositiveLeftIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @mul_le_mul_iff_of_pos_left.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨multiplyPositiveLeft, fun dne {_} _ _ _ _ _ _ {a b c} h =>
    dualComparison (dne _) (dne _) (mul_lt_mul_iff_of_pos_left h)⟩

theorem multiplyPositiveRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @mul_le_mul_iff_of_pos_right.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨multiplyPositiveRight, fun dne {_} _ _ _ _ _ _ {a b c} h =>
    dualComparison (dne _) (dne _) (mul_lt_mul_iff_of_pos_right h)⟩

theorem multiplyNegativeLeftIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @mul_le_mul_iff_of_neg_left.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨multiplyNegativeLeft, fun dne {_} _ _ _ _ _ _ {a b c} h =>
    dualComparison (dne _) (dne _) (mul_lt_mul_iff_of_neg_left h)⟩

theorem multiplyNegativeRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @mul_le_mul_iff_of_neg_right.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨multiplyNegativeRight, fun dne {_} _ _ _ _ _ _ {a b c} h =>
    dualComparison (dne _) (dne _) (mul_lt_mul_iff_of_neg_right h)⟩

theorem divideNegativeIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @le_mul_inv_iff_le_mul_of_neg.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨divideNegative, fun dne {_} _ _ _ _ _ _ a b {c} h =>
    dualComparison (dne _) (dne _) (mul_inv_lt_iff_mul_lt_of_neg _ _ h)⟩

theorem dividePositiveIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @le_mul_inv_iff_mul_le.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨dividePositive, fun dne {_} _ _ _ _ _ _ a b {c} h =>
    dualComparison (dne _) (dne _) (mul_inv_lt_iff_lt_mul _ _ h)⟩

theorem divideNegativeRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @mul_inv_le_iff_mul_le_of_neg.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨divideNegativeRight, fun dne {_} _ _ _ _ _ _ a c {b} h =>
    dualComparison (dne _) (dne _) (lt_mul_inv_iff_lt_mul_of_neg _ _ h)⟩


open Lean.Grind Std

private abbrev DNE := ∀ p : Prop, ¬¬p → p

private theorem splitLE {α : Type u} [LE α] [LT α] [LawfulOrderLT α] [IsPartialOrder α]
    (dne : DNE) {a b : α} (ab : a ≤ b) : a < b ∨ a = b := by
  apply dne
  intro no
  exact no (.inl ((LawfulOrderLT.lt_iff _ _).mpr
    ⟨ab, fun ba => no (.inr (IsPartialOrder.le_antisymm _ _ ab ba))⟩))

/-- The weak monotonicity of multiplication follows by splitting the two
input inequalities into strict comparison or equality. -/
private theorem multiplyLE {α : Type u} [Ring α] [LE α] [LT α] [IsPartialOrder α]
    [OrderedRing α] [LawfulOrderLT α] (dne : DNE) {a b c : α}
    (ab : a ≤ b) (hc : 0 ≤ c) : c*a ≤ c*b ∧ a*c ≤ b*c := by
  cases splitLE dne ab with
  | inr eq => cases eq; exact ⟨IsPreorder.le_refl _, IsPreorder.le_refl _⟩
  | inl lt =>
    cases splitLE dne hc with
    | inr eq =>
      cases eq
      rw [Semiring.zero_mul, Semiring.zero_mul, Semiring.mul_zero, Semiring.mul_zero]
      exact ⟨IsPreorder.le_refl _, IsPreorder.le_refl _⟩
    | inl pos => exact ⟨((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_lt_mul_of_pos_left lt pos)).1,
        ((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_lt_mul_of_pos_right lt pos)).1⟩

private theorem multiplyLEReversed {α : Type u} [Ring α] [LE α] [LT α] [IsPartialOrder α]
    [OrderedRing α] [LawfulOrderLT α] (dne : DNE) {a b c : α}
    (ab : a ≤ b) (hc : c ≤ 0) : c*b ≤ c*a ∧ b*c ≤ a*c := by
  cases splitLE dne ab with
  | inr eq => cases eq; exact ⟨IsPreorder.le_refl _, IsPreorder.le_refl _⟩
  | inl lt =>
    cases splitLE dne hc with
    | inr eq =>
      cases eq
      rw [Semiring.zero_mul, Semiring.zero_mul, Semiring.mul_zero, Semiring.mul_zero]
      exact ⟨IsPreorder.le_refl _, IsPreorder.le_refl _⟩
    | inl neg => exact ⟨((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_lt_mul_of_neg_left lt neg)).1,
        ((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_lt_mul_of_neg_right lt neg)).1⟩

private theorem productSigns {α : Type u} [Ring α] [LE α] [LT α] [LawfulOrderLT α]
    [IsLinearOrder α] [OrderedRing α] (dne : DNE) {a b : α} :
    0 ≤ a*b ↔ 0 ≤ a ∧ 0 ≤ b ∨ a ≤ 0 ∧ b ≤ 0 := by
  constructor
  · intro prod
    have four (a : α) : (0 : α) < a ∨ a = 0 ∨ a < 0 := by
      cases IsLinearPreorder.le_total 0 a with
      | inl le => exact (splitLE dne le).elim Or.inl (fun eq => .inr (.inl eq.symm))
      | inr le => exact .inr ((splitLE dne le).elim Or.inr Or.inl)
    have refl : (0 : α) ≤ 0 := IsPreorder.le_refl _
    cases four a with
    | inr h =>
      cases h with
      | inl eq => cases eq; exact (IsLinearPreorder.le_total 0 b).imp (fun le => ⟨refl, le⟩) (fun le => ⟨refl, le⟩)
      | inr lt =>
        cases four b with
        | inr h => exact .inr ⟨((LawfulOrderLT.lt_iff _ _).mp lt).1, h.elim (fun eq => eq ▸ refl) (fun neg => ((LawfulOrderLT.lt_iff _ _).mp neg).1)⟩
        | inl pos => exact False.elim (((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_neg_of_neg_of_pos lt pos)).2 prod)
    | inl lt =>
      cases IsLinearPreorder.le_total 0 b with
      | inl le => exact .inl ⟨((LawfulOrderLT.lt_iff _ _).mp lt).1, le⟩
      | inr le =>
        cases splitLE dne le with
        | inl neg => exact False.elim (((LawfulOrderLT.lt_iff _ _).mp (OrderedRing.mul_neg_of_pos_of_neg lt neg)).2 prod)
        | inr eq => exact .inl ⟨((LawfulOrderLT.lt_iff _ _).mp lt).1, eq ▸ refl⟩
  · intro signs
    cases signs with
    | inl h =>
      have le := (multiplyLE dne h.1 h.2).2
      rwa [Semiring.zero_mul] at le
    | inr h =>
      have le := (multiplyLEReversed dne h.1 h.2).2
      rwa [Semiring.zero_mul] at le

theorem ringNonnegativeLeftIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_le_mul_of_nonneg_left.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNonnegativeLeft, ?_⟩
  intro dne α _ _ _ _ _ _ a b c ab hc
  exact (multiplyLE dne ab hc).1

theorem ringNonnegativeRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_le_mul_of_nonneg_right.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNonnegativeRight, ?_⟩
  intro dne α _ _ _ _ _ _ a b c ab hc
  exact (multiplyLE dne ab hc).2

theorem ringNonpositiveLeftIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_le_mul_of_nonpos_left.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNonpositiveLeft, ?_⟩
  intro dne α _ _ _ _ _ _ a b c ab hc
  exact (multiplyLEReversed dne ab hc).1

theorem ringNonpositiveRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_le_mul_of_nonpos_right.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNonpositiveRight, ?_⟩
  intro dne α _ _ _ _ _ _ a b c ab hc
  exact (multiplyLEReversed dne ab hc).2

theorem ringNegativeProductIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_nonneg_of_nonpos_of_nonpos.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNegativeProduct, ?_⟩
  intro dne α _ _ _ _ _ _ a b ha hb
  have le := (multiplyLEReversed dne ha hb).2
  rwa [Semiring.zero_mul] at le

theorem ringMixedRightIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_nonpos_of_nonneg_of_nonpos.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringMixedRight, ?_⟩
  intro dne α _ _ _ _ _ _ a b ha hb
  have le := (multiplyLE dne hb ha).1
  rwa [Semiring.mul_zero] at le

theorem ringMixedLeftIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_nonpos_of_nonpos_of_nonneg.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringMixedLeft, ?_⟩
  intro dne α _ _ _ _ _ _ a b ha hb
  have le := (multiplyLE dne ha hb).2
  rwa [Semiring.zero_mul] at le

theorem ringNonnegativeProductIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_nonneg.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringNonnegativeProduct, ?_⟩
  intro dne α _ _ _ _ _ _ a b ha hb
  have le := (multiplyLE dne ha hb).2
  rwa [Semiring.zero_mul] at le

theorem ringProductSignsIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.mul_nonneg_iff.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringProductSigns, ?_⟩
  intro dne α _ _ _ _ _ _ a b
  exact productSigns dne

theorem ringSquareIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @OrderedRing.sq_nonneg.{0}) ↔ ∀ p : Prop, ¬¬p → p := by
  refine ⟨ringSquare, ?_⟩
  intro dne α _ _ _ _ _ _ a
  rw [Semiring.pow_two]
  exact (productSigns dne).mpr ((IsLinearPreorder.le_total 0 a).imp (fun h => ⟨h,h⟩) (fun h => ⟨h,h⟩))

theorem moduleConeIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @Linarith.not_lt_norm.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨moduleCone, fun dne => WeakRingOrder.linearRule.mpr (fun _ h => dne _ h)⟩

theorem ringConeIff [Inhabited Sound] [Inhabited TruthExt] :
    (type_of% @CommRing.not_lt_norm.{0}) ↔ ∀ p : Prop, ¬¬p → p :=
  ⟨ringCone, fun dne => WeakRingOrder.commRingRule.mpr (fun _ h => dne _ h)⟩

namespace TwoWorlds

@[expose] def equalAt (w : Bool) (a b : R) := bif w then a.1 = b.1 else a = b
@[expose] def leAt (w : Bool) (a b : R) := weak (w = true) a b
@[expose] def later (w v : Bool) := w = true → v = true

private theorem equality {a b : R} (h : a = b) (w : Bool) : equalAt w a b := by
  cases w
  · exact h
  · exact congrArg Prod.fst h


/-- Refinement preserves equality. Equality of representatives is full equality
at the root and equality of constant terms at the leaf. -/
theorem equalSpec (w : Bool) (a b : R) :
    equalAt w a b ↔ a = b ∨ w = true ∧ a.1 = b.1 := by
  cases w with
  | false => exact ⟨Or.inl, (·.elim id (fun h => nomatch h.1))⟩
  | true => exact ⟨fun h => .inr ⟨rfl, h⟩, (·.elim (congrArg Prod.fst) And.right)⟩

theorem equalityPersists (w v : Bool) (h : later w v) (a b : R) (eq : equalAt w a b) :
    equalAt v a b := (equalSpec v a b).mpr <|
  ((equalSpec w a b).mp eq).imp_right fun k => ⟨h k.1, k.2⟩

/-- Weak comparison factors through the equality at each stage. -/
theorem comparisonRespects (w : Bool) {a b x y : R} (ax : equalAt w a x) (by' : equalAt w b y) :
    leAt w a b ↔ leAt w x y := by
  have equiv {m n : R} (e : equalAt w m n) : leAt w m n ∧ leAt w n m := by
    cases (equalSpec w m n).mp e with
    | inl eq => cases eq; exact ⟨weakRefl _ _, weakRefl _ _⟩
    | inr k => exact ⟨.inr ⟨k.2, .inl k.1⟩, .inr ⟨k.2.symm, .inl k.1⟩⟩
  have ax' := equiv ax
  have by'' := equiv by'
  exact ⟨fun h => weakTrans ax'.2 (weakTrans h by''.1),
    fun h => weakTrans ax'.1 (weakTrans h by''.2)⟩

/-- Every leaf section has a root representative. At the root ε is distinct
from zero as a polynomial, yet fails persistent nonzero because they agree at the leaf. -/
theorem infinitesimal :
    (∀ q : Rat, (scalar q).1 = q) ∧
    ¬equalAt false epsilon (scalar 0) ∧ equalAt true epsilon (scalar 0) ∧
    ¬(∀ v, later false v → ¬equalAt v epsilon (scalar 0)) :=
  ⟨fun _ => rfl, fun h => (by decide +kernel : (1 : Rat) ≠ 0) (congrArg (fun x : R => x.2.1) h),
    rfl, fun h => h true (fun _ => rfl) rfl⟩

/-- An inequality at a world persists through all its refinements. Nonzero
therefore tests the constant term, even at the root. -/
theorem nonzero (w : Bool) (a : R) :
    (∀ v, later w v → ¬equalAt v a (scalar 0)) ↔ a.1 ≠ 0 := by
  constructor
  · exact fun h => h true (fun _ => rfl)
  · intro nz v _
    cases v
    · exact fun eq => nz (congrArg Prod.fst eq)
    · exact nz

@[expose] def natPower (a : R) : Nat → R
  | 0 => scalar 1
  | n+1 => mul (natPower a n) a

@[expose] def intPower (a : R) : Int → R
  | .ofNat n => natPower a n
  | .negSucc n => inv (natPower a (n + 1))

/-- The root realizes the pinned commutative ring operations, casts and powers. -/
@[expose, instance_reducible] def rootRing : Lean.Grind.CommRing R where
  add := add
  mul := mul
  neg := neg
  sub a b := add a (neg b)
  npow := ⟨natPower⟩
  ofNat n := ⟨scalar (OfNat.ofNat n)⟩
  natCast := ⟨fun n => scalar (n : Rat)⟩
  intCast := ⟨fun i => scalar (i : Rat)⟩
  nsmul := ⟨fun n a => mul (scalar (n : Rat)) a⟩
  zsmul := ⟨fun i a => mul (scalar (i : Rat)) a⟩
  add_zero := addZero
  add_comm := addCommutative
  add_assoc := addAssociative
  mul_assoc := mulAssociative
  mul_comm := mulCommutative
  mul_one := mulOne
  one_mul a := (mulCommutative ..).trans (mulOne a)
  mul_zero := mulZero
  zero_mul a := (mulCommutative ..).trans (mulZero a)
  left_distrib := distribute
  right_distrib a b c := (mulCommutative ..).trans ((distribute c a b).trans
      (congr (congrArg add (mulCommutative c a)) (mulCommutative c b)))
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  neg_add_cancel := addNegative
  sub_eq_add_neg _ _ := rfl
  neg_zsmul := negScale
  ofNat_succ n := triple (Lean.Grind.Semiring.ofNat_succ (α := Rat) n) (Rat.add_zero _).symm (Rat.add_zero _).symm
  intCast_neg i := triple (Rat.intCast_neg i) Rat.neg_zero.symm Rat.neg_zero.symm

private theorem powerNegative (a : R) (n : Int) : intPower a (-n) = inv (intPower a n) := by
  cases n with
  | ofNat n =>
    cases n with
    | zero => exact (by decide +kernel : scalar 1 = inv (scalar 1))
    | succ _ => rfl
  | negSucc _ => exact (inverseInvolutive _).symm

@[expose] def divide (a b : R) := mul a (inv b)

/-- The seven field laws use equality at the current world and persistent
negation for the two occurrences of inequality. -/
theorem fieldLaws (w : Bool) :
    (∀ a b, equalAt w (divide a b) (mul a (inv b))) ∧
    (∀ v, later w v → ¬equalAt v (scalar 0) (scalar 1)) ∧
    equalAt w (inv (scalar 0)) (scalar 0) ∧
    (∀ a, (∀ v, later w v → ¬equalAt v a (scalar 0)) → equalAt w (mul a (inv a)) (scalar 1)) ∧
    (∀ a, equalAt w (intPower a 0) (scalar 1)) ∧
    (∀ a (n : Nat), equalAt w (intPower a (n+1 : Int)) (mul (intPower a (n : Int)) a)) ∧
    (∀ a (n : Int), equalAt w (intPower a (-n)) (inv (intPower a n))) := by
  have distinct : ∀ v : Bool, ¬equalAt v (scalar 0) (scalar 1) := by
    intro v
    cases v
    · exact fun eq => (by decide +kernel : (0 : Rat) ≠ 1) (congrArg Prod.fst eq)
    · exact (by decide +kernel : (0 : Rat) ≠ 1)
  exact ⟨fun _ _ => equality rfl w, fun v _ => distinct v, equality invZero w,
    fun a apart => equality (mulInverse a ((nonzero w a).mp apart)) w,
    fun _ => equality rfl w, fun _ _ => equality rfl w, fun a n => equality (powerNegative a n) w⟩

/-- Projection to the leaf respects all generating operations. All casts are
scalars. The recursion for powers also respects the projection. -/
theorem operations (a b : R) (q : Rat) (n : Int) :
    (scalar q).1 = q ∧ (add a b).1 = a.1+b.1 ∧ (neg a).1 = -a.1 ∧
    (mul a b).1 = a.1*b.1 ∧ (inv a).1 = a.1⁻¹ ∧ (divide a b).1 = a.1*b.1⁻¹ ∧
    (∀ x y : R, x.1 = y.1 → (intPower x n).1 = (intPower y n).1) := by
  refine ⟨rfl, rfl, rfl, rfl, inverseConstant a, congrArg (a.1 * ·) (inverseConstant b), ?_⟩
  intro x y eq
  have powers (k : Nat) : (natPower x k).1 = (natPower y k).1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      change (natPower x k).1 * x.1 = (natPower y k).1 * y.1
      exact congr (congrArg (HMul.hMul (α := Rat)) ih) eq
  cases n with
  | ofNat k => exact powers k
  | negSucc k => exact (inverseConstant _).trans ((congrArg Inv.inv (powers (k+1))).trans (inverseConstant _).symm)

theorem strictSpec (w : Bool) (a b : R) :
    a.1 < b.1 ↔ leAt w a b ∧ ∀ v, later w v → ¬leAt v b a := by
  constructor
  · intro ab
    exact ⟨.inl ab, fun _ _ ba => ba.elim (fun h => Rat.lt_irrefl (ltTrans ab h))
      (fun h => Rat.lt_irrefl (h.1 ▸ ab))⟩
  · rintro ⟨h, no⟩
    exact h.elim id (fun eq => False.elim (no true (fun _ => rfl) (.inr ⟨eq.1.symm, .inl rfl⟩)))

theorem orderLaws (w : Bool) (a b c : R) :
    leAt w a a ∧ (leAt w a b → leAt w b c → leAt w a c) ∧
    (leAt w a b → leAt w b a → equalAt w a b) ∧
    (leAt w a b ∨ leAt w b a) ∧ (leAt w a b ↔ leAt w (add a c) (add b c)) ∧
    (∀ v, later w v → leAt w a b → leAt v a b) := by
  refine ⟨weakRefl _ _, weakTrans, ?_, weakTotal _ _ _, weakAdd _ _ _ _, ?_⟩
  · intro ab ba
    cases weakBoth ab ba with
    | inl eq => exact equality eq w
    | inr h => cases h.1; exact h.2
  · intro v h ab
    exact ab.imp_right fun k => ⟨k.1, k.2.imp_left h⟩

theorem orderedProducts (a b c : R) :
    (scalar 0).1 < (scalar 1).1 ∧
    (a.1 < b.1 → (scalar 0).1 < c.1 → (mul c a).1 < (mul c b).1) ∧
    (a.1 < b.1 → (scalar 0).1 < c.1 → (mul a c).1 < (mul b c).1) :=
  ⟨by decide +kernel, Rat.mul_lt_mul_of_pos_left, Rat.mul_lt_mul_of_pos_right⟩

private instance (a b : R) : Decidable (leAt false a b) := by unfold leAt weak tie; infer_instance

/-- Each pair gives one true side of the original equivalence and one failing
side at the root. The strict sign of the multiplier persists at both worlds. -/
theorem inverseFailures :
    (leAt false (scalar 0) epsilon ∧ ¬leAt false (scalar 0) (inv epsilon)) ∧
    (leAt false (neg epsilon) (scalar 0) ∧ ¬leAt false (inv (neg epsilon)) (scalar 0)) := by
  decide +kernel

theorem multiplicationFailures :
    (scalar 0).1 < unit.1 ∧ minusUnit.1 < (scalar 0).1 ∧ leAt false (scalar 0) epsilon ∧
    ¬leAt false (mul unit (scalar 0)) (mul unit epsilon) ∧
    ¬leAt false (mul (scalar 0) unit) (mul epsilon unit) ∧
    ¬leAt false (mul minusUnit epsilon) (mul minusUnit (scalar 0)) ∧
    ¬leAt false (mul epsilon minusUnit) (mul (scalar 0) minusUnit) := by
  decide +kernel

theorem divisionFailures :
    (leAt false (mul epsilon unit) (scalar 0) ∧ ¬leAt false epsilon (divide (scalar 0) unit)) ∧
    (leAt false (scalar 0) (mul epsilon minusUnit) ∧ ¬leAt false epsilon (divide (scalar 0) minusUnit)) ∧
    (leAt false (divide (scalar 0) minusUnit) epsilon ∧ ¬leAt false (mul epsilon minusUnit) (scalar 0)) := by
  decide +kernel

end TwoWorlds

open Lean InitKernelPort OmegaChecks.InitPort

/-- Replay the commutative ring, forced field and order laws, and the nine
root failures against the published strict rational arithmetic. -/
def replay (source strict : Environment) : IO Unit := do
  let mut kernel := strict.toKernelEnv
  let roots := #[``inverseNonnegative, ``inverseNonpositive, ``multiplyPositiveLeft, ``multiplyPositiveRight,
    ``multiplyNegativeLeft, ``multiplyNegativeRight, ``dividePositive, ``divideNegative, ``divideNegativeRight,
    ``ringNonnegativeLeft, ``ringNonnegativeRight, ``ringNonpositiveLeft, ``ringNonpositiveRight,
    ``ringNegativeProduct, ``ringMixedRight, ``ringMixedLeft, ``ringNonnegativeProduct,
    ``ringProductSigns, ``ringSquare, ``moduleCone, ``ringCone,
    ``inverseNonnegativeIff, ``inverseNonpositiveIff, ``multiplyPositiveLeftIff,
    ``multiplyPositiveRightIff, ``multiplyNegativeLeftIff, ``multiplyNegativeRightIff,
    ``divideNegativeIff, ``dividePositiveIff, ``divideNegativeRightIff,
    ``ringNonnegativeLeftIff, ``ringNonnegativeRightIff, ``ringNonpositiveLeftIff, ``ringNonpositiveRightIff,
    ``ringNegativeProductIff, ``ringMixedRightIff, ``ringMixedLeftIff, ``ringNonnegativeProductIff,
    ``ringProductSignsIff, ``ringSquareIff, ``moduleConeIff, ``ringConeIff,
    ``TwoWorlds.rootRing, ``TwoWorlds.fieldLaws, ``TwoWorlds.operations,
    ``TwoWorlds.equalSpec, ``TwoWorlds.equalityPersists, ``TwoWorlds.comparisonRespects, ``TwoWorlds.infinitesimal,
    ``TwoWorlds.nonzero, ``TwoWorlds.strictSpec, ``TwoWorlds.orderLaws, ``TwoWorlds.orderedProducts,
    ``TwoWorlds.inverseFailures, ``TwoWorlds.multiplicationFailures, ``TwoWorlds.divisionFailures]
  for root in roots do
    kernel ← restoreEvidence source kernel root
  discard <| replayStrict kernel (roots.map portName)

end
end OmegaChecks.InitBoundaries.OrderedFieldModel
