/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Geometry.BargmannGram.Polynomial

/-!
Omega original.

Checked certificates for integer inequalities. A certificate branches on the sign of an integer
expression or on a given alternative between two lists of inequalities, and closes each branch by
a nonnegative combination of the available inequalities.
-/

noncomputable section

@[expose] public section

namespace Omega.NonnegativityCertificate

open Geometry.BargmannGram.Polynomial (Terms Expr)

/-- Every listed expression has a nonnegative value. -/
def AllNonneg (v : Nat → Int) : List Expr → Prop :=
  List.rec True (fun e _ rest => And (Int.NonNeg (e.eval v)) rest)

/-- The combination of listed expressions with the listed natural weights. -/
def combine (weights : List Nat) (hypotheses : List Expr) : Expr :=
  (List.rec (motive := fun _ => List Expr → Expr)
    (fun _ => .const (Int.ofNat Nat.zero))
    (fun w _ next hs => List.rec (.const (Int.ofNat Nat.zero))
      (fun h rest _ => Nat.rec (next rest)
        (fun k _ => ((Expr.const (Int.ofNat k.succ)).mul h).add (next rest)) w) hs)
    weights) hypotheses

/-- The `count` decimal digits of a number below `10 ^ count` as weights, starting with the units
digit. Each digit is found by subtracting a power of ten at most nine times, so that no quotient has
to be computed when a certificate is evaluated. -/
def digits (count number : Nat) : List Nat :=
  Nat.rec (motive := fun _ => Nat → List Nat → List Nat) (fun _ found => found)
    (fun place next n found =>
      Nat.rec (motive := fun _ => Nat → Nat → List Nat)
        (fun rest digit => next rest (.cons digit found))
        (fun _ again rest digit => Bool.rec (next rest (.cons digit found))
          (again (Nat.sub rest (Nat.pow 10 place)) digit.succ)
          (Nat.ble (Nat.pow 10 place) rest))
        9 n Nat.zero)
    count number .nil

/-- The normalized expression is the empty sum. -/
def isZero (e : Expr) : Bool :=
  Terms.rec Bool.true (fun _ _ _ _ => Bool.false) e.normalize

/-- Two lists of expressions, at least one of which has only nonnegative values. -/
structure Alternative where
  left : List Expr
  right : List Expr

/-- Every listed alternative holds. -/
def AllHold (v : Nat → Int) : List Alternative → Prop :=
  List.rec True (fun d _ rest => And (Or (AllNonneg v d.left) (AllNonneg v d.right)) rest)

/-- A branching certificate for an integer inequality. -/
inductive Certificate where
  /-- The goal times the successor of `scale` is the weighted sum plus `slack`. -/
  | close (scale slack : Nat) (weights : List Nat)
  /-- The weighted sum plus the successor of `slack` vanishes. -/
  | absurd (slack : Nat) (weights : List Nat)
  /-- Assume first that the expression is nonnegative, then that it is at most minus one. -/
  | split (e : Expr) (nonnegative negative : Certificate)
  /-- Branch on the next alternative. -/
  | cases (left right : Certificate)
  /-- Drop the next alternative. -/
  | skip (rest : Certificate)

namespace Certificate

/-- Check a certificate for a goal under a list of hypotheses and a list of alternatives. -/
def checkWith (goal : Expr) (c : Certificate) : List Expr → List Alternative → Bool :=
  Certificate.rec (motive := fun _ => List Expr → List Alternative → Bool)
    (fun scale slack weights hs _ =>
      isZero ((((Expr.const (Int.ofNat scale.succ)).mul goal)).sub
        ((combine weights hs).add (.const (Int.ofNat slack)))))
    (fun slack weights hs _ => isZero ((combine weights hs).add (.const (Int.ofNat slack.succ))))
    (fun e _ _ left right hs ds =>
      Bool.rec Bool.false (right (.cons (e.neg.sub (.const Int.one)) hs) ds)
        (left (.cons e hs) ds))
    (fun _ _ left right hs ds => List.rec Bool.false
      (fun d ds _ => Bool.rec Bool.false (right (List.append d.right hs) ds)
        (left (List.append d.left hs) ds)) ds)
    (fun _ next hs ds => List.rec Bool.false (fun _ ds _ => next hs ds) ds) c

/-- Check a certificate for a goal under a list of hypotheses. -/
def check (goal : Expr) (c : Certificate) (hs : List Expr) : Bool :=
  c.checkWith goal hs .nil

end Certificate

private theorem isZero_eval (v : Nat → Int) (e : Expr) :
    Eq (isZero e) Bool.true → Eq (e.eval v) Int.zero :=
  let law := fun t : Terms =>
    Eq (Terms.rec (motive := fun _ => Bool) Bool.true (fun _ _ _ _ => Bool.false) t) Bool.true →
      Eq (t.eval v) Int.zero
  have core : law e.normalize := Terms.rec (motive := law) (fun _ => rfl)
    (fun _ _ _ _ h => False.elim (Bool.noConfusion h)) e.normalize
  fun h => (Expr.sound v e).symm.trans (core h)

private theorem combine_nonneg (v : Nat → Int) (weights : List Nat) :
    ∀ hs : List Expr, AllNonneg v hs → Int.NonNeg ((combine weights hs).eval v) :=
  List.rec (motive := fun ws =>
    ∀ hs : List Expr, AllNonneg v hs → Int.NonNeg ((combine ws hs).eval v))
    (fun _ _ => Int.NonNeg.mk Nat.zero)
    (fun w ws ih hs => List.rec (motive := fun hs =>
      AllNonneg v hs → Int.NonNeg ((combine (.cons w ws) hs).eval v))
      (fun _ => Int.NonNeg.mk Nat.zero)
      (fun h rest _ all => Nat.rec
        (motive := fun w => Int.NonNeg ((combine (.cons w ws) (.cons h rest)).eval v))
        (ih rest all.right)
        (fun k _ => Int.nonneg_add (Int.nonneg_mul (Int.NonNeg.mk k.succ) all.left)
          (ih rest all.right)) w) hs)
    weights

/-- An integer is at least zero exactly when it is nonnegative. -/
theorem zero_le_iff (a : Int) : Iff (Int.zero.le a) (Int.NonNeg a) :=
  Iff.intro (Eq.subst (motive := Int.NonNeg) (Int.sub_zero a))
    (Eq.subst (motive := Int.NonNeg) (Int.sub_zero a).symm)

/-- An integer is nonnegative or its negative is at least one. -/
theorem sign_cases (a : Int) : Or (Int.NonNeg a) (Int.NonNeg (a.neg.sub Int.one)) :=
  Int.rec (motive := fun a => Or (Int.NonNeg a) (Int.NonNeg (a.neg.sub Int.one)))
    (fun n => Or.inl (Int.NonNeg.mk n))
    (fun n => Or.inr (Eq.subst (motive := Int.NonNeg)
      (Int.add_sub_cancel (Int.ofNat n) Int.one).symm (Int.NonNeg.mk n))) a

private theorem both_true (a b : Bool) :
    Eq (Bool.rec Bool.false b a) Bool.true → And (Eq a Bool.true) (Eq b Bool.true) :=
  Bool.rec (motive := fun a => Eq (Bool.rec Bool.false b a) Bool.true →
    And (Eq a Bool.true) (Eq b Bool.true))
    (fun h => False.elim (Bool.noConfusion h)) (fun h => And.intro rfl h) a

private theorem nonneg_add_succ_ne_zero {a : Int} (h : Int.NonNeg a) (slack : Nat) :
    Not (Eq (a.add (Int.ofNat slack.succ)) Int.zero) :=
  Int.NonNeg.rec (motive := fun a _ => Not (Eq (a.add (Int.ofNat slack.succ)) Int.zero))
    (fun n => Int.ofNat_succ_ne_zero (n.add slack)) h

private theorem allNonneg_append (v : Nat → Int) (hs : List Expr) (all : AllNonneg v hs) :
    ∀ ks : List Expr, AllNonneg v ks → AllNonneg v (List.append ks hs) :=
  List.rec (motive := fun ks => AllNonneg v ks → AllNonneg v (List.append ks hs))
    (fun _ => all) (fun _ _ ih h => And.intro h.left (ih h.right))

/-- A checked certificate proves that its goal is nonnegative whenever its hypotheses are
nonnegative and its alternatives hold. -/
theorem nonneg_with (v : Nat → Int) (goal : Expr) (c : Certificate) :
    ∀ (hs : List Expr) (ds : List Alternative), Eq (c.checkWith goal hs ds) Bool.true →
      AllNonneg v hs → AllHold v ds → Int.NonNeg (goal.eval v) :=
  Certificate.rec (motive := fun c =>
    ∀ (hs : List Expr) (ds : List Alternative), Eq (c.checkWith goal hs ds) Bool.true →
      AllNonneg v hs → AllHold v ds → Int.NonNeg (goal.eval v))
    (fun scale slack weights hs _ ok all _ =>
      have same := Int.sub_eq_zero.mp (isZero_eval v _ ok)
      have positive := Eq.subst (motive := Int.NonNeg) same.symm
        (Int.nonneg_add (combine_nonneg v weights hs all) (Int.NonNeg.mk slack))
      (Int.nonneg_mul_ofNat_succ (goal.eval v) scale).mp
        (Eq.subst (motive := Int.NonNeg) (Int.mul_comm _ _) positive))
    (fun slack weights hs _ ok all _ =>
      False.elim (nonneg_add_succ_ne_zero (combine_nonneg v weights hs all) slack
        (isZero_eval v _ ok)))
    (fun e _ _ left right hs ds ok all alt =>
      have parts := both_true _ _ ok
      (sign_cases (e.eval v)).elim
        (fun h => left (.cons e hs) ds parts.left (And.intro h all) alt)
        (fun h => right (.cons (e.neg.sub (.const Int.one)) hs) ds parts.right
          (And.intro h all) alt))
    (fun l r left right hs => List.rec (motive := fun ds =>
      Eq ((Certificate.cases l r).checkWith goal hs ds) Bool.true →
        AllNonneg v hs → AllHold v ds → Int.NonNeg (goal.eval v))
      (fun ok _ _ => False.elim (Bool.noConfusion ok))
      (fun d ds _ ok all alt =>
        have parts := both_true _ _ ok
        alt.left.elim
          (fun h => left (List.append d.left hs) ds parts.left
            (allNonneg_append v hs all d.left h) alt.right)
          (fun h => right (List.append d.right hs) ds parts.right
            (allNonneg_append v hs all d.right h) alt.right)))
    (fun c next hs => List.rec (motive := fun ds =>
      Eq ((Certificate.skip c).checkWith goal hs ds) Bool.true →
        AllNonneg v hs → AllHold v ds → Int.NonNeg (goal.eval v))
      (fun ok _ _ => False.elim (Bool.noConfusion ok))
      (fun _ ds _ ok all alt => next hs ds ok all alt.right)) c

/-- A checked certificate proves that its goal is nonnegative whenever its hypotheses are. -/
theorem nonneg (v : Nat → Int) (goal : Expr) (c : Certificate) (hs : List Expr)
    (ok : Eq (c.check goal hs) Bool.true) (all : AllNonneg v hs) : Int.NonNeg (goal.eval v) :=
  nonneg_with v goal c hs .nil ok all True.intro

/-- Check one certificate for each listed goal under the same hypotheses and alternatives. -/
def checkAllWith (goals : List Expr) (certificates : List Certificate) (hs : List Expr)
    (ds : List Alternative) : Bool :=
  (List.rec (motive := fun _ => List Certificate → Bool) (fun _ => Bool.true)
    (fun goal _ next cs => List.rec Bool.false
      (fun c rest _ => Bool.rec Bool.false (next rest) (c.checkWith goal hs ds)) cs)
    goals) certificates

/-- Check one certificate for each listed goal under the same hypotheses. -/
def checkAll (goals : List Expr) (certificates : List Certificate) (hs : List Expr) : Bool :=
  checkAllWith goals certificates hs .nil

/-- Checked certificates prove every listed goal from the hypotheses and the alternatives. -/
theorem all_nonneg_with (v : Nat → Int) (hs : List Expr) (ds : List Alternative)
    (all : AllNonneg v hs) (alt : AllHold v ds) (goals : List Expr) :
    ∀ certificates : List Certificate,
      Eq (checkAllWith goals certificates hs ds) Bool.true → AllNonneg v goals :=
  List.rec (motive := fun goals => ∀ certificates : List Certificate,
    Eq (checkAllWith goals certificates hs ds) Bool.true → AllNonneg v goals)
    (fun _ _ => True.intro)
    (fun goal rest ih certificates => List.rec (motive := fun cs =>
      Eq (checkAllWith (.cons goal rest) cs hs ds) Bool.true → AllNonneg v (.cons goal rest))
      (fun h => False.elim (Bool.noConfusion h))
      (fun c cs _ ok =>
        have parts := both_true _ _ ok
        And.intro (nonneg_with v goal c hs ds parts.left all alt) (ih cs parts.right))
      certificates)
    goals

/-- Checked certificates prove that every listed goal is nonnegative. -/
theorem all_nonneg (v : Nat → Int) (hs : List Expr) (all : AllNonneg v hs) (goals : List Expr)
    (certificates : List Certificate) (ok : Eq (checkAll goals certificates hs) Bool.true) :
    AllNonneg v goals :=
  all_nonneg_with v hs .nil all True.intro goals certificates ok

/-- Check one certificate for each listed goal, where each goal may also use the goals before
it. The hypotheses of a goal are the earlier goals, the latest first, and then the given ones. -/
def checkChain (goals : List Expr) (certificates : List Certificate) (hs : List Expr)
    (ds : List Alternative) : Bool :=
  (List.rec (motive := fun _ => List Certificate → List Expr → Bool) (fun _ _ => Bool.true)
    (fun goal _ next cs hs => List.rec Bool.false
      (fun c rest _ => Bool.rec Bool.false (next rest (.cons goal hs)) (c.checkWith goal hs ds))
      cs)
    goals) certificates hs

/-- Checked certificates prove a list of goals one after the other. -/
theorem chain (v : Nat → Int) (ds : List Alternative) (alt : AllHold v ds) (goals : List Expr) :
    ∀ (certificates : List Certificate) (hs : List Expr),
      Eq (checkChain goals certificates hs ds) Bool.true → AllNonneg v hs → AllNonneg v goals :=
  List.rec (motive := fun goals => ∀ (certificates : List Certificate) (hs : List Expr),
    Eq (checkChain goals certificates hs ds) Bool.true → AllNonneg v hs → AllNonneg v goals)
    (fun _ _ _ _ => True.intro)
    (fun goal rest ih certificates hs => List.rec (motive := fun cs =>
      Eq (checkChain (.cons goal rest) cs hs ds) Bool.true → AllNonneg v hs →
        AllNonneg v (.cons goal rest))
      (fun h _ => False.elim (Bool.noConfusion h))
      (fun c cs _ ok all =>
        have parts := both_true _ _ ok
        have first := nonneg_with v goal c hs ds parts.left all alt
        And.intro first (ih cs (.cons goal hs) parts.right (And.intro first all)))
      certificates)
    goals

/-- Two checked certificates prove an equality from the hypotheses. -/
theorem equal (v : Nat → Int) (a b : Expr) (hs : List Expr) (below above : Certificate)
    (lower : Eq (below.check (b.sub a) hs) Bool.true)
    (upper : Eq (above.check (a.sub b) hs) Bool.true) (all : AllNonneg v hs) :
    Eq (a.eval v) (b.eval v) :=
  Int.le_antisymm (nonneg v (b.sub a) below hs lower all) (nonneg v (a.sub b) above hs upper all)

/-- A checked certificate for the goal minus one refutes its hypotheses. -/
theorem refute (v : Nat → Int) (hs : List Expr) (c : Certificate)
    (ok : Eq (c.check (.const (Int.negSucc Nat.zero)) hs) Bool.true) (all : AllNonneg v hs) :
    False :=
  Int.not_nonneg_negSucc Nat.zero (nonneg v (.const (Int.negSucc Nat.zero)) c hs ok all)

/-- Branch on the sign of an expression, recording the outcome as a hypothesis. -/
theorem branch (v : Nat → Int) (e : Expr) {hs : List Expr} {P : Prop} (all : AllNonneg v hs)
    (nonnegative : AllNonneg v (.cons e hs) → P)
    (negative : AllNonneg v (.cons (e.neg.sub (.const Int.one)) hs) → P) : P :=
  (sign_cases (e.eval v)).elim (fun h => nonnegative (And.intro h all))
    (fun h => negative (And.intro h all))

/-- The larger of an integer and zero. -/
def clamp (t : Int) : Int := Int.ofNat t.toNat

/-- A clamped value is nonnegative. -/
theorem clamp_nonneg (t : Int) : Int.NonNeg (clamp t) := .mk t.toNat

/-- A clamped value is at least the integer. -/
theorem clamp_ge (t : Int) : Int.NonNeg ((clamp t).sub t) :=
  Int.rec (motive := fun t => Int.NonNeg ((clamp t).sub t))
    (fun n => Int.le_refl (.ofNat n)) (fun n => .mk (Nat.zero.add n.succ)) t

/-- The two cases of a clamped value, as an alternative between lists of inequalities. -/
def clampAlternative (p t : Expr) : Alternative :=
  ⟨.cons t (.cons (p.sub t) (.cons (t.sub p) .nil)),
    .cons (t.neg.sub (.const Int.one)) (.cons p (.cons p.neg .nil))⟩

/-- The clamped value is nonnegative and at least the integer, and it equals the integer when that
is nonnegative and zero otherwise. -/
theorem clamp_cases (v : Nat → Int) (p t : Expr) (h : Eq (p.eval v) (clamp (t.eval v))) :
    Or (AllNonneg v (clampAlternative p t).left) (AllNonneg v (clampAlternative p t).right) :=
  let law := fun q u : Int => Or
    (And (Int.NonNeg u) (And (Int.NonNeg (q.sub u)) (And (Int.NonNeg (u.sub q)) True)))
    (And (Int.NonNeg (u.neg.sub Int.one)) (And (Int.NonNeg q) (And (Int.NonNeg q.neg) True)))
  have core : ∀ u : Int, law (clamp u) u := Int.rec
    (fun n => Or.inl ⟨.mk n, Int.le_refl _, Int.le_refl _, True.intro⟩)
    (fun n => Or.inr ⟨(sign_cases (Int.negSucc n)).elim
      (fun h => False.elim (Int.not_nonneg_negSucc n h)) (fun h => h),
      .mk Nat.zero, .mk Nat.zero, True.intro⟩)
  Eq.subst (motive := fun q => law q (t.eval v)) h.symm (core (t.eval v))

/-- The assignment that lists the given integers and is zero afterwards. -/
def values (list : List Int) : Nat → Int :=
  List.rec (fun _ => Int.zero) (fun a _ rest => Expr.bind a rest) list

/-- Two integers are equal, as a pair of expressions with nonnegative values. -/
def same (s t : Expr) (hs : List Expr) : List Expr := .cons (t.sub s) (.cons (s.sub t) hs)

/-- An equality of values extends the list of nonnegative hypotheses by both differences. -/
theorem with_same (v : Nat → Int) {s t : Expr} {hs : List Expr}
    (h : Eq (s.eval v) (t.eval v)) (all : AllNonneg v hs) : AllNonneg v (same s t hs) :=
  And.intro (Int.le_of_eq h) (And.intro (Int.le_of_eq h.symm) all)

/-- An expression built from variables and natural constants by sums and products only. -/
def isPositive (e : Expr) : Bool :=
  Expr.rec (fun _ => .true) (fun c => Int.rec (fun _ => .true) (fun _ => .false) c)
    (fun _ _ a b => Bool.rec .false b a) (fun _ _ a b => Bool.rec .false b a) (fun _ _ => .false) e

/-- Such an expression is nonnegative when all variables are. -/
theorem nonneg_of_isPositive (v : Nat → Int) (vars : ∀ i, Int.NonNeg (v i)) (e : Expr) :
    Eq (isPositive e) Bool.true → Int.NonNeg (e.eval v) :=
  Expr.rec (motive := fun e => Eq (isPositive e) Bool.true → Int.NonNeg (e.eval v))
    (fun i _ => vars i)
    (fun c => Int.rec (motive := fun c => Eq (isPositive (.const c)) Bool.true → Int.NonNeg c)
      (fun n _ => .mk n) (fun _ h => Bool.noConfusion h) c)
    (fun a b ha hb h => match both_true (isPositive a) (isPositive b) h with
      | ⟨p, q⟩ => Int.nonneg_add (ha p) (hb q))
    (fun a b ha hb h => match both_true (isPositive a) (isPositive b) h with
      | ⟨p, q⟩ => Int.nonneg_mul (ha p) (hb q))
    (fun _ _ h => Bool.noConfusion h) e

/-- An expression that expands to a sum of products of nonnegative variables is nonnegative. -/
theorem nonneg_by (v : Nat → Int) (vars : ∀ i, Int.NonNeg (v i)) (e form : Expr)
    (same : Eq form.normalize e.normalize) (positive : Eq (isPositive form) Bool.true) :
    Int.NonNeg (e.eval v) :=
  Eq.subst (motive := Int.NonNeg) (Expr.certify v form e same)
    (nonneg_of_isPositive v vars form positive)

/-- A finite list of nonnegative integers, continued by zero, is nonnegative everywhere. -/
theorem values_nonneg (l : List Int)
    (h : List.rec (motive := fun _ => Prop) True (fun a _ rest => And (Int.NonNeg a) rest) l) :
    ∀ i, Int.NonNeg (values l i) :=
  List.rec (motive := fun l =>
      List.rec (motive := fun _ => Prop) True (fun a _ rest => And (Int.NonNeg a) rest) l →
        ∀ i, Int.NonNeg (values l i))
    (fun _ _ => .mk 0)
    (fun _ _ ih h i => Nat.casesOn (motive := fun i => Int.NonNeg (values (.cons _ _) i)) i h.left
      (ih h.right)) l h

end Omega.NonnegativityCertificate
