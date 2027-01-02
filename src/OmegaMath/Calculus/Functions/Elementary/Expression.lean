/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Range
public import OmegaMath.Calculus.Functions.Elementary.Agreement
public import OmegaMath.Data.FiniteRatio.Comparison

/-!
Omega original.

Expressions in one variable over a list of functions. A library lists functions by symbols. For each
symbol it has a computed test that says on which intervals the function is defined, the function as
a stream extension, and its derivative as a polynomial in functions of the same library. An
expression is built from rational numbers and the variable by sums, products, opposites and
functions of the library. It has a computed check on a rational interval at a level of refinement,
a value that is a stream extension, and a symbolic derivative. A further function is a further
symbol; nothing in the theory of expressions depends on which functions are listed.
-/

noncomputable section

@[expose] public section

namespace Omega.Bool

/-- If the truth value of a conjunction is `true`, so are both parts. -/
theorem and_parts {a b : Bool} (h : Eq (Bool.and a b) Bool.true) :
    And (Eq a Bool.true) (Eq b Bool.true) :=
  Bool.rec (motive := fun a => Eq (Bool.and a b) Bool.true →
      And (Eq a Bool.true) (Eq b Bool.true))
    (fun h => False.elim (Bool.ne_true_of_eq_false rfl h)) (fun h => And.intro rfl h) a h

/-- The conjunction of two truth values `true` is `true`. -/
theorem and_join {a b : Bool} (ha : Eq a Bool.true) (hb : Eq b Bool.true) :
    Eq (Bool.and a b) Bool.true :=
  (congrArg (fun t => Bool.and t b) ha).trans hb

end Omega.Bool

namespace Omega.Elementary

open FiniteRatio (Le Lt Equivalent zero one)
open RatioInterval (Inside Ordered Overlap point inside_trans inside_refl widen)
open Integral (StreamExtension)

/-! ### Libraries of functions -/

/-- A polynomial in functions of a library, all at the same argument. -/
inductive Rule (S : Type) : Type where
  | const (c : FiniteRatio)
  | var
  | add (a b : Rule S)
  | mul (a b : Rule S)
  | neg (a : Rule S)
  | apply (s : S)

/-- The stream extension given by `f` if the truth value is `true`, and the constant zero
otherwise. -/
def guarded {E : RatioInterval} (b : Bool) (f : Eq b Bool.true → StreamExtension E) :
    StreamExtension E :=
  Bool.rec (motive := fun b => (Eq b Bool.true → StreamExtension E) → StreamExtension E)
    (fun _ => StreamExtension.constant E zero) (fun f => f rfl) b f

/-- Under a truth value that is `true` the guard has no effect. -/
theorem guarded_eq {E : RatioInterval} {b : Bool} (f : Eq b Bool.true → StreamExtension E)
    (h : Eq b Bool.true) : Eq (guarded b f) (f h) :=
  Bool.rec (motive := fun b => ∀ (f : Eq b Bool.true → StreamExtension E) (h : Eq b Bool.true),
      Eq (guarded b f) (f h))
    (fun _ h => False.elim (Bool.ne_true_of_eq_false rfl h)) (fun _ _ => rfl) b f h

namespace Rule

variable {S : Type}

/-- The check of a rule on `E`: every function in it passes its test on `E`. -/
def check (test : S → RatioInterval → Bool) (E : RatioInterval) (r : Rule S) : Bool :=
  Rule.rec (motive := fun _ => Bool) (fun _ => Bool.true) Bool.true (fun _ _ a b => Bool.and a b)
    (fun _ _ a b => Bool.and a b) (fun _ a => a) (fun s => test s E) r

/-- The function given by a rule on `E`. -/
def value (test : S → RatioInterval → Bool)
    (extension : ∀ s E, Eq (test s E) Bool.true → StreamExtension E) (E : RatioInterval)
    (r : Rule S) : StreamExtension E :=
  Rule.rec (motive := fun _ => StreamExtension E) (fun c => StreamExtension.constant E c)
    (StreamExtension.identity E) (fun _ _ a b => a.add b) (fun _ _ a b => a.mul b)
    (fun _ a => a.neg) (fun s => guarded (test s E) (extension s E)) r

end Rule

/-- A list of functions with their derivatives. The function `s` is defined on the intervals that
pass the computed `test s`. Such an interval may be made smaller, and a little larger. The values do
not depend on the interval, and on all intervals inside a fixed one that passes the test there is
one rate. The derivative of `s` is the rule `rule s`, whose functions pass their tests wherever `s`
does. -/
structure Library where
  Symbol : Type
  test : Symbol → RatioInterval → Bool
  extension : ∀ s E, Eq (test s E) Bool.true → StreamExtension E
  rule : Symbol → Rule Symbol
  test_inside : ∀ s {E J : RatioInterval}, Ordered E → Inside E J → Eq (test s J) Bool.true →
    Eq (test s E) Bool.true
  test_widen : ∀ s {J : RatioInterval}, Eq (test s J) Bool.true →
    Exists (fun ε => And (Lt zero ε) (Eq (test s (widen J ε)) Bool.true))
  overlap : ∀ s {E E' : RatioInterval} (h : Eq (test s E) Bool.true)
    (h' : Eq (test s E') Bool.true) (x : FiniteRatio), Inside (point x) E → Inside (point x) E' →
    RatioInterval.Sequence.Overlap ((extension s E h).value x) ((extension s E' h').value x)
  rate : ∀ s {J : RatioInterval}, Eq (test s J) Bool.true → ∀ {ε : FiniteRatio}, Lt zero ε →
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E (h : Eq (test s E) Bool.true),
      Inside E J → ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
        Le (((extension s E h).map n).toFun I).width ε)))
  rule_check : ∀ s E, Eq (test s E) Bool.true → Eq ((rule s).check test E) Bool.true
  primitive : ∀ s E (h : Eq (test s E) Bool.true), Ordered E →
    ((rule s).value test extension E).Primitive (extension s E h).value E

/-! ### Expressions -/

/-- An expression in one variable over the symbols `S`. -/
inductive Expression (S : Type) : Type where
  | const (c : FiniteRatio)
  | var
  | add (a b : Expression S)
  | mul (a b : Expression S)
  | neg (a : Expression S)
  | apply (s : S) (e : Expression S)

/-- The expression obtained from a rule by putting `e` for the argument. -/
def Rule.at {S : Type} (r : Rule S) (e : Expression S) : Expression S :=
  Rule.rec (motive := fun _ => Expression S) Expression.const e
    (fun _ _ a b => Expression.add a b) (fun _ _ a b => Expression.mul a b)
    (fun _ a => Expression.neg a) (fun s => Expression.apply s e) r

namespace Library

variable (L : Library) (k : Nat) (D : RatioInterval)

/-- The value of an expression on `D` at the level of refinement `k`. The argument of a function of
the library is taken on its computed range of level `k`. Where this range fails the test, the value
is the constant zero. -/
def value (e : Expression L.Symbol) : StreamExtension D :=
  Expression.rec (motive := fun _ => StreamExtension D) (fun c => StreamExtension.constant D c)
    (StreamExtension.identity D) (fun _ _ a b => a.add b) (fun _ _ a b => a.mul b)
    (fun _ a => a.neg)
    (fun s _ q => guarded (L.test s (q.range k))
      (fun h => (L.extension s (q.range k) h).compose q (q.ordered_range k))) e

/-- The check of an expression on `D` at the level of refinement `k`: the computed range of the
argument of every function in the expression passes the test of this function. -/
def check (e : Expression L.Symbol) : Bool :=
  Expression.rec (motive := fun _ => Bool) (fun _ => Bool.true) Bool.true
    (fun _ _ a b => Bool.and a b) (fun _ _ a b => Bool.and a b) (fun _ a => a)
    (fun s q a => Bool.and a (L.test s ((L.value k D q).range k))) e

/-- The symbolic derivative of an expression. -/
def derivative (e : Expression L.Symbol) : Expression L.Symbol :=
  Expression.rec (motive := fun _ => Expression L.Symbol) (fun _ => Expression.const zero)
    (Expression.const one) (fun _ _ a b => Expression.add a b)
    (fun a b da db => Expression.add (Expression.mul da b) (Expression.mul a db))
    (fun _ a => Expression.neg a)
    (fun s q dq => Expression.mul ((L.rule s).at q) dq) e

/-- The derivative of order `n` of an expression. -/
def iterated (e : Expression L.Symbol) (n : Nat) : Expression L.Symbol :=
  Nat.rec (motive := fun _ => Expression L.Symbol) e (fun _ d => L.derivative d) n

/-- The computed enclosure of level `k`. If the expression passes its check on `D` at level `k`,
this interval contains all values of the expression on `D`. If the check fails, a function in the
expression has been replaced by zero, and the interval says nothing about the expression. -/
def enclosure (e : Expression L.Symbol) : RatioInterval := (L.value k D e).range k

variable {L k D}

/-- If the check passes, the value of a function of the library is its composition with the value of
the argument. -/
theorem value_apply {s : L.Symbol} {q : Expression L.Symbol}
    (h : Eq (L.test s ((L.value k D q).range k)) Bool.true) :
    Eq (L.value k D (.apply s q)) ((L.extension s ((L.value k D q).range k) h).compose
      (L.value k D q) ((L.value k D q).ordered_range k)) :=
  guarded_eq (fun h => (L.extension s ((L.value k D q).range k) h).compose
      (L.value k D q) ((L.value k D q).ordered_range k)) h

/-! ### The derivative -/

private theorem check_at {q : Expression L.Symbol} (hq : Eq (L.check k D q) Bool.true)
    (r : Rule L.Symbol) :
    Eq (r.check L.test ((L.value k D q).range k)) Bool.true →
      Eq (L.check k D (r.at q)) Bool.true :=
  Rule.rec (motive := fun r => Eq (r.check L.test ((L.value k D q).range k)) Bool.true →
      Eq (L.check k D (r.at q)) Bool.true)
    (fun _ _ => rfl) (fun _ => hq)
    (fun _ _ iha ihb h =>
      Bool.and_join (iha (Bool.and_parts h).left) (ihb (Bool.and_parts h).right))
    (fun _ _ iha ihb h =>
      Bool.and_join (iha (Bool.and_parts h).left) (ihb (Bool.and_parts h).right))
    (fun _ ih h => ih h) (fun _ h => Bool.and_join hq h) r

/-- If an expression passes the check on `D` at level `k`, so does its derivative. Hence all higher
derivatives pass at the same level. -/
theorem check_derivative (e : Expression L.Symbol) :
    Eq (L.check k D e) Bool.true → Eq (L.check k D (L.derivative e)) Bool.true :=
  Expression.rec (motive := fun e => Eq (L.check k D e) Bool.true →
      Eq (L.check k D (L.derivative e)) Bool.true)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iha ihb h =>
      Bool.and_join (iha (Bool.and_parts h).left) (ihb (Bool.and_parts h).right))
    (fun _ _ iha ihb h =>
      have p := Bool.and_parts h
      Bool.and_join (Bool.and_join (iha p.left) p.right) (Bool.and_join p.left (ihb p.right)))
    (fun _ ih h => ih h)
    (fun s _ ih h =>
      have p := Bool.and_parts h
      Bool.and_join (check_at p.left (L.rule s) (L.rule_check s _ p.right)) (ih p.left)) e

/-- If an expression passes the check on `D` at level `k`, so do its derivatives of every order. -/
theorem check_iterated {e : Expression L.Symbol} (h : Eq (L.check k D e) Bool.true) (n : Nat) :
    Eq (L.check k D (L.iterated e n)) Bool.true :=
  Nat.rec (motive := fun n => Eq (L.check k D (L.iterated e n)) Bool.true) h
    (fun _ ih => check_derivative _ ih) n

private theorem agree_at (o : Ordered D) (q : Expression L.Symbol) (r : Rule L.Symbol) :
    ((r.value L.test L.extension ((L.value k D q).range k)).compose (L.value k D q)
      ((L.value k D q).ordered_range k)).Agree (L.value k D (r.at q)) D :=
  let Q := L.value k D q
  let E := Q.range k
  Rule.rec (motive := fun r => ((r.value L.test L.extension E).compose Q
      (Q.ordered_range k)).Agree (L.value k D (r.at q)) D)
    (fun c => StreamExtension.Agree.refl (StreamExtension.constant D c) (inside_refl D))
    (fun _ hx => Q.overlap_confine (inside_refl D) (Q.staysIn_range k o) hx)
    (fun _ _ iha ihb => iha.compose_add ihb) (fun _ _ iha ihb => iha.compose_mul ihb)
    (fun _ ih => ih.compose_neg)
    (fun s => Bool.rec (motive := fun b => ∀ f : Eq b Bool.true → StreamExtension E,
        ((guarded b f).compose Q (Q.ordered_range k)).Agree
          (guarded b (fun h => (f h).compose Q (Q.ordered_range k))) D)
      (fun _ => StreamExtension.Agree.refl (StreamExtension.constant D zero) (inside_refl D))
      (fun _ => StreamExtension.Agree.refl _ (inside_refl D)) (L.test s E) (L.extension s E)) r

/-- The value of the symbolic derivative is the derivative of the value: if an expression passes the
check on `D` at level `k`, its value is a primitive on `D` of the value of its derivative. -/
theorem primitive_derivative (o : Ordered D) (e : Expression L.Symbol) :
    Eq (L.check k D e) Bool.true →
      (L.value k D (L.derivative e)).Primitive (L.value k D e).value D :=
  Expression.rec (motive := fun e => Eq (L.check k D e) Bool.true →
      (L.value k D (L.derivative e)).Primitive (L.value k D e).value D)
    (fun c _ => StreamExtension.primitive_constant D c)
    (fun _ => StreamExtension.primitive_identity D)
    (fun _ _ iha ihb h =>
      (iha (Bool.and_parts h).left).add (inside_refl D) (ihb (Bool.and_parts h).right))
    (fun _ _ iha ihb h =>
      (iha (Bool.and_parts h).left).mul (inside_refl D) (ihb (Bool.and_parts h).right))
    (fun _ ih h => (ih h).neg)
    (fun s q ih h =>
      have p := Bool.and_parts h
      let Q := L.value k D q
      let E := Q.range k
      have chain := (L.primitive s E p.right (Q.ordered_range k o)).compose (ih p.left)
        (inside_refl D) (Q.staysIn_range k o) (Q.ordered_range k)
      Eq.subst (motive := fun V : StreamExtension D =>
          (L.value k D (L.derivative (.apply s q))).Primitive V.value D)
        (value_apply p.right).symm
        (chain.of_agree (inside_refl D) (inside_refl D)
          (fun _ hx => StreamExtension.convergent_value _ hx)
          ((agree_at o q (L.rule s)).mul (StreamExtension.Agree.refl _ (inside_refl D))))) e

end Library

end Omega.Elementary
