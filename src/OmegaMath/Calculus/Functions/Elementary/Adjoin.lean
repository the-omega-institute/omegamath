/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Expression

/-!
Omega original.

One more function for a library. A new function is given by its test, its stream extensions, its
rate and its derivative, which may use the functions of the library and the new function itself.
The enlarged library contains the old one: an expression over the old symbols keeps its check and
its value.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open FiniteRatio (Le Lt zero)
open RatioInterval (Inside Ordered point widen)
open Integral (StreamExtension)

/-- The rule with every symbol replaced by its image. -/
def Rule.map {S T : Type} (f : S → T) (r : Rule S) : Rule T :=
  Rule.rec (motive := fun _ => Rule T) Rule.const Rule.var (fun _ _ a b => a.add b)
    (fun _ _ a b => a.mul b) (fun _ a => a.neg) (fun s => .apply (f s)) r

/-- The expression with every symbol replaced by its image. -/
def Expression.map {S T : Type} (f : S → T) (e : Expression S) : Expression T :=
  Expression.rec (motive := fun _ => Expression T) Expression.const Expression.var
    (fun _ _ a b => a.add b) (fun _ _ a b => a.mul b) (fun _ a => a.neg)
    (fun s _ q => .apply (f s) q) e

/-- The check of a rule depends only on the tests of its symbols. -/
theorem Rule.check_map {S T : Type} (f : S → T) (test : T → RatioInterval → Bool)
    (E : RatioInterval) (r : Rule S) :
    Eq ((r.map f).check test E) (r.check (fun s => test (f s)) E) :=
  Rule.rec (motive := fun r => Eq ((r.map f).check test E) (r.check (fun s => test (f s)) E))
    (fun _ => rfl) rfl
    (fun _ b iha ihb => (congrArg (fun t => Bool.and t ((b.map f).check test E)) iha).trans
      (congrArg (Bool.and _) ihb))
    (fun _ b iha ihb => (congrArg (fun t => Bool.and t ((b.map f).check test E)) iha).trans
      (congrArg (Bool.and _) ihb))
    (fun _ ih => ih) (fun _ => rfl) r

/-- The value of a rule depends only on the functions of its symbols. -/
theorem Rule.value_map {S T : Type} (f : S → T) (test : T → RatioInterval → Bool)
    (extension : ∀ s E, Eq (test s E) Bool.true → StreamExtension E) (E : RatioInterval)
    (r : Rule S) : Eq ((r.map f).value test extension E)
      (r.value (fun s => test (f s)) (fun s => extension (f s)) E) :=
  Rule.rec (motive := fun r => Eq ((r.map f).value test extension E)
      (r.value (fun s => test (f s)) (fun s => extension (f s)) E))
    (fun _ => rfl) rfl
    (fun _ b iha ihb =>
      (congrArg (fun F : StreamExtension E => F.add ((b.map f).value test extension E)) iha).trans
        (congrArg (StreamExtension.add _) ihb))
    (fun _ b iha ihb =>
      (congrArg (fun F : StreamExtension E => F.mul ((b.map f).value test extension E)) iha).trans
        (congrArg (StreamExtension.mul _) ihb))
    (fun _ ih => congrArg StreamExtension.neg ih) (fun _ => rfl) r

namespace Library

variable (L : Library)

/-- The tests of the old symbols `some s` and of the new symbol `none`. -/
def testWith (test : RatioInterval → Bool) (s : Option L.Symbol) : RatioInterval → Bool :=
  Option.rec (motive := fun _ => RatioInterval → Bool) test L.test s

/-- The functions of the old symbols `some s` and of the new symbol `none`. -/
def extensionWith (test : RatioInterval → Bool)
    (extension : ∀ E, Eq (test E) Bool.true → StreamExtension E) (s : Option L.Symbol) :
    ∀ E, Eq (L.testWith test s E) Bool.true → StreamExtension E :=
  Option.rec (motive := fun s => ∀ E, Eq (L.testWith test s E) Bool.true → StreamExtension E)
    extension L.extension s

/-- The data of a new function for the library `L`, with the same requirements as for the functions
in a library. In the rule for its derivative `some s` is an old function and `none` the new
function. -/
structure Entry where
  test : RatioInterval → Bool
  extension : ∀ E, Eq (test E) Bool.true → StreamExtension E
  rule : Rule (Option L.Symbol)
  test_inside : ∀ {E J : RatioInterval}, Ordered E → Inside E J → Eq (test J) Bool.true →
    Eq (test E) Bool.true
  test_widen : ∀ {J : RatioInterval}, Eq (test J) Bool.true →
    Exists (fun ε => And (Lt zero ε) (Eq (test (widen J ε)) Bool.true))
  overlap : ∀ {E E' : RatioInterval} (h : Eq (test E) Bool.true) (h' : Eq (test E') Bool.true)
    (x : FiniteRatio), Inside (point x) E → Inside (point x) E' →
    RatioInterval.Sequence.Overlap ((extension E h).value x) ((extension E' h').value x)
  rate : ∀ {J : RatioInterval}, Eq (test J) Bool.true → ∀ {ε : FiniteRatio}, Lt zero ε →
    Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ E (h : Eq (test E) Bool.true),
      Inside E J → ∀ I n, Ordered I → Inside I E → Le I.width δ → Nat.le N n →
        Le (((extension E h).map n).toFun I).width ε)))
  rule_check : ∀ E, Eq (test E) Bool.true → Eq (rule.check (L.testWith test) E) Bool.true
  primitive : ∀ E (h : Eq (test E) Bool.true), Ordered E →
    (rule.value (L.testWith test) (L.extensionWith test extension) E).Primitive
      (extension E h).value E

/-- The library `L` with one more function. The old symbols are `some s`, the new one is `none`. -/
def adjoin (N : L.Entry) : Library where
  Symbol := Option L.Symbol
  test := L.testWith N.test
  extension := L.extensionWith N.test N.extension
  rule s := Option.rec (motive := fun _ => Rule (Option L.Symbol)) N.rule
    (fun s => (L.rule s).map Option.some) s
  test_inside s {E J} := Option.rec (motive := fun s => Ordered E → Inside E J →
      Eq (L.testWith N.test s J) Bool.true → Eq (L.testWith N.test s E) Bool.true)
    N.test_inside (fun s => L.test_inside s) s
  test_widen s {J} := Option.rec (motive := fun s => Eq (L.testWith N.test s J) Bool.true →
      Exists (fun ε => And (Lt zero ε) (Eq (L.testWith N.test s (widen J ε)) Bool.true)))
    N.test_widen (fun s => L.test_widen s) s
  overlap s {E E'} := Option.rec (motive := fun s => ∀ (h : Eq (L.testWith N.test s E) Bool.true)
      (h' : Eq (L.testWith N.test s E') Bool.true) (x : FiniteRatio), Inside (point x) E →
      Inside (point x) E' → RatioInterval.Sequence.Overlap
        ((L.extensionWith N.test N.extension s E h).value x)
        ((L.extensionWith N.test N.extension s E' h').value x))
    N.overlap (fun s => L.overlap s) s
  rate s {J} := Option.rec (motive := fun s => Eq (L.testWith N.test s J) Bool.true →
      ∀ {ε : FiniteRatio}, Lt zero ε → Exists (fun δ => And (Lt zero δ) (Exists (fun M =>
        ∀ E (h : Eq (L.testWith N.test s E) Bool.true), Inside E J → ∀ I n, Ordered I →
          Inside I E → Le I.width δ → Nat.le M n →
            Le (((L.extensionWith N.test N.extension s E h).map n).toFun I).width ε))))
    (fun h => N.rate h) (fun s h => L.rate s h) s
  rule_check s E := Option.rec (motive := fun s => Eq (L.testWith N.test s E) Bool.true →
      Eq (Rule.check (L.testWith N.test) E (Option.rec (motive := fun _ => Rule (Option L.Symbol))
        N.rule (fun s => (L.rule s).map Option.some) s)) Bool.true)
    (N.rule_check E) (fun s h => (Rule.check_map Option.some (L.testWith N.test) E (L.rule s)).trans
      (L.rule_check s E h)) s
  primitive s E := Option.rec (motive := fun s => ∀ h : Eq (L.testWith N.test s E) Bool.true,
      Ordered E → (Rule.value (L.testWith N.test) (L.extensionWith N.test N.extension) E
        (Option.rec (motive := fun _ => Rule (Option L.Symbol)) N.rule
          (fun s => (L.rule s).map Option.some) s)).Primitive
        (L.extensionWith N.test N.extension s E h).value E)
    (N.primitive E) (fun s h o => Eq.subst (motive := fun F : StreamExtension E =>
        F.Primitive (L.extension s E h).value E)
      (Rule.value_map Option.some (L.testWith N.test) (L.extensionWith N.test N.extension) E
        (L.rule s)).symm (L.primitive s E h o)) s

/-- In the enlarged library an expression over the old symbols has its old value. -/
theorem value_adjoin (N : L.Entry) (k : Nat) (D : RatioInterval) (e : Expression L.Symbol) :
    Eq ((L.adjoin N).value k D (e.map Option.some)) (L.value k D e) :=
  let image (e : Expression L.Symbol) : StreamExtension D :=
    (L.adjoin N).value k D (e.map Option.some)
  Expression.rec (motive := fun e => Eq (image e) (L.value k D e))
    (fun _ => rfl) rfl
    (fun _ b iha ihb => (congrArg (fun F : StreamExtension D => F.add (image b)) iha).trans
      (congrArg (StreamExtension.add _) ihb))
    (fun _ b iha ihb => (congrArg (fun F : StreamExtension D => F.mul (image b)) iha).trans
      (congrArg (StreamExtension.mul _) ihb))
    (fun _ ih => congrArg StreamExtension.neg ih)
    (fun s _ ih => congrArg (fun F : StreamExtension D => guarded (L.test s (F.range k))
      (fun h => (L.extension s (F.range k) h).compose F (F.ordered_range k))) ih) e

/-- In the enlarged library an expression over the old symbols has its old check. -/
theorem check_adjoin (N : L.Entry) (k : Nat) (D : RatioInterval) (e : Expression L.Symbol) :
    Eq ((L.adjoin N).check k D (e.map Option.some)) (L.check k D e) :=
  let image (e : Expression L.Symbol) : Bool := (L.adjoin N).check k D (e.map Option.some)
  Expression.rec (motive := fun e => Eq (image e) (L.check k D e))
    (fun _ => rfl) rfl
    (fun _ b iha ihb => (congrArg (fun t => Bool.and t (image b)) iha).trans
      (congrArg (Bool.and _) ihb))
    (fun _ b iha ihb => (congrArg (fun t => Bool.and t (image b)) iha).trans
      (congrArg (Bool.and _) ihb))
    (fun _ ih => ih)
    (fun s q ih => (congrArg (fun t => Bool.and t (L.test s
        (((L.adjoin N).value k D (q.map Option.some)).range k))) ih).trans
      (congrArg (fun F : StreamExtension D => Bool.and (L.check k D q) (L.test s (F.range k)))
        (L.value_adjoin N k D q))) e

end Library

end Omega.Elementary
