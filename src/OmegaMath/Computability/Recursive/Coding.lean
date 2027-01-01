/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Recursive.Class
public import OmegaInit.Core

/-!
Omega original.

Codes of data by natural numbers, and functions between coded types that are computed on codes by
a function of a given class. For every class closed under recursion these functions are closed
under composition, pairing, case distinction and recursion with parameters. The rules are stated
for functions of a common argument, which plays the part of a context.
-/

noncomputable section

@[expose] public section

namespace Omega.Computability

open Omega Pairing

/-- A coding of a type: a natural number for every element, and a decoder that recovers the element
from its number. -/
structure Coding (X : Type u) where
  code : X → Nat
  decode : Nat → X
  decode_code : ∀ x, Eq (decode (code x)) x

namespace Coding

/-- Different elements have different codes. -/
theorem injective {X : Type u} (c : Coding X) {x y : X} (h : Eq (c.code x) (c.code y)) : Eq x y :=
  (c.decode_code x).symm.trans ((congrArg c.decode h).trans (c.decode_code y))

/-- A natural number is its own code. -/
def nat : Coding Nat := ⟨fun n => n, fun n => n, fun _ => rfl⟩

/-- A type whose elements are described by elements of a coded type is coded. -/
def retract {X : Type u} {Y : Type v} (c : Coding X) (describe : Y → X) (build : X → Y)
    (h : ∀ y, Eq (build (describe y)) y) : Coding Y :=
  ⟨fun y => c.code (describe y), fun n => build (c.decode n), fun y =>
    (congrArg build (c.decode_code (describe y))).trans (h y)⟩

/-- The code of a pair is the number of the pair of codes. -/
def prod {X : Type u} {Y : Type v} (c : Coding X) (d : Coding Y) : Coding (Prod X Y) :=
  ⟨fun p => pair (c.code p.fst) (d.code p.snd),
    fun n => Prod.mk (c.decode (left n)) (d.decode (right n)),
    fun p => Eq.map₂ Prod.mk
      ((congrArg c.decode (left_pair (c.code p.fst) (d.code p.snd))).trans (c.decode_code p.fst))
      ((congrArg d.decode (right_pair (c.code p.fst) (d.code p.snd))).trans (d.decode_code p.snd))⟩

/-- The code of `none` is zero, and the code of `some x` is the successor of the code of `x`. -/
def option {X : Type u} (c : Coding X) : Coding (Option X) :=
  ⟨fun x => Option.rec (motive := fun _ => Nat) Nat.zero (fun a => (c.code a).succ) x,
    fun n => Nat.rec (motive := fun _ => Option X) Option.none
      (fun k _ => Option.some (c.decode k)) n,
    fun x => Option.rec (motive := fun x => Eq (Nat.rec (motive := fun _ => Option X) Option.none
        (fun k _ => Option.some (c.decode k))
        (Option.rec (motive := fun _ => Nat) Nat.zero (fun a => (c.code a).succ) x)) x)
      rfl (fun a => congrArg Option.some (c.decode_code a)) x⟩

/-- The code of `false` is zero and that of `true` is one. -/
def bool : Coding Bool :=
  ⟨fun b => Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ b,
    fun n => Nat.rec (motive := fun _ => Bool) Bool.false (fun _ _ => Bool.true) n,
    fun b => Bool.rec (motive := fun b => Eq (Nat.rec (motive := fun _ => Bool) Bool.false
      (fun _ _ => Bool.true) (Bool.rec (motive := fun _ => Nat) Nat.zero Nat.zero.succ b)) b)
      rfl rfl b⟩

/-- The coding is a bijection: every natural number is the code of an element. -/
def Bijective {X : Type u} (c : Coding X) : Prop := ∀ n, Eq (c.code (c.decode n)) n

/-- Every natural number is the code of a natural number. -/
theorem bijective_nat : Bijective nat := fun _ => rfl

/-- A type that corresponds to a type with a bijective coding has a bijective coding. -/
theorem bijective_retract {X : Type u} {Y : Type v} {c : Coding X} {describe : Y → X}
    {build : X → Y} {r : ∀ y, Eq (build (describe y)) y} (hc : c.Bijective)
    (h : ∀ x, Eq (describe (build x)) x) : (c.retract describe build r).Bijective :=
  fun n => (congrArg c.code (h (c.decode n))).trans (hc n)

/-- Every natural number is the code of a pair, if this holds for both components. -/
theorem bijective_prod {X : Type u} {Y : Type v} {c : Coding X} {d : Coding Y} (hc : c.Bijective)
    (hd : d.Bijective) : (c.prod d).Bijective :=
  fun n => (Eq.map₂ pair (hc (left n)) (hd (right n))).trans (pair_unpair n)

/-- Every natural number is the code of an option, if this holds for the entries. -/
theorem bijective_option {X : Type u} {c : Coding X} (hc : c.Bijective) : c.option.Bijective :=
  fun n => Nat.rec (motive := fun n => Eq (c.option.code (c.option.decode n)) n) rfl
    (fun n _ => congrArg Nat.succ (hc n)) n

end Coding

open Coding (nat)

/-- The function `f` is computed on codes by a function of the class `C`. -/
def Computable {X : Type u} {Y : Type v} (C : (Nat → Nat) → Prop) (c : Coding X) (d : Coding Y)
    (f : X → Y) : Prop :=
  Exists (fun g : Nat → Nat => And (C g) (∀ x, Eq (g (c.code x)) (d.code (f x))))

/-- A function that is computable for one class is computable for every larger one. -/
theorem Computable.mono {X : Type u} {Y : Type v} {C D : (Nat → Nat) → Prop} {c : Coding X}
    {d : Coding Y} {f : X → Y} (sub : ∀ g, C g → D g) (h : Computable C c d f) :
    Computable D c d f :=
  h.elim (fun g hg => Exists.intro g (And.intro (sub g hg.left) hg.right))

/-- Only the values of a function matter. -/
theorem Computable.congr {X : Type u} {Y : Type v} {C : (Nat → Nat) → Prop} {c : Coding X}
    {d : Coding Y} {f g : X → Y} (h : Computable C c d f) (e : ∀ x, Eq (f x) (g x)) :
    Computable C c d g :=
  h.elim (fun u hu => Exists.intro u (And.intro hu.left
    (fun x => (hu.right x).trans (congrArg d.code (e x)))))

/-- A computable element has a computable description in the coded type it was built from. -/
theorem Computable.describe {X : Type u} {Y : Type v} {Z : Type w} {C : (Nat → Nat) → Prop}
    {c : Coding X} {e : Coding Z} {describe : Y → X} {build : X → Y}
    {r : ∀ y, Eq (build (describe y)) y} {f : Z → Y}
    (h : Computable C e (c.retract describe build r) f) :
    Computable C e c (fun z => describe (f z)) := h

/-- An element is computable as soon as its description in the coded type is. -/
theorem Computable.build {X : Type u} {Y : Type v} {Z : Type w} {C : (Nat → Nat) → Prop}
    {c : Coding X} {e : Coding Z} {describe : Y → X} {build : X → Y}
    {r : ∀ y, Eq (build (describe y)) y} {f : Z → Y}
    (h : Computable C e c (fun z => describe (f z))) :
    Computable C e (c.retract describe build r) f := h

/-- The function that replaces a natural number by the code of the element read from it belongs to
the class. -/
def Coding.Recodes {X : Type u} (c : Coding X) (C : (Nat → Nat) → Prop) : Prop :=
  C (fun n => c.code (c.decode n))

/-- For a bijective coding this function is the identity, which belongs to every closed class. -/
theorem Coding.Bijective.recodes {X : Type u} {c : Coding X} (hc : c.Bijective)
    {C : (Nat → Nat) → Prop} (h : RecursionClosed C) : c.Recodes C :=
  h.congr h.id (fun n => (hc n).symm)

/-- **Computable functions through the decoder.** If the class can recode the arguments, a function
is computable exactly when its translation to codes, which reads every natural number as an
argument, belongs to the class. -/
theorem computable_iff_of_recodes {X : Type u} {Y : Type v} {C : (Nat → Nat) → Prop}
    (h : RecursionClosed C) {c : Coding X} {d : Coding Y} (hc : c.Recodes C) {f : X → Y} :
    Iff (Computable C c d f) (C (fun n => d.code (f (c.decode n)))) :=
  Iff.intro (fun hf => hf.elim (fun _ hg => h.congr (h.comp hg.left hc)
      (fun n => hg.right (c.decode n))))
    (fun hf => Exists.intro _ (And.intro hf
      (fun x => congrArg (fun y => d.code (f y)) (c.decode_code x))))

/-- **Search.** Let the class be closed under search and let it recode the parameter. If `p` is
computable and `m x` is the least zero of `p (x, ·)` for every `x`, then `m` is computable. -/
theorem computable_leastZero {C : (Nat → Nat) → Prop} (h : SearchClosed C) {X : Type u}
    {c : Coding X} (hc : c.Recodes C) {p : Prod X Nat → Nat}
    (hp : Computable C (c.prod nat) nat p) {m : X → Nat}
    (hm : ∀ x, IsLeastZero (fun y => p (Prod.mk x y)) (m x)) : Computable C c nat m :=
  have k := h.closed
  hp.elim (fun g hg => (computable_iff_of_recodes k hc).mpr
    (h.minimize (k.comp hg.left (k.pair (k.comp hc k.left) k.right)) (fun n =>
      (hm (c.decode n)).congr (fun y =>
        (Eq.map₂ (fun a b => g (pair (c.code (c.decode a)) b)) (left_pair n y)
          (right_pair n y)).trans (hg.right (Prod.mk (c.decode n) y))))))

namespace RecursionClosed

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {Y : Type v} {Z : Type w} {W : Type t}
variable {c : Coding X} {d : Coding Y} {e : Coding Z} {k : Coding W}
include h

/-- On natural numbers, computable functions are exactly the functions of the class. -/
theorem computable_nat_iff {f : Nat → Nat} : Iff (Computable C nat nat f) (C f) :=
  Iff.intro (fun hf => hf.elim (fun _ hg => h.congr hg.left hg.right))
    (fun hf => Exists.intro f (And.intro hf (fun _ => rfl)))

/-- A function of the class can be applied to a computable natural number. -/
theorem apply {g : Nat → Nat} (hg : C g) {f : X → Nat} (hf : Computable C c nat f) :
    Computable C c nat (fun x => g (f x)) :=
  hf.elim (fun u hu => Exists.intro (fun n => g (u n))
    (And.intro (h.comp hg hu.left) (fun x => congrArg g (hu.right x))))

/-! ### Identity, constants and composition -/

/-- The identity is computable. -/
theorem identity (c : Coding X) : Computable C c c (fun x => x) :=
  Exists.intro (fun n => n) (And.intro h.id (fun _ => rfl))

/-- Constant functions are computable. -/
theorem constant (c : Coding X) (d : Coding Y) (y : Y) : Computable C c d (fun _ => y) :=
  Exists.intro (fun _ => d.code y) (And.intro (h.const (d.code y)) (fun _ => rfl))

/-- Compositions of computable functions are computable. -/
theorem compose {g : Y → Z} {f : X → Y} (hg : Computable C d e g) (hf : Computable C c d f) :
    Computable C c e (fun x => g (f x)) :=
  hg.elim (fun u hu => hf.elim (fun v hv => Exists.intro (fun n => u (v n))
    (And.intro (h.comp hu.left hv.left)
      (fun x => (congrArg u (hv.right x)).trans (hu.right (f x))))))

/-! ### Pairs -/

/-- The pair of two computable functions is computable. -/
theorem prodMk {f : X → Y} {g : X → Z} (hf : Computable C c d f) (hg : Computable C c e g) :
    Computable C c (d.prod e) (fun x => Prod.mk (f x) (g x)) :=
  hf.elim (fun u hu => hg.elim (fun v hv => Exists.intro (fun n => pair (u n) (v n))
    (And.intro (h.pair hu.left hv.left)
      (fun x => Eq.map₂ pair (hu.right x) (hv.right x)))))

/-- The first component of a computable pair is computable. -/
theorem fst {f : X → Prod Y Z} (hf : Computable C c (d.prod e) f) :
    Computable C c d (fun x => (f x).fst) :=
  hf.elim (fun u hu => Exists.intro (fun n => left (u n)) (And.intro (h.comp h.left hu.left)
    (fun x => (congrArg left (hu.right x)).trans (left_pair _ _))))

/-- The second component of a computable pair is computable. -/
theorem snd {f : X → Prod Y Z} (hf : Computable C c (d.prod e) f) :
    Computable C c e (fun x => (f x).snd) :=
  hf.elim (fun u hu => Exists.intro (fun n => right (u n)) (And.intro (h.comp h.right hu.left)
    (fun x => (congrArg right (hu.right x)).trans (right_pair _ _))))

/-- A computable operation on pairs can be applied to two computable functions. -/
theorem apply₂ {op : Prod Y Z → W} (ho : Computable C (d.prod e) k op) {f : X → Y} {g : X → Z}
    (hf : Computable C c d f) (hg : Computable C c e g) :
    Computable C c k (fun x => op (Prod.mk (f x) (g x))) := h.compose ho (h.prodMk hf hg)

/-! ### Natural numbers -/

/-- The successor of a computable natural number is computable. -/
theorem natSucc {f : X → Nat} (hf : Computable C c nat f) :
    Computable C c nat (fun x => (f x).succ) := h.apply h.succ hf

/-- **Recursion with parameters.** The start, the step and the number of steps may depend on a
common argument, and the step also on the index and on the value reached so far. -/
theorem natRec {a : X → Y} {s : Prod X (Prod Nat Y) → Y} {n : X → Nat} (ha : Computable C c d a)
    (hs : Computable C (c.prod (nat.prod d)) d s) (hn : Computable C c nat n) :
    Computable C c d (fun x => Nat.rec (motive := fun _ => Y) (a x)
      (fun i y => s (Prod.mk x (Prod.mk i y))) (n x)) :=
  ha.elim (fun u hu => hs.elim (fun v hv => hn.elim (fun w hw =>
    Exists.intro (fun m => Nat.rec (motive := fun _ => Nat) (u m)
        (fun i y => v (pair m (pair i y))) (w m))
      (And.intro (h.iterate hu.left hv.left hw.left) (fun x =>
        (congrArg (fun j => Nat.rec (motive := fun _ => Nat) (u (c.code x))
          (fun i y => v (pair (c.code x) (pair i y))) j) (hw.right x)).trans
          (Nat.rec (motive := fun j => Eq (Nat.rec (motive := fun _ => Nat) (u (c.code x))
              (fun i y => v (pair (c.code x) (pair i y))) j)
              (d.code (Nat.rec (motive := fun _ => Y) (a x)
                (fun i y => s (Prod.mk x (Prod.mk i y))) j)))
            (hu.right x) (fun i ih =>
              (congrArg (fun y => v (pair (c.code x) (pair i y))) ih).trans
                (hv.right (Prod.mk x (Prod.mk i _)))) (n x)))))))

/-- **Case distinction on a natural number**, zero or a successor. -/
theorem natCases {a : X → Y} {s : Prod X Nat → Y} {n : X → Nat} (ha : Computable C c d a)
    (hs : Computable C (c.prod nat) d s) (hn : Computable C c nat n) :
    Computable C c d (fun x => Nat.rec (motive := fun _ => Y) (a x)
      (fun i _ => s (Prod.mk x i)) (n x)) :=
  have rest := h.identity (c.prod (nat.prod d))
  h.natRec ha (h.compose hs (h.prodMk (h.fst rest) (h.fst (h.snd rest)))) hn

/-! ### Options and truth values -/

/-- `some` of a computable value is computable. -/
theorem some {f : X → Y} (hf : Computable C c d f) :
    Computable C c d.option (fun x => Option.some (f x)) :=
  hf.elim (fun u hu => Exists.intro (fun n => (u n).succ) (And.intro (h.comp h.succ hu.left)
    (fun x => congrArg Nat.succ (hu.right x))))

/-- **Case distinction on an option.** -/
theorem optionCases {a : X → Z} {s : Prod X Y → Z} {o : X → Option Y} (ha : Computable C c e a)
    (hs : Computable C (c.prod d) e s) (ho : Computable C c d.option o) :
    Computable C c e (fun x => Option.rec (motive := fun _ => Z) (a x)
      (fun y => s (Prod.mk x y)) (o x)) :=
  ha.elim (fun u hu => hs.elim (fun v hv => ho.elim (fun w hw =>
    Exists.intro (fun m => Nat.rec (motive := fun _ => Nat) (u m) (fun i _ => v (pair m i)) (w m))
      (And.intro (h.cases hu.left hv.left hw.left) (fun x =>
        (congrArg (fun j => Nat.rec (motive := fun _ => Nat) (u (c.code x))
          (fun i _ => v (pair (c.code x) i)) j) (hw.right x)).trans
          (Option.rec (motive := fun y => Eq (Nat.rec (motive := fun _ => Nat) (u (c.code x))
              (fun i _ => v (pair (c.code x) i)) (d.option.code y))
              (e.code (Option.rec (motive := fun _ => Z) (a x) (fun y => s (Prod.mk x y)) y)))
            (hu.right x) (fun y => hv.right (Prod.mk x y)) (o x)))))))

/-- A computable function can be applied inside an option. -/
theorem optionMap {g : Prod X Y → Z} {o : X → Option Y} (hg : Computable C (c.prod d) e g)
    (ho : Computable C c d.option o) :
    Computable C c e.option (fun x => Option.map (fun y => g (Prod.mk x y)) (o x)) :=
  (h.optionCases (h.constant c e.option Option.none) (h.some hg) ho).congr (fun x =>
    Option.rec (motive := fun y => Eq (Option.rec (motive := fun _ => Option Z) Option.none
      (fun y => Option.some (g (Prod.mk x y))) y)
      (Option.map (fun y => g (Prod.mk x y)) y)) rfl (fun _ => rfl) (o x))

/-- The entry of a computable option, or a computable value where it is missing. -/
theorem optionGetD {o : X → Option Y} {f : X → Y} (ho : Computable C c d.option o)
    (hf : Computable C c d f) : Computable C c d (fun x => (o x).getD (f x)) :=
  (h.optionCases hf (h.snd (h.identity (c.prod d))) ho).congr (fun x =>
    Option.rec (motive := fun y => Eq (Option.rec (motive := fun _ => Y) (f x) (fun y => y) y)
      (y.getD (f x))) rfl (fun _ => rfl) (o x))

/-- **Case distinction on a truth value.** -/
theorem boolCases {f t : X → Y} {b : X → Bool} (hf : Computable C c d f) (ht : Computable C c d t)
    (hb : Computable C c Coding.bool b) :
    Computable C c d (fun x => Bool.rec (motive := fun _ => Y) (f x) (t x) (b x)) :=
  hf.elim (fun u hu => ht.elim (fun v hv => hb.elim (fun w hw =>
    Exists.intro (fun m => Nat.rec (motive := fun _ => Nat) (u m)
        (fun i _ => v (left (pair m i))) (w m))
      (And.intro (h.cases hu.left (h.comp hv.left h.left) hw.left) (fun x =>
        (congrArg (fun j => Nat.rec (motive := fun _ => Nat) (u (c.code x))
          (fun i _ => v (left (pair (c.code x) i))) j) (hw.right x)).trans
          (Bool.rec (motive := fun b => Eq (Nat.rec (motive := fun _ => Nat) (u (c.code x))
              (fun i _ => v (left (pair (c.code x) i))) (Coding.bool.code b))
              (d.code (Bool.rec (motive := fun _ => Y) (f x) (t x) b)))
            (hu.right x) ((congrArg v (left_pair _ _)).trans (hv.right x)) (b x)))))))

end RecursionClosed

end Omega.Computability
