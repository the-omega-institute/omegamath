/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.DeMorgan.Shape

/-!
Omega original.

The subsets fixed by an order-reversing involution of a power set. There is one exactly when no
singleton is sent to its complement, that is, when the involution of the points moves every point.
On `n` points there are then `2 ^ h` fixed subsets, where `n = h + h`, and none otherwise.
-/

noncomputable section

@[expose] public section

namespace Omega.DeMorgan

open Omega Omega.FiniteCount

variable {X : Type u} {k : (X → Bool) → X → Bool} {s : X → X}

/-- The operator sends no singleton to its complement. -/
def NoSingletonToCompl (k : (X → Bool) → X → Bool) : Prop :=
  ∀ x S, IsSingleton x S → Not (SameSet (k S) (compl S))

private theorem clash {b : Bool} {C : Prop} (t : Eq b .true) (f : Eq b .false) : C :=
  False.elim (Bool.ne_false_of_eq_true t f)

private theorem eq_of_true_iff {a b : Bool} (h : Iff (Eq a .true) (Eq b .true)) : Eq a b :=
  match Bool.eq_false_or_eq_true a, Bool.eq_false_or_eq_true b with
  | .inl p, _ => p.trans (h.mp p).symm
  | .inr p, .inr q => p.trans q.symm
  | .inr p, .inl q => clash (h.mpr q) p

private theorem not_injective {a b : Bool} (h : Eq (Bool.not a) (Bool.not b)) : Eq a b :=
  (bool_not_not a).symm.trans ((congrArg Bool.not h).trans (bool_not_not b))

/-- An operator given by the map `s` sends the singleton of `x` to its complement exactly when `s`
fixes `x`. -/
theorem HasShape.singleton_iff (hs : HasShape k s) (inv : ∀ x, Eq (s (s x)) x) {x : X}
    {S : X → Bool} (single : IsSingleton x S) :
    Iff (SameSet (k S) (compl S)) (Eq (s x) x) :=
  ⟨fun h => (single (s x)).mp ((not_injective ((hs S x).symm.trans (h x))).trans
      ((single x).mpr rfl)),
    fun e y => (hs S y).trans (congrArg Bool.not (eq_of_true_iff
      ⟨fun t => (single y).mpr ((inv y).symm.trans ((congrArg s ((single (s y)).mp t)).trans e)),
        fun t => (single (s y)).mpr ((congrArg s ((single y).mp t)).trans e)⟩))⟩

/-- An operator given by the involution `s` sends no singleton to its complement exactly when `s`
moves every point, as soon as every point has a singleton. -/
theorem HasShape.noSingletonToCompl_iff (points : ∀ x : X, Exists (IsSingleton x))
    (hs : HasShape k s) (inv : ∀ x, Eq (s (s x)) x) :
    Iff (NoSingletonToCompl k) (∀ x, Not (Eq (s x) x)) :=
  ⟨fun h x e => let ⟨S, single⟩ := points x
      h x S single ((hs.singleton_iff inv single).mpr e),
    fun h x _ single g => h x ((hs.singleton_iff inv single).mp g)⟩

/-- **A fixed subset forbids singletons that go to their complements.** This holds for every
order-reversing involution on the Boolean subsets of any type. -/
theorem noSingletonToCompl_of_fixed (anti : Antitone k) (inv : Involutive k)
    (h : Exists fun S => SameSet (k S) S) : NoSingletonToCompl k :=
  fun x P single e =>
    let ⟨S, fixed⟩ := h
    have self : Eq (P x) .true := (single x).mpr rfl
    match Bool.eq_false_or_eq_true (S x) with
    | .inl t =>
      have sub : Included P S := fun y p =>
        Eq.subst (motive := fun y => Eq (S y) .true) ((single y).mp p).symm t
      clash ((e x).symm.trans (anti P S sub x ((fixed x).trans t))) (congrArg Bool.not self)
    | .inr f =>
      have sub : Included S (k P) := fun y m => (e y).trans (congrArg Bool.not
        (match Bool.eq_false_or_eq_true (P y) with
          | .inr q => q
          | .inl p => clash m (Eq.subst (motive := fun y => Eq (S y) .false)
              ((single y).mp p).symm f)))
      clash ((fixed x).symm.trans (included_of_right anti inv sub x self)) f

/-- A tournament on the points picks a fixed subset when the involution moves every point: the
points that come before their images. -/
theorem HasShape.exists_fixed (hs : HasShape k s) (inv : ∀ x, Eq (s (s x)) x)
    {less : X → X → Bool} (tournament : IsTournament less) (moves : ∀ x, Not (Eq (s x) x)) :
    SameSet (k (fun x => less x (s x))) (fun x => less x (s x)) :=
  fun x => (hs _ x).trans ((congrArg (fun y => Bool.not (less (s x) y)) (inv x)).trans
    (tournament x (s x) (fun e => moves x e.symm)).symm)

/-- **Fixed subsets, whenever points can be selected and ordered.** Let `X` have a Boolean equality
test and a Boolean order of any two different points, and let a function pick a true entry in
every row of a Boolean table on `X` that has no row false everywhere. An order-reversing involution
of the Boolean subsets of `X` fixes some subset if and only if it sends no singleton to its
complement. Finite types with a Boolean equality test satisfy the hypotheses; for other types they
have to be supplied, and with choice and excluded middle every type satisfies them. -/
theorem exists_fixed_iff_of_selects {test less : X → X → Bool} (ht : IsTest (Eq (α := X)) test)
    (tournament : IsTournament less) (select : Selects X X) (anti : Antitone k)
    (inv : Involutive k) : Iff (Exists fun S => SameSet (k S) S) (NoSingletonToCompl k) :=
  ⟨noSingletonToCompl_of_fixed anti inv, fun h =>
    let ⟨_, square, hs, _⟩ := (antitone_involutive_iff_of_selects ht select k).mp ⟨anti, inv⟩
    ⟨_, hs.exists_fixed square tournament
      ((hs.noSingletonToCompl_iff (fun x => ⟨fun y => test y x, fun y => ht y x⟩) square).mp h)⟩⟩

/-- **Fixed subsets of a finite type.** Let `X` be finite with a Boolean equality test. An
order-reversing involution of the Boolean subsets of `X` fixes some subset if and only if it sends
no singleton to its complement. Subsets are Boolean because an order-reversing involution on the
propositional subsets of an inhabited type exists only if excluded middle holds. The proof uses
finiteness to select and order points; finiteness is not claimed to be necessary. -/
theorem exists_fixed_iff {n : Nat} (hX : HasNumbering (Eq (α := X)) n) (anti : Antitone k)
    (inv : Involutive k) : Iff (Exists fun S => SameSet (k S) S) (NoSingletonToCompl k) :=
  let ⟨card, _, ht⟩ := (hasNumbering_iff eqEquivalence).mp hX
  let ⟨_, tournament⟩ := hX.exists_tournament
  exists_fixed_iff_of_selects ht tournament (card.selects (hX.axisChoice X)) anti inv

/-! ### The number of fixed subsets -/

private theorem setEquivalence : Equivalence (SameSet (X := X)) :=
  pointwiseEquivalence eqEquivalence

private def pick (b x y : Bool) : Bool := Bool.rec (motive := fun _ => Bool) y x b

private theorem pick_true {b x y : Bool} (h : Eq b .true) : Eq (pick b x y) x :=
  congrArg (fun b => pick b x y) h

private theorem pick_false {b x y : Bool} (h : Eq b .false) : Eq (pick b x y) y :=
  congrArg (fun b => pick b x y) h

private theorem square_injective {a b : Nat} (h : Eq (Nat.pow a 2) (Nat.pow b 2)) : Eq a b :=
  have no {a b : Nat} (h : Eq (Nat.pow a 2) (Nat.pow b 2)) (l : Nat.lt a b) : False :=
    Nat.lt_irrefl _ (Eq.subst (motive := fun t => Nat.lt t (Nat.pow b 2)) h
      ((Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero _)).mpr l))
  match Nat.lt_or_ge a b with
  | .inl l => False.elim (no h l)
  | .inr g => match Nat.eq_or_lt_of_le g with
    | .inl e => e.symm
    | .inr l => False.elim (no h.symm l)

/-- If the tested set `T` contains exactly one point of every pair `x`, `s x`, a pair of fixed
subsets is a single subset: take the first on `T` and the second off `T`. -/
private theorem count_pairs (hs : HasShape k s) (inv : ∀ x, Eq (s (s x)) x) {T : X → Bool}
    (hT : SameSet (k T) T) {f : Nat} (hf : HasCount SameSet (fun S => SameSet (k S) S) f)
    (respects : Respects SameSet (fun S => SameSet (k S) S)) :
    HasCard (SameSet (X := X)) (Nat.mul f f) :=
  have flip {S : X → Bool} (h : SameSet (k S) S) (x : X) : Eq (S x) (Bool.not (S (s x))) :=
    (h x).symm.trans (hs S x)
  have flipT (x : X) : Eq (T (s x)) (Bool.not (T x)) :=
    (bool_not_not _).symm.trans (congrArg Bool.not (flip hT x)).symm
  have fixed {S : X → Bool} (h : ∀ x, Eq (S x) (Bool.not (S (s x)))) : SameSet (k S) S :=
    fun x => (hs S x).trans (h x).symm
  let join (p : Prod (X → Bool) (X → Bool)) : X → Bool := fun x => pick (T x) (p.fst x) (p.snd x)
  let first (U : X → Bool) : X → Bool := fun x => pick (T x) (U x) (Bool.not (U (s x)))
  let second (U : X → Bool) : X → Bool := fun x => pick (T x) (Bool.not (U (s x))) (U x)
  have back (U : X → Bool) (x : X) : Eq (U x) (Bool.not (Bool.not (U (s (s x))))) :=
    (congrArg U (inv x)).symm.trans (bool_not_not _).symm
  HasCount.image setEquivalence (HasCount.prod setEquivalence setEquivalence hf hf respects) join
    (fun _ _ => True.intro)
    (fun p q _ _ e x => (congrArg (fun a => pick (T x) a (p.snd x)) (e.left x)).trans
      (congrArg (pick (T x) (q.fst x)) (e.right x)))
    (fun p q hp hq e =>
      have onT {x : X} (t : Eq (T x) .true) : Eq (p.fst x) (q.fst x) :=
        (pick_true t).symm.trans ((e x).trans (pick_true t))
      have offT {x : X} (t : Eq (T x) .false) : Eq (p.snd x) (q.snd x) :=
        (pick_false t).symm.trans ((e x).trans (pick_false t))
      ⟨fun x => match Bool.eq_false_or_eq_true (T x) with
          | .inl t => onT t
          | .inr t => (flip hp.left x).trans ((congrArg Bool.not
              (onT ((flipT x).trans (congrArg Bool.not t)))).trans (flip hq.left x).symm),
        fun x => match Bool.eq_false_or_eq_true (T x) with
          | .inr t => offT t
          | .inl t => (flip hp.right x).trans ((congrArg Bool.not
              (offT ((flipT x).trans (congrArg Bool.not t)))).trans (flip hq.right x).symm)⟩)
    (fun U _ => ⟨⟨first U, second U⟩,
      ⟨fixed (fun x => match Bool.eq_false_or_eq_true (T x) with
          | .inl t => (pick_true t).trans ((back U x).trans (congrArg Bool.not
              (pick_false ((flipT x).trans (congrArg Bool.not t)))).symm)
          | .inr t => (pick_false t).trans (congrArg Bool.not
              (pick_true ((flipT x).trans (congrArg Bool.not t)))).symm),
        fixed (fun x => match Bool.eq_false_or_eq_true (T x) with
          | .inl t => (pick_true t).trans (congrArg Bool.not
              (pick_false ((flipT x).trans (congrArg Bool.not t)))).symm
          | .inr t => (pick_false t).trans ((back U x).trans (congrArg Bool.not
              (pick_true ((flipT x).trans (congrArg Bool.not t)))).symm))⟩,
      fun x => match Bool.eq_false_or_eq_true (T x) with
        | .inl t => ((pick_true t).trans (pick_true t)).symm
        | .inr t => ((pick_false t).trans (pick_false t)).symm⟩)

/-- A set that contains exactly one point of every pair `x`, `s x` has half of the points. -/
private theorem half_card (inv : ∀ x, Eq (s (s x)) x) {n : Nat} (hX : HasCard (Eq (α := X)) n)
    {T : X → Bool} (hT : ∀ x, Eq (T (s x)) (Bool.not (T x))) : Exists fun h => Eq n (Nat.add h h) :=
  have respects : Respects (Eq (α := X)) (fun x => Eq (T x) .true) := fun _ _ e t =>
    Eq.subst (motive := fun x => Eq (T x) .true) e t
  let ⟨h, _, inside⟩ := HasCard.count eqEquivalence hX respects (fun x =>
    match Bool.eq_false_or_eq_true (T x) with
    | .inl t => .inl t
    | .inr f => .inr (fun t => clash t f))
  have outside : HasCount (Eq (α := X)) (fun x => Not (Eq (T x) .true)) h :=
    HasCount.image eqEquivalence inside s
      (fun x t u => clash u ((hT x).trans (congrArg Bool.not t)))
      (fun _ _ _ _ e => congrArg s e)
      (fun x y _ _ e => (inv x).symm.trans ((congrArg s e).trans (inv y)))
      (fun x t => ⟨s x, (hT x).trans (congrArg Bool.not (Bool.eq_false_of_ne_true t)),
        (inv x).symm⟩)
  ⟨h, (HasCard.count_add_count_not eqEquivalence hX respects inside outside).symm⟩

/-- **The number of fixed subsets.** Consider an order-reversing involution of the subsets of a set
with `n` elements. If it sends no singleton to its complement, then `n = h + h` for some `h` and it
fixes exactly `2 ^ h` subsets; otherwise it fixes none. One of the two cases always holds. -/
theorem card_fixed {n : Nat} (hX : HasNumbering (Eq (α := X)) n) (anti : Antitone k)
    (inv : Involutive k) :
    Or (And (NoSingletonToCompl k) (Exists fun h => And (Eq n (Nat.add h h))
        (HasCount SameSet (fun S => SameSet (k S) S) (Nat.pow 2 h))))
      (And (Not (NoSingletonToCompl k)) (HasCount SameSet (fun S => SameSet (k S) S) 0)) :=
  let ⟨card, _, ht⟩ := (hasNumbering_iff eqEquivalence).mp hX
  let ⟨s, square, hs, _⟩ := (antitone_involutive_iff hX k).mp ⟨anti, inv⟩
  have moved := hs.noSingletonToCompl_iff (fun x => ⟨_, fun y => ht y x⟩) square
  match HasCount.exists_or_forall eqEquivalence card (Q := fun x => Eq (s x) x)
      (S := fun x => Not (Eq (s x) x))
      (fun _ _ e h => Eq.subst (motive := fun x => Not (Eq (s x) x)) e h)
      (fun _ _ => HasCount.rel_or_not eqEquivalence card True.intro True.intro) with
  | .inl ⟨x, _, e⟩ =>
    have no : Not (NoSingletonToCompl k) := fun h => moved.mp h x e
    .inr ⟨no, hasCount_zero (fun S h => no (noSingletonToCompl_of_fixed anti inv ⟨S, h⟩))⟩
  | .inr moves =>
    let ⟨less, tournament⟩ := hX.exists_tournament
    let T : X → Bool := fun x => less x (s x)
    have fixedT : SameSet (k T) T :=
      hs.exists_fixed square tournament (fun x => moves x True.intro)
    have hT (x : X) : Eq (T (s x)) (Bool.not (T x)) :=
      (bool_not_not _).symm.trans (congrArg Bool.not ((hs T x).symm.trans (fixedT x)))
    let ⟨h, half⟩ := half_card square card hT
    have respects : Respects SameSet (fun S => SameSet (k S) S) := fun S S' e fixed x =>
      (hs S' x).trans ((congrArg Bool.not (e (s x)).symm).trans
        ((hs S x).symm.trans ((fixed x).trans (e x))))
    let ⟨f, _, hf⟩ := HasCard.count setEquivalence (hasCard_subsets hX) respects (fun S =>
      HasCount.rel_or_not setEquivalence (hasCard_subsets hX) (a := k S) (b := S)
        True.intro True.intro)
    have total : Eq (Nat.mul f f) (Nat.pow 2 n) := HasCount.unique setEquivalence
      (count_pairs hs square fixedT hf respects) (hasCard_subsets hX)
    have value : Eq f (Nat.pow 2 h) := square_injective ((Nat.pow_two f).trans
      (total.trans ((congrArg (Nat.pow 2) half).trans ((Nat.pow_add 2 h h).trans
        (Nat.pow_two _).symm))))
    .inl ⟨moved.mpr (fun x => moves x True.intro), h, half,
      Eq.subst (motive := HasCount SameSet (fun S => SameSet (k S) S)) value hf⟩

/-- **The square of the number of fixed subsets.** Let an order-reversing involution of the subsets
of a set with `n` elements fix exactly `f` subsets. Then `f ^ 2 = 2 ^ n` if and only if no singleton
is sent to its complement. -/
theorem card_fixed_sq_iff {n f : Nat} (hX : HasNumbering (Eq (α := X)) n) (anti : Antitone k)
    (inv : Involutive k) (hf : HasCount SameSet (fun S => SameSet (k S) S) f) :
    Iff (Eq (Nat.pow f 2) (Nat.pow 2 n)) (NoSingletonToCompl k) :=
  match card_fixed hX anti inv with
  | .inl ⟨yes, h, half, count⟩ => ⟨fun _ => yes, fun _ =>
      have value := HasCount.unique setEquivalence hf count
      (congrArg (fun t => Nat.pow t 2) value).trans ((Nat.pow_two _).trans
        ((Nat.pow_add 2 h h).symm.trans (congrArg (Nat.pow 2) half.symm)))⟩
  | .inr ⟨no, count⟩ => ⟨fun e =>
      have value := HasCount.unique setEquivalence hf count
      False.elim (Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt Nat.zero)
        (e.symm.trans (congrArg (fun t => Nat.pow t 2) value)) (Nat.two_pow_pos n))),
    fun h => False.elim (no h)⟩

/-- The number of fixed subsets of an order-reversing involution on a finite type exists. -/
theorem exists_card_fixed {n : Nat} (hX : HasNumbering (Eq (α := X)) n) (anti : Antitone k)
    (inv : Involutive k) : Exists (HasCount SameSet (fun S => SameSet (k S) S)) :=
  match card_fixed hX anti inv with
  | .inl ⟨_, _, _, count⟩ => ⟨_, count⟩
  | .inr ⟨_, count⟩ => ⟨_, count⟩

end Omega.DeMorgan
