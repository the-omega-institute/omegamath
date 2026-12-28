/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Ring.AxisAffine.Count
public import OmegaMath.Algebra.Ring.AxisAffine.Through
public import OmegaMath.Data.Finite.Search

/-!
Omega original.

For numbered finite rings and numbered nonempty finite sets of axes, points correspond to
maximal Boolean families of commuting idempotent maps via their fixed points exactly when
all idempotent elements are central. The version for predicates uses coordinate choice, finitely
many idempotent elements and a decision on which multipliers occur on each axis. Extending the
correspondence to arbitrary predicates would imply weak excluded middle even for a finite field.
-/

noncomputable section

@[expose] public section

namespace Omega.AxisAffine

open Omega FiniteCount

variable {ι : Type v} {A : Type u} {relation : A → A → Prop} (R : RingOps A relation)

/-- The idempotent maps that fix the point `c`. -/
def Fixing (c : ι → A) (P : AxisAffine ι A) : Prop :=
  And (Idempotent R P) (SamePoint R (act R P c) c)

/-- The members of the family are idempotent and commute with each other. -/
def CommutingIdempotents (C : AxisAffine ι A → Prop) : Prop :=
  And (∀ P, C P → Idempotent R P)
    (∀ P Q, C P → C Q → Same R (comp R P Q) (comp R Q P))

/-- The family consists of commuting idempotent maps and contains every larger such family. -/
def MaximalCommuting (C : AxisAffine ι A → Prop) : Prop :=
  And (CommutingIdempotents R C)
    (∀ D, CommutingIdempotents R D → (∀ P, C P → D P) → ∀ P, D P → C P)

/-- For every axis and every idempotent element, some member of the family has this multiplier on
this axis, or none has. -/
def Located (C : AxisAffine ι A → Prop) : Prop :=
  ∀ i e, R.IsIdempotent e → Or (Exists fun P => And (C P) (R.eqv (P.mult i) e))
    (Not (Exists fun P => And (C P) (R.eqv (P.mult i) e)))

/-- A Boolean family of commuting idempotent maps that does not distinguish equal maps. -/
def BooleanCommuting (C : AxisAffine ι A → Bool) : Prop :=
  And (CommutingIdempotents R (fun P => Eq (C P) .true)) (∀ P Q, Same R P Q → Eq (C P) (C Q))

/-- A Boolean family of commuting idempotent maps that contains every larger such family. -/
def MaximalBooleanCommuting (C : AxisAffine ι A → Bool) : Prop :=
  And (BooleanCommuting R C) (∀ D, BooleanCommuting R D →
    (∀ P, Eq (C P) .true → Eq (D P) .true) → ∀ P, Eq (D P) .true → Eq (C P) .true)

/-- The map that sends every point to `c`. -/
def constantMap (c : ι → A) : AxisAffine ι A := ⟨fun _ => R.zero, c⟩

variable {R} (law : R.Laws)
include law

/-- The constant map to `c` is idempotent and fixes `c`. -/
theorem fixing_constantMap (c : ι → A) : Fixing R c (constantMap R c) :=
  ⟨(idempotent_iff law _).mpr (fun i => ⟨law.mul_zero R.zero, law.zero_mul (c i)⟩),
    fun _ => act_of_pin law (law.refl _) c⟩

/-- A map that commutes with the constant map to `c` fixes `c`. -/
theorem fixed_of_commute_constantMap {P : AxisAffine ι A} {c : ι → A}
    (h : Same R (comp R P (constantMap R c)) (comp R (constantMap R c) P)) :
    SamePoint R (act R P c) c :=
  fun i => law.trans (h i).right (act_of_pin law (law.refl _) P.shift)

/-- If idempotent elements are central, the idempotent maps fixing a point commute. -/
theorem fixing_commuting (central : R.CentralIdempotents) (c : ι → A) :
    CommutingIdempotents R (Fixing R c) :=
  ⟨fun _ h => h.left, fun P Q hP hQ => commute_of_fixed law
    (fun i => central _ ((idempotent_iff law P).mp hP.left i).left (Q.mult i)) hP.right hQ.right⟩

/-- **The family of a point is maximal.** If idempotent elements are central, the idempotent maps
that fix `c` contain every family of commuting idempotent maps that contains them. -/
theorem fixing_maximal (central : R.CentralIdempotents) (c : ι → A) :
    MaximalCommuting R (Fixing R c) :=
  ⟨fixing_commuting law central c, fun _ hD sub P hP => ⟨hD.left P hP,
    fixed_of_commute_constantMap law (hD.right P _ hP (sub _ (fixing_constantMap law c)))⟩⟩

/-- Every idempotent element occurs as a multiplier in the family of a point. -/
theorem fixing_located (c : ι → A) : Located R (Fixing R c) :=
  fun _ e he => .inl ⟨through R c (fun _ => e),
    ⟨through_idempotent law c (fun _ => he), through_fix law c _⟩, law.refl e⟩

/-- Two points have the same family exactly when they are equal; the inclusion of one family in
the other already implies equality. -/
theorem fixing_iff (c d : ι → A) :
    And ((∀ P, Fixing R c P → Fixing R d P) → SamePoint R c d)
      (SamePoint R c d → ∀ P, Iff (Fixing R c P) (Fixing R d P)) :=
  have move {c d : ι → A} (e : SamePoint R c d) (P : AxisAffine ι A) (h : Fixing R c P) :
      Fixing R d P :=
    ⟨h.left, fun i => law.trans (act_congr law (same_refl law P) (fun j => law.symm (e j)) i)
      (law.trans (h.right i) (e i))⟩
  ⟨fun sub i => law.symm_trans (act_of_pin law (law.refl _) d)
      ((sub _ (fixing_constantMap law c)).right i),
    fun e P => ⟨move e P, move (fun i => law.symm (e i)) P⟩⟩

/-! ### Common fixed points -/

private theorem swap {P Q : AxisAffine ι A} (h : Same R (comp R P Q) (comp R Q P)) (i : ι)
    (a : A) : R.eqv (act R P (fun _ => act R Q (fun _ => a) i) i)
      (act R Q (fun _ => act R P (fun _ => a) i) i) :=
  law.symm_trans (act_comp law P Q (fun _ => a) i)
    (law.trans (act_congr law h (fun _ => law.refl a) i) (act_comp law Q P (fun _ => a) i))

/-- Commuting idempotent maps with the same multiplier on an axis have the same shift there. -/
private theorem shift_eq {P Q : AxisAffine ι A} (hP : Idempotent R P) (hQ : Idempotent R Q)
    (h : Same R (comp R P Q) (comp R Q P)) {i : ι} (m : R.eqv (P.mult i) (Q.mult i)) :
    R.eqv (P.shift i) (Q.shift i) :=
  have vanish {P Q : AxisAffine ι A} (hQ : Idempotent R Q) (m : R.eqv (P.mult i) (Q.mult i)) :
      R.eqv (act R P Q.shift i) (P.shift i) :=
    law.trans (law.add_right (law.trans (law.mul_right m _)
      ((idempotent_iff law Q).mp hQ i).right) _) (law.zero_add _)
  law.symm_trans (vanish hQ m) (law.trans (h i).right (vanish hP (law.symm m)))

private theorem exists_fixed_on_axis {C : AxisAffine ι A → Prop} (hC : CommutingIdempotents R C)
    (located : Located R C) (i : ι) : (xs : List A) → (∀ e, List.Mem e xs → R.IsIdempotent e) →
    Exists fun a => ∀ P, C P → (Exists fun e => And (List.Mem e xs) (R.eqv (P.mult i) e)) →
      R.eqv (act R P (fun _ => a) i) a
  | .nil, _ => ⟨R.zero, fun _ _ ⟨_, m, _⟩ => False.elim (List.not_mem_nil m)⟩
  | .cons x xs, idem =>
    let ⟨a, fixed⟩ := exists_fixed_on_axis hC located i xs (fun e m => idem e (.tail x m))
    match located i x (idem x (.head xs)) with
    | .inr no => ⟨a, fun P hP ⟨e, m, r⟩ => match List.eq_or_mem_of_mem_cons m with
      | .inl s => False.elim (no ⟨P, hP, Eq.subst (motive := R.eqv (P.mult i)) s r⟩)
      | .inr m => fixed P hP ⟨e, m, r⟩⟩
    | .inl ⟨Q, hQ, q⟩ => ⟨act R Q (fun _ => a) i, fun P hP ⟨e, m, r⟩ =>
      match List.eq_or_mem_of_mem_cons m with
      | .inl s =>
        have mult : R.eqv (P.mult i) (Q.mult i) :=
          law.trans_symm (Eq.subst (motive := R.eqv (P.mult i)) s r) q
        have shift := shift_eq law (hC.left P hP) (hC.left Q hQ) (hC.right P Q hP hQ) mult
        law.trans (law.add_congr (law.mul_right mult _) shift)
          (law.symm_trans (act_comp law Q Q (fun _ => a) i)
            (act_congr law (hC.left Q hQ) (fun _ => law.refl a) i))
      | .inr m => law.trans (swap law (hC.right P Q hP hQ) i a)
          (law.add_right (law.mul_left _ (fixed P hP ⟨e, m, r⟩)) _)⟩

/-- **Commuting idempotent maps have a common fixed point.** The ring has finitely many idempotent
elements, coordinates can be chosen on all axes at once, and it is decided which idempotent
elements occur as multipliers of the family. Idempotent elements need not be central. -/
theorem exists_common_fixed_point (choice : AxisChoice ι A) {m : Nat}
    (idem : HasCount R.eqv R.IsIdempotent m) {C : AxisAffine ι A → Prop}
    (hC : CommutingIdempotents R C) (located : Located R C) :
    Exists fun c : ι → A => ∀ P, C P → SamePoint R (act R P c) c :=
  let ⟨xs, ⟨inside, _, cover⟩, _⟩ := idem
  let ⟨c, hc⟩ := choice (fun i a => ∀ P, C P → R.eqv (act R P (fun _ => a) i) a) (fun i =>
    let ⟨a, fixed⟩ := exists_fixed_on_axis law hC located i xs inside
    ⟨a, fun P hP => fixed P hP (cover _ ((idempotent_iff law P).mp (hC.left P hP) i).left)⟩)
  ⟨c, fun P hP i => hc i P hP⟩

private theorem central_of_commuting (axis : Nonempty ι)
    (h : ∀ c : ι → A, CommutingIdempotents R (Fixing R c)) : R.CentralIdempotents :=
  (central_idempotents_tfae law axis).right.left.mpr (fun P Q hP hQ ⟨c, p, q⟩ =>
    (h c).right P Q ⟨hP, (mem_range_act_iff law hP c).mp p⟩ ⟨hQ, (mem_range_act_iff law hQ c).mp q⟩)

/-! ### Points and maximal families -/

/-- **Points and maximal commuting families, for any ring with finitely many idempotent elements.**
Take a nonempty family of axes on which coordinates can be chosen at once. Sending a point to
the idempotent maps that fix it is a bijection from the points onto the located maximal families
of commuting idempotent maps if and only if the idempotent elements are central. A family is
located when it is decided which idempotent elements occur in it as multipliers. With excluded
middle every family is located. Finitely many axes with a Boolean equality test allow the choice of
coordinates; for other sets of axes the choice is a hypothesis, which holds if choice does. -/
theorem maximal_commuting_bijOn_iff_of_located (axis : Nonempty ι) (choice : AxisChoice ι A)
    {m : Nat} (idem : HasCount R.eqv R.IsIdempotent m) :
    Iff (And (∀ c : ι → A, And (MaximalCommuting R (Fixing R c)) (Located R (Fixing R c)))
        (And (∀ c d : ι → A, Iff (∀ P, Iff (Fixing R c P) (Fixing R d P)) (SamePoint R c d))
          (∀ C : AxisAffine ι A → Prop, MaximalCommuting R C → Located R C →
            Exists fun c : ι → A => ∀ P, Iff (C P) (Fixing R c P))))
      R.CentralIdempotents :=
  ⟨fun h => central_of_commuting law axis (fun c => (h.left c).left.left),
    fun central => ⟨fun c => ⟨fixing_maximal law central c, fixing_located law c⟩,
      fun c d => ⟨fun h => (fixing_iff law c d).left (fun P => (h P).mp),
        (fixing_iff law c d).right⟩,
      fun C hC located =>
        let ⟨c, fixed⟩ := exists_common_fixed_point law choice idem hC.left located
        have sub (P : AxisAffine ι A) (hP : C P) : Fixing R c P := ⟨hC.left.left P hP, fixed P hP⟩
        ⟨c, fun P => ⟨sub P, hC.right _ (fixing_commuting law central c) sub P⟩⟩⟩⟩

/-- Over a finite ring and finitely many axes there are finitely many maps. -/
theorem exists_card_maps {n m : Nat} (axes : HasNumbering (Eq (α := ι)) n)
    (hK : HasCard R.eqv m) : HasCard (Same (ι := ι) R) (Nat.pow (Nat.mul m m) n) :=
  HasCount.image (sameEquivalence law)
    (HasCard.functions (bothEquivalence law.equivalence law.equivalence) axes
      (HasCard.prod law.equivalence law.equivalence hK hK))
    (fun f => ⟨fun i => (f i).fst, fun i => (f i).snd⟩) (fun _ _ => True.intro)
    (fun _ _ _ _ e => e) (fun _ _ _ _ e => e)
    (fun P _ => ⟨fun i => ⟨P.mult i, P.shift i⟩, True.intro, same_refl law P⟩)

/-- Over a finite ring and finitely many axes every decided family is located. -/
theorem located_of_decided {n m : Nat} (axes : HasNumbering (Eq (α := ι)) n)
    (hK : HasCard R.eqv m) {C : AxisAffine ι A → Prop} (respects : Respects (Same R) C)
    (decided : ∀ P, Or (C P) (Not (C P))) : Located R C :=
  fun i e _ =>
    match HasCount.exists_or_forall (sameEquivalence law) (exists_card_maps law axes hK)
        (Q := fun P => And (C P) (R.eqv (P.mult i) e))
        (S := fun P => Not (And (C P) (R.eqv (P.mult i) e)))
        (fun P Q s no h => no ⟨respects Q P (same_symm law s) h.left,
          law.trans (s i).left h.right⟩)
        (fun P _ => match decided P, HasCount.rel_or_not law.equivalence hK (a := P.mult i) (b := e)
            True.intro True.intro with
          | .inl p, .inl q => .inl ⟨p, q⟩
          | .inr p, _ => .inr (fun h => p h.left)
          | _, .inr q => .inr (fun h => q h.right)) with
    | .inl ⟨P, _, h⟩ => .inl ⟨P, h⟩
    | .inr no => .inr (fun ⟨P, h⟩ => no P True.intro h)

/-- Over a ring with a Boolean equality test and finitely many axes, a Boolean function tells the
idempotent maps that fix a point from the others. -/
theorem exists_boolean_fixing {n : Nat} (axes : HasNumbering (Eq (α := ι)) n) {test : A → A → Bool}
    (ht : IsTest R.eqv test) (c : ι → A) : Exists fun C : AxisAffine ι A → Bool =>
      ∀ P, Iff (Eq (C P) .true) (Fixing R c P) :=
  let ⟨every, all⟩ := axes.exists_every
  ⟨fun P => every (fun i => Bool.and (test (R.mul (P.mult i) (P.mult i)) (P.mult i))
      (Bool.and (test (R.mul (P.mult i) (P.shift i)) R.zero) (test (act R P c i) (c i)))),
    fun P => Iff.trans (all _) ⟨fun h =>
      ⟨(idempotent_iff law P).mpr (fun i =>
          have k := and_true_iff.mp (h i)
          ⟨(ht _ _).mp k.left, (ht _ _).mp (and_true_iff.mp k.right).left⟩),
        fun i => (ht _ _).mp (and_true_iff.mp (and_true_iff.mp (h i)).right).right⟩,
      fun h i => and_true_iff.mpr ⟨(ht _ _).mpr ((idempotent_iff law P).mp h.left i).left,
        and_true_iff.mpr ⟨(ht _ _).mpr ((idempotent_iff law P).mp h.left i).right,
          (ht _ _).mpr (h.right i)⟩⟩⟩⟩

/-- **Points and maximal commuting families over a finite ring.** Let the ring and the nonempty set
of axes be finite with Boolean equality tests. Sending a point to the idempotent maps that fix
it is a bijection from the points onto the maximal Boolean families of commuting idempotent maps
if and only if the idempotent elements are central. Families are Boolean because for families given
by arbitrary predicates the statement would decide, for every proposition, whether its negation
holds. The proof uses finiteness to search the maps; finiteness is not claimed to be necessary. -/
theorem maximal_commuting_bijOn_iff {n m : Nat} (axes : HasNumbering (Eq (α := ι)) n)
    (axis : Nonempty ι) (hK : HasNumbering R.eqv m) :
    Iff (And (∀ c : ι → A, Exists fun C : AxisAffine ι A → Bool =>
          And (MaximalBooleanCommuting R C) (∀ P, Iff (Eq (C P) .true) (Fixing R c P)))
        (And (∀ c d : ι → A, Iff (∀ P, Iff (Fixing R c P) (Fixing R d P)) (SamePoint R c d))
          (∀ C : AxisAffine ι A → Bool, MaximalBooleanCommuting R C →
            Exists fun c : ι → A => ∀ P, Iff (Eq (C P) .true) (Fixing R c P))))
      R.CentralIdempotents :=
  let ⟨card, _, ht⟩ := (hasNumbering_iff law.equivalence).mp hK
  have transfer {C D : AxisAffine ι A → Prop} (same : ∀ P, Iff (C P) (D P))
      (h : CommutingIdempotents R C) : CommutingIdempotents R D :=
    ⟨fun P hP => h.left P ((same P).mpr hP),
      fun P Q hP hQ => h.right P Q ((same P).mpr hP) ((same Q).mpr hQ)⟩
  have boolean (central : R.CentralIdempotents) (c : ι → A) :
      Exists fun C : AxisAffine ι A → Bool =>
        And (BooleanCommuting R C) (∀ P, Iff (Eq (C P) .true) (Fixing R c P)) :=
    let ⟨C, hC⟩ := exists_boolean_fixing law axes ht c
    have step {P Q : AxisAffine ι A} (s : Same R P Q) (h : Eq (C P) .true) : Eq (C Q) .true :=
      have p := (hC P).mp h
      (hC Q).mpr ⟨same_trans law (comp_congr law (same_symm law s) (same_symm law s))
          (same_trans law p.left s),
        fun i => law.trans (act_congr law (same_symm law s) (fun _ => law.refl _) i) (p.right i)⟩
    ⟨C, ⟨transfer (fun P => Iff.symm (hC P)) (fixing_commuting law central c),
      fun P Q s => match Bool.eq_false_or_eq_true (C P), Bool.eq_false_or_eq_true (C Q) with
        | .inl p, _ => p.trans (step s p).symm
        | .inr p, .inr q => p.trans q.symm
        | .inr p, .inl q => False.elim (Bool.ne_false_of_eq_true (step (same_symm law s) q) p)⟩, hC⟩
  ⟨fun h => central_of_commuting law axis (fun c =>
      let ⟨_, max, same⟩ := h.left c
      transfer same max.left.left),
    fun central => ⟨fun c =>
        let ⟨C, hC, same⟩ := boolean central c
        ⟨C, ⟨hC, fun _ hD sub P hP => (same P).mpr ((fixing_maximal law central c).right _ hD.left
          (fun Q hQ => sub Q ((same Q).mpr hQ)) P hP)⟩, same⟩,
      fun c d => ⟨fun h => (fixing_iff law c d).left (fun P => (h P).mp),
        (fixing_iff law c d).right⟩,
      fun C hC =>
        let ⟨_, idem⟩ := HasCard.count law.equivalence card (Q := R.IsIdempotent)
          (fun _ _ e h => law.isIdempotent_congr e h)
          (fun _ => HasCount.rel_or_not law.equivalence card True.intro True.intro)
        let ⟨c, fixed⟩ := exists_common_fixed_point law (axes.axisChoice A) idem.right hC.left.left
          (located_of_decided law axes card (fun P Q s h => (hC.left.right P Q s).symm.trans h)
            (fun P => match Bool.eq_false_or_eq_true (C P) with
              | .inl h => .inl h
              | .inr h => .inr (fun t => Bool.ne_false_of_eq_true t h)))
        have sub (P : AxisAffine ι A) (hP : Eq (C P) .true) : Fixing R c P :=
          ⟨hC.left.left.left P hP, fixed P hP⟩
        let ⟨D, hD, same⟩ := boolean central c
        ⟨c, fun P => ⟨sub P, fun h =>
          hC.right D hD (fun Q hQ => (same Q).mpr (sub Q hQ)) P ((same P).mpr h)⟩⟩⟩⟩

/-! ### Why the families are located -/

/-- **Points for all maximal families need a classical principle.** Take a nontrivial ring with
decided equality and central idempotent elements, for instance the ring with two elements, and
at least one axis. If every maximal family of commuting idempotent maps, given by an arbitrary
predicate, is the family of a point, then for every proposition its negation or its double
negation holds. -/
theorem weak_excluded_middle_of_points (axis : Nonempty ι)
    (dec : ∀ a b, Or (R.eqv a b) (Not (R.eqv a b))) (nontrivial : Not (R.eqv R.zero R.one))
    (central : R.CentralIdempotents)
    (points : ∀ C : AxisAffine ι A → Prop, MaximalCommuting R C →
      Exists fun c : ι → A => ∀ P, Iff (C P) (Fixing R c P))
    (p : Prop) : Or (Not p) (Not (Not p)) :=
  let zero : ι → A := fun _ => R.zero
  let one : ι → A := fun _ => R.one
  let C (P : AxisAffine ι A) : Prop := And (Idempotent R P)
    (And (p → SamePoint R (act R P zero) zero) (Not p → SamePoint R (act R P one) one))
  have settle {a b : A} (h : Not (Not (R.eqv a b))) : R.eqv a b :=
    (dec a b).elim (fun e => e) (fun n => False.elim (h n))
  have commuting : CommutingIdempotents R C := ⟨fun _ h => h.left, fun P Q hP hQ =>
    have h : Not (Not (Same R (comp R P Q) (comp R Q P))) := fun no =>
      have np : Not p := fun hp => no ((fixing_commuting law central zero).right P Q
        ⟨hP.left, hP.right.left hp⟩ ⟨hQ.left, hQ.right.left hp⟩)
      no ((fixing_commuting law central one).right P Q
        ⟨hP.left, hP.right.right np⟩ ⟨hQ.left, hQ.right.right np⟩)
    fun i => ⟨settle (fun n => h (fun s => n (s i).left)),
      settle (fun n => h (fun s => n (s i).right))⟩⟩
  have maximal : MaximalCommuting R C := ⟨commuting, fun _ hD sub P hP => ⟨hD.left P hP,
    fun hp => fixed_of_commute_constantMap law (hD.right P _ hP (sub (constantMap R zero)
      ⟨(fixing_constantMap law zero).left, fun _ => (fixing_constantMap law zero).right,
        fun np => False.elim (np hp)⟩)),
    fun np => fixed_of_commute_constantMap law (hD.right P _ hP (sub (constantMap R one)
      ⟨(fixing_constantMap law one).left, fun hp => False.elim (np hp),
        fun _ => (fixing_constantMap law one).right⟩))⟩⟩
  let ⟨c, same⟩ := points C maximal
  have h : C (constantMap R c) := (same _).mpr (fixing_constantMap law c)
  axis.elim (fun i => (dec (c i) R.zero).elim
    (fun e => .inr (fun np => nontrivial (law.symm_trans e (law.symm_trans
      (act_of_pin law (law.refl _) one) (h.right.right np i)))))
    (fun n => .inl (fun hp => n (law.symm_trans (act_of_pin law (law.refl _) zero)
      (h.right.left hp i)))))

end Omega.AxisAffine
