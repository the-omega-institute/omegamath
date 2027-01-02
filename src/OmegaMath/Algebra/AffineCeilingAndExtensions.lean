/-
Copyright (c) 2027 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.SmallField.F4
public import OmegaMath.Algebra.ClosedWord.AxiomFree
public import OmegaMath.Algebra.ClosedWord.ProjectionQuotient
public import OmegaInit.Data.List.Pairwise
public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.List.Notation
public import OmegaInit.Data.Fin.Lemmas
public import OmegaInit.RCases

/-!
The constructive projective correspondence `SL₂(F₄) ≅ A₅`, including faithful
projective action, exact cardinalities and generation by normalized gates.

The affine carrier, universal commutative collapse to 64 slopes and exact
two-probe recovery are already provided by `ClosedWord.ProjectionQuotient`.
This module extends the existing field rather than introducing another one.
Adapted from the zero-axiom Ouroboros affine extension core.
-/

set_option genInjectivity false
set_option warningAsError true
set_option maxRecDepth 131072

noncomputable section
@[expose] public section

namespace Omega.AffineCeilingAndExtensions

open F4
noncomputable instance canonicalNatLt (n m : Nat) : Decidable (Omega.Nat.lt n m) :=
    Omega.Nat.decLt n m
open ClosedWord.AxiomFree (f4Elements f4Elements_complete)
abbrev fadd := F4.add
abbrev fmul := F4.mul

noncomputable instance : DecidableEq F4 := F4.decEq

private theorem map_member {A B : Type} (f : A → B) {a : A} {xs : List A} (h :
    (Omega.Membership.mem (xs) (a))) :
    (Omega.Membership.mem (xs.map f) (f a)) := by
  induction h with
  | head xs => exact .head _
  | tail b h ih => exact .tail _ ih

private theorem flat_member {A B : Type} (f : A → List B) {a : A} {b : B} {xs : List A}
    (ha : (Omega.Membership.mem (xs) (a))) (hb : (Omega.Membership.mem (f a) (b))) :
        (Omega.Membership.mem (xs.flatMap f) (b)) := by
  induction ha with
  | head xs => exact List.mem_append_left (xs.flatMap f) hb
  | tail z h ih => exact List.mem_append_right (f z) ih

structure Mat2 where
  a : F4
  b : F4
  c : F4
  d : F4

noncomputable instance instDecidableEqMat2 : DecidableEq Mat2 := fun m n =>
  @Omega.dite (Decidable ((Omega.Eq (m) (n)))) ((Omega.Eq (m.a) (n.a))) (F4.decEq m.a n.a)
    (fun ha =>
      @Omega.dite (Decidable ((Omega.Eq (m) (n)))) ((Omega.Eq (m.b) (n.b))) (F4.decEq m.b n.b)
        (fun hb =>
          @Omega.dite (Decidable ((Omega.Eq (m) (n)))) ((Omega.Eq (m.c) (n.c))) (F4.decEq m.c n.c)
            (fun hc =>
              @Omega.dite (Decidable ((Omega.Eq (m) (n)))) ((Omega.Eq (m.d) (n.d))) (F4.decEq m.d
                  n.d)
                (fun hd => .isTrue
                  ((Eq.map₂ (fun a b => Mat2.mk a b m.c m.d) ha hb).trans
                    (Eq.map₂ (Mat2.mk n.a n.b) hc hd)))
                (fun h => .isFalse (fun he => h (congrArg Mat2.d he))))
            (fun h => .isFalse (fun he => h (congrArg Mat2.c he))))
        (fun h => .isFalse (fun he => h (congrArg Mat2.b he))))
    (fun h => .isFalse (fun he => h (congrArg Mat2.a he)))

noncomputable def matrixMul (p q : Mat2) : Mat2 :=
  ⟨fadd (fmul p.a q.a) (fmul p.b q.c),fadd (fmul p.a q.b) (fmul p.b q.d),
   fadd (fmul p.c q.a) (fmul p.d q.c),fadd (fmul p.c q.b) (fmul p.d q.d)⟩
noncomputable def determinant (m : Mat2) : F4 := fadd (fmul m.a m.d) (fmul m.b m.c)
noncomputable def identityMatrix : Mat2 := ⟨one,zero,zero,one⟩
noncomputable def D : Mat2 := ⟨two,zero,zero,one⟩
noncomputable def E : Mat2 := ⟨one,zero,zero,two⟩
noncomputable def G : Mat2 := ⟨zero,one,one,one⟩

theorem determinant_G : (Omega.Eq (determinant G) (one)) := rfl
theorem G_square : (Omega.Eq (matrixMul G G) (⟨one,one,one,zero⟩)) := rfl
theorem G_cube : (Omega.Eq (matrixMul (matrixMul G G) G) (identityMatrix)) := rfl
theorem D_determinant : (Omega.Eq (determinant D) (two)) := rfl
theorem E_determinant : (Omega.Eq (determinant E) (two)) := rfl

noncomputable def specialD : Mat2 := ⟨three,zero,zero,two⟩
noncomputable def specialE : Mat2 := ⟨two,zero,zero,three⟩
theorem specialD_determinant : (Omega.Eq (determinant specialD) (one)) := rfl
theorem specialE_determinant : (Omega.Eq (determinant specialE) (one)) := rfl

inductive ProjectivePoint where
  | p0 | p1 | pw | pw2 | infinity

open ProjectivePoint

noncomputable def pointCode : ProjectivePoint → Nat
  | p0 => 0
  | p1 => 1
  | pw => 2
  | pw2 => 3
  | infinity => 4

theorem pointCode_injective (a b : ProjectivePoint) (h : (Omega.Eq (pointCode a) (pointCode b))) :
    (Omega.Eq (a) (b)) := by
  cases a <;> cases b <;> first | rfl | exact False.elim (of_decide_eq_false rfl h)

noncomputable instance instDecidableEqProjectivePoint : DecidableEq ProjectivePoint := fun p q =>
  @Omega.dite (Decidable (Omega.Eq p q)) (Omega.Eq (pointCode p) (pointCode q))
    (Omega.Nat.decEq (pointCode p) (pointCode q))
    (fun h => .isTrue (pointCode_injective p q h))
    (fun h => .isFalse (fun he => h (congrArg pointCode he)))
open ProjectivePoint

noncomputable def finitePoint : F4 → ProjectivePoint
  | zero => p0
  | one => p1
  | two => pw
  | three => pw2

noncomputable def project (x y : F4) : ProjectivePoint :=
  (Omega.ite ((Omega.Eq (y) (zero))) (infinity) (finitePoint (fmul x (F4.inv y))))
noncomputable def pointVector : ProjectivePoint → (Omega.Prod (F4) (F4))
  | p0 => (Omega.Prod.mk (zero) (one))
  | p1 => (Omega.Prod.mk (one) (one))
  | pw => (Omega.Prod.mk (two) (one))
  | pw2 => (Omega.Prod.mk (three) (one))
  | infinity => (Omega.Prod.mk (one) (zero))
noncomputable def matrixAction (m : Mat2) (p : ProjectivePoint) : ProjectivePoint :=
  let v := pointVector p
  project (fadd (fmul m.a v.1) (fmul m.b v.2))
    (fadd (fmul m.c v.1) (fmul m.d v.2))

noncomputable def actD : ProjectivePoint → ProjectivePoint
  | p0 => p0
  | p1 => pw
  | pw => pw2
  | pw2 => p1
  | infinity => infinity

noncomputable def actE : ProjectivePoint → ProjectivePoint
  | p0 => p0
  | p1 => pw2
  | pw => p1
  | pw2 => pw
  | infinity => infinity

noncomputable def actG : ProjectivePoint → ProjectivePoint
  | p0 => p1
  | p1 => infinity
  | pw => pw
  | pw2 => pw2
  | infinity => p0

theorem D_action (p : ProjectivePoint) : (Omega.Eq (matrixAction D p) (actD p)) := by
  cases p <;> rfl
theorem E_action (p : ProjectivePoint) : (Omega.Eq (matrixAction E p) (actE p)) := by
  cases p <;> rfl
theorem G_action (p : ProjectivePoint) : (Omega.Eq (matrixAction G p) (actG p)) := by
  cases p <;> rfl
theorem specialD_same_action (p : ProjectivePoint) : (Omega.Eq (matrixAction specialD p) (actD p))
    := by
  cases p <;> rfl
theorem specialE_same_action (p : ProjectivePoint) : (Omega.Eq (matrixAction specialE p) (actE p))
    := by
  cases p <;> rfl

theorem D_E_inverse (p : ProjectivePoint) : (Omega.Eq (actD (actE p)) (p)) := by cases p <;> rfl
theorem E_D_inverse (p : ProjectivePoint) : (Omega.Eq (actE (actD p)) (p)) := by cases p <;> rfl
theorem G_order_three (p : ProjectivePoint) : (Omega.Eq (actG (actG (actG p))) (p)) := by
  cases p <;> rfl

theorem special_linear_identity_kernel (m : Mat2) (hdet : (Omega.Eq (determinant m) (one)))
    (h : ∀ p, (Omega.Eq (matrixAction m p) (p))) : (Omega.Eq (m) (identityMatrix)) := by
  have h0 := h p0
  have h1 := h p1
  have hi := h infinity
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    first
      | rfl
      | exact False.elim (of_decide_eq_false rfl hdet)
      | exact False.elim (of_decide_eq_false rfl h0)
      | exact False.elim (of_decide_eq_false rfl hi)
      | exact False.elim (of_decide_eq_false rfl h1)

/-- A scalar GL₂ matrix can act trivially; raw GL₂ is not faithful on P¹. -/
theorem scalar_kernel_counterexample (p : ProjectivePoint) :
    (Omega.Eq (matrixAction ⟨two,zero,zero,two⟩ p) (p)) := by cases p <;> rfl

theorem scalar_kernel_nonidentity : (Omega.Ne ((⟨two,zero,zero,two⟩ : Mat2)) (identityMatrix)) := by
  exact Omega.of_decide_eq_true rfl


noncomputable def matrices : List Mat2 := f4Elements.flatMap fun a =>
  f4Elements.flatMap fun b => f4Elements.flatMap fun c =>
    f4Elements.map fun d => ⟨a,b,c,d⟩

noncomputable def specialLinearMatrices : List Mat2 := matrices.filter (fun m =>
    Omega.Decidable.decide ((Omega.Eq (determinant m) (one))))


noncomputable def actionCode (m : Mat2) : Nat :=
  (Omega.Nat.add ((Omega.Nat.mul (((Omega.Nat.add ((Omega.Nat.mul (pointCode (matrixAction m p0))
      (5))) (pointCode (matrixAction m p1))))) (5))) (pointCode (matrixAction m infinity)))

theorem special_linear_cardinality : (Omega.Eq (specialLinearMatrices.length) (60)) := rfl

theorem special_linear_action_codes : (Omega.Eq (specialLinearMatrices.map actionCode)
    ((Omega.List.cons (105) ((Omega.List.cons (45) ((Omega.List.cons (85) ((Omega.List.cons (65)
    ((Omega.List.cons (115) ((Omega.List.cons (55) ((Omega.List.cons (35) ((Omega.List.cons (95)
    ((Omega.List.cons (110) ((Omega.List.cons (80) ((Omega.List.cons (70) ((Omega.List.cons (40)
    ((Omega.List.cons (9) ((Omega.List.cons (21) ((Omega.List.cons (13) ((Omega.List.cons (17)
    ((Omega.List.cons (29) ((Omega.List.cons (101) ((Omega.List.cons (53) ((Omega.List.cons (77)
    ((Omega.List.cons (69) ((Omega.List.cons (86) ((Omega.List.cons (48) ((Omega.List.cons (107)
    ((Omega.List.cons (89) ((Omega.List.cons (66) ((Omega.List.cons (108) ((Omega.List.cons (47)
    ((Omega.List.cons (19) ((Omega.List.cons (7) ((Omega.List.cons (11) ((Omega.List.cons (23)
    ((Omega.List.cons (59) ((Omega.List.cons (117) ((Omega.List.cons (96) ((Omega.List.cons (38)
    ((Omega.List.cons (79) ((Omega.List.cons (27) ((Omega.List.cons (51) ((Omega.List.cons (103)
    ((Omega.List.cons (39) ((Omega.List.cons (97) ((Omega.List.cons (116) ((Omega.List.cons (58)
    ((Omega.List.cons (14) ((Omega.List.cons (8) ((Omega.List.cons (22) ((Omega.List.cons (16)
    ((Omega.List.cons (84) ((Omega.List.cons (113) ((Omega.List.cons (42) ((Omega.List.cons (71)
    ((Omega.List.cons (44) ((Omega.List.cons (73) ((Omega.List.cons (82) ((Omega.List.cons (111)
    ((Omega.List.cons (54) ((Omega.List.cons (28) ((Omega.List.cons (102) ((Omega.List.cons (76)
    (Omega.List.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    ))))))))))))))))))))))))))))))))))))))))))) := rfl

theorem special_linear_action_codes_nodup : (specialLinearMatrices.map actionCode).Nodup := by
  rw [special_linear_action_codes]
  exact Omega.of_decide_eq_true rfl

theorem every_matrix (m : Mat2) : (Omega.Membership.mem (matrices) (m)) :=
  flat_member _ (f4Elements_complete m.a)
    (flat_member _ (f4Elements_complete m.b)
      (flat_member _ (f4Elements_complete m.c)
        (map_member (fun d => Mat2.mk m.a m.b m.c d)
          (f4Elements_complete m.d))))

theorem filter_member {A : Type} (p : A → Bool) {a : A} {xs : List A}
    (h : (Omega.Membership.mem (xs) (a))) (ha : (Omega.Eq (p a) (Omega.Bool.true))) :
        (Omega.Membership.mem (xs.filter p) (a)) := by
  induction h with
  | head xs =>
    change (Omega.Membership.mem (((Omega.cond (p a) ((Omega.List.cons (a) (xs.filter p)))
        (xs.filter p)))) (a))
    rw [ha]
    exact .head _
  | @tail b xs h ih =>
    change (Omega.Membership.mem (((Omega.cond (p b) ((Omega.List.cons (b) (xs.filter p)))
        (xs.filter p)))) (a))
    cases hb : p b
    next =>
      exact ih
    next =>
      exact .tail _ ih

theorem every_special_linear_matrix (m : Mat2) (h : (Omega.Eq (determinant m) (one))) :
    (Omega.Membership.mem (specialLinearMatrices) (m)) := filter_member _ (every_matrix m)
        (decide_eq_true h)

private theorem pairwise_cons_parts {A : Type} {R : A → A → Prop} {a : A} {xs : List A}
    (h : List.Pairwise R (List.cons a xs)) :
    And (∀ b, Membership.mem xs b → R a b) (List.Pairwise R xs) :=
  List.Pairwise.rec
    (motive := fun ys _ => List.rec True (fun x rest _ =>
      And (∀ b, Membership.mem rest b → R x b) (List.Pairwise R rest)) ys)
    True.intro
    (fun head tail _ => And.intro head tail)
    h

theorem injective_of_nodup_codes {A : Type} (code : A → Nat) (xs : List A)
    (hn : (xs.map code).Nodup) (a b : A) (ha : (Omega.Membership.mem (xs) (a))) (hb :
        (Omega.Membership.mem (xs) (b)))
    (he : (Omega.Eq (code a) (code b))) : (Omega.Eq (a) (b)) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons x xs ih =>
    have pair := pairwise_cons_parts hn
    have hx := pair.1
    have ht := pair.2
    cases ha with
    | head xs =>
      cases hb with
      | head xs => rfl
      | tail _ hb => exact False.elim (hx _ (map_member code hb) he)
    | tail _ ha =>
      cases hb with
      | head xs => exact False.elim (hx _ (map_member code ha) he.symm)
      | tail _ hb => exact ih ht ha hb

/-- Full pairwise faithfulness of SL₂(F₄), beyond the identity-kernel check. -/
theorem special_linear_action_faithful (m n : Mat2)
    (hm : (Omega.Eq (determinant m) (one))) (hn : (Omega.Eq (determinant n) (one)))
    (h : ∀ p, (Omega.Eq (matrixAction m p) (matrixAction n p))) : (Omega.Eq (m) (n)) := by
  apply injective_of_nodup_codes actionCode specialLinearMatrices
    special_linear_action_codes_nodup m n (every_special_linear_matrix m hm)
    (every_special_linear_matrix n hn)
  unfold actionCode
  rw [h p0,h p1,h infinity]


/-- Left multiplication by the actual determinant-one gates has the declared action. -/
theorem specialD_left_action (m : Mat2) (_h : (Omega.Eq (determinant m) (one))) (p :
    ProjectivePoint) :
    (Omega.Eq (matrixAction (matrixMul specialD m) p) (actD (matrixAction m p))) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> rfl

theorem specialE_left_action (m : Mat2) (_h : (Omega.Eq (determinant m) (one))) (p :
    ProjectivePoint) :
    (Omega.Eq (matrixAction (matrixMul specialE m) p) (actE (matrixAction m p))) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;> rfl

theorem G_left_action (m : Mat2) (h : (Omega.Eq (determinant m) (one))) (p : ProjectivePoint) :
    (Omega.Eq (matrixAction (matrixMul G m) p) (actG (matrixAction m p))) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;>
    first | rfl | exact False.elim (of_decide_eq_false rfl h)

theorem specialD_left_determinant (m : Mat2) :
    (Omega.Eq (determinant (matrixMul specialD m)) (determinant m)) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem specialE_left_determinant (m : Mat2) :
    (Omega.Eq (determinant (matrixMul specialE m)) (determinant m)) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem G_left_determinant (m : Mat2) : (Omega.Eq (determinant (matrixMul G m)) (determinant m))
    := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- Words in the two projective generators and their explicit inverses. -/
inductive GateWord where
  | identity | d | g
  | product : GateWord → GateWord → GateWord
  | inverse : GateWord → GateWord

noncomputable def wordActionPair : GateWord → Prod (ProjectivePoint → ProjectivePoint)
    (ProjectivePoint → ProjectivePoint) :=
  GateWord.rec ⟨(fun p => p), (fun p => p)⟩ ⟨actD, actE⟩
    ⟨actG, (fun p => actG (actG p))⟩
    (fun _ _ u v => ⟨(fun p => u.1 (v.1 p)), (fun p => v.2 (u.2 p))⟩)
    (fun _ u => ⟨u.2, u.1⟩)

noncomputable def wordAction (w : GateWord) (p : ProjectivePoint) : ProjectivePoint :=
    (wordActionPair w).1 p

noncomputable def wordAction.wordUnAction (w : GateWord) (p : ProjectivePoint) : ProjectivePoint
    := (wordActionPair w).2 p


theorem wordAction_inverse (w : GateWord) (p : ProjectivePoint) :
    (Omega.And ((Omega.Eq (wordAction (.inverse w) (wordAction w p)) (p))) ((Omega.Eq (wordAction
        w (wordAction (.inverse w) p)) (p)))) := by
  induction w generalizing p with
  | identity => exact ⟨rfl,rfl⟩
  | d => exact ⟨E_D_inverse p,D_E_inverse p⟩
  | g => exact ⟨G_order_three p,G_order_three p⟩
  | product u v ihu ihv =>
    constructor
    next =>
      exact (congrArg (wordAction (.inverse v)) (ihu (wordAction v p)).1).trans (ihv p).1
    next =>
      exact (congrArg (wordAction u) (ihv (wordAction (.inverse u) p)).2).trans (ihu p).2
  | inverse u ih => exact ⟨(ih p).2,(ih p).1⟩


inductive PositiveGate where
  | d | e | g

noncomputable def gateAction : PositiveGate → ProjectivePoint → ProjectivePoint
  | .d, p => actD p
  | .e, p => actE p
  | .g, p => actG p

noncomputable def gateLeftMatrix : PositiveGate → Mat2 → Mat2
  | .d, m => matrixMul specialD m
  | .e, m => matrixMul specialE m
  | .g, m => matrixMul G m

noncomputable def gateListAction : List PositiveGate → ProjectivePoint → ProjectivePoint
  | Omega.List.nil, p => p
  | (Omega.List.cons (gate) (rest)), p => gateAction gate (gateListAction rest p)

noncomputable def gateListMatrix : List PositiveGate → Mat2
  | Omega.List.nil => identityMatrix
  | (Omega.List.cons (gate) (rest)) => gateLeftMatrix gate (gateListMatrix rest)

theorem gateList_append (us vs : List PositiveGate) (p : ProjectivePoint) :
    (Omega.Eq (gateListAction ((Omega.List.append (us) (vs))) p) (gateListAction us
        (gateListAction vs p))) := by
  induction us with
  | nil => rfl
  | cons a us ih => exact congrArg (gateAction a) ih

noncomputable def wordGatePair : GateWord → Prod (List PositiveGate) (List PositiveGate) :=
  GateWord.rec ⟨List.nil, List.nil⟩
    ⟨List.cons .d List.nil, List.cons .e List.nil⟩
    ⟨List.cons .g List.nil, List.cons .g (List.cons .g List.nil)⟩
    (fun _ _ u v => ⟨List.append u.1 v.1, List.append v.2 u.2⟩)
    (fun _ u => ⟨u.2, u.1⟩)

noncomputable def wordGates (w : GateWord) : List PositiveGate := (wordGatePair w).1

noncomputable def wordGates.inverseWordGates (w : GateWord) : List PositiveGate := (wordGatePair
    w).2


theorem wordGates_action (w : GateWord) (p : ProjectivePoint) :
    (Omega.And ((Omega.Eq (gateListAction (wordGates w) p) (wordAction w p))) ((Omega.Eq
        (gateListAction (wordGates (.inverse w)) p) (wordAction (.inverse w) p)))) := by
  induction w generalizing p with
  | identity => exact ⟨rfl,rfl⟩
  | d => exact ⟨rfl,rfl⟩
  | g => exact ⟨rfl,rfl⟩
  | product u v ihu ihv =>
    constructor
    next =>
      change (Omega.Eq (gateListAction ((Omega.List.append (wordGates u) (wordGates v))) p)
          (wordAction u (wordAction v p)))
      rw [gateList_append,(ihu _).1,(ihv p).1]
    next =>
      change (Omega.Eq (gateListAction ((Omega.List.append (wordGates (.inverse v)) (wordGates
          (.inverse u)))) p) (wordAction (.inverse v) (wordAction (.inverse u) p)))
      rw [gateList_append,(ihv _).2,(ihu p).2]
  | inverse u ih => exact ⟨(ih p).2,(ih p).1⟩

theorem gateList_determinant_one (gs : List PositiveGate) :
    (Omega.Eq (determinant (gateListMatrix gs)) (one)) := by
  induction gs with
  | nil => rfl
  | cons gate gs ih =>
    cases gate with
    | d => exact (specialD_left_determinant _).trans ih
    | e => exact (specialE_left_determinant _).trans ih
    | g => exact (G_left_determinant _).trans ih

theorem identity_matrix_action (p : ProjectivePoint) : (Omega.Eq (matrixAction identityMatrix p)
    (p)) := by
  cases p <;> rfl

theorem gateList_matrix_action (gs : List PositiveGate) (p : ProjectivePoint) :
    (Omega.Eq (matrixAction (gateListMatrix gs) p) (gateListAction gs p)) := by
  induction gs with
  | nil => exact identity_matrix_action p
  | cons gate gs ih =>
    cases gate with
    | d =>
      exact (specialD_left_action _ (gateList_determinant_one gs) p).trans (congrArg actD ih)
    | e =>
      exact (specialE_left_action _ (gateList_determinant_one gs) p).trans (congrArg actE ih)
    | g =>
      exact (G_left_action _ (gateList_determinant_one gs) p).trans (congrArg actG ih)

/-- Every abstract gate word, including inverses, is an actual determinant-one matrix action. -/
theorem every_word_realized_in_special_linear (w : GateWord) :
    (Omega.Exists (fun (m : Mat2) => (Omega.And ((Omega.Eq (determinant m) (one))) (∀ p, (Omega.Eq
        (matrixAction m p) (wordAction w p)))))) := by
  refine ⟨gateListMatrix (wordGates w),gateList_determinant_one _,?_⟩
  intro p
  exact (gateList_matrix_action _ p).trans (wordGates_action w p).1

/-- Conjugation and commutators use function-composition order. -/
noncomputable def conjugate (u v : GateWord) : GateWord := .product (.product u v) (.inverse u)
noncomputable def commutator (u v : GateWord) : GateWord :=
  .product (.product (.product u v) (.inverse u)) (.inverse v)
noncomputable def coreCommutator : GateWord := commutator .g .d

theorem core_commutator_nontrivial : (Omega.Eq (wordAction coreCommutator p1) (infinity)) := rfl

theorem core_commutator_fixed_point_identity (p : ProjectivePoint) :
    (Omega.Eq (wordAction coreCommutator p) (wordAction (commutator
        (conjugate (.product (.inverse .g) .d) coreCommutator)
        (conjugate .g coreCommutator)) p)) := by
  cases p <;> rfl

noncomputable def fiveCycle : GateWord := .product .d .g

theorem explicit_five_cycle :
    (Omega.And ((Omega.Eq (wordAction fiveCycle p0) (pw))) ((Omega.And ((Omega.Eq (wordAction
        fiveCycle pw) (pw2))) ((Omega.And ((Omega.Eq (wordAction fiveCycle pw2) (p1))) ((Omega.And
        ((Omega.Eq (wordAction fiveCycle p1) (infinity))) ((Omega.Eq (wordAction fiveCycle
        infinity) (p0)))))))))) := by
      exact Omega.of_decide_eq_true rfl

/-- Derived subgroups are represented as normal closures of commutators.
The congruence constructor identifies words inducing the same permutation.
Thus no quotient or function-extensionality principle is needed. -/
inductive Derived : Nat → GateWord → Prop where
  | base (w) : Derived 0 w
  | identity (n) : Derived n .identity
  | product {n u v} : Derived n u → Derived n v → Derived n (.product u v)
  | inverse {n u} : Derived n u → Derived n (.inverse u)
  | conjugate {n u} (v) : Derived n u → Derived n (conjugate v u)
  | commutator {n u v} : Derived n u → Derived n v → Derived ((Omega.Nat.add (n) (1))) (commutator
      u v)
  | congruent {n u v} : Derived n u →
      (∀ p, (Omega.Eq (wordAction u p) (wordAction v p))) → Derived n v

/-- This nonidentity element survives every derived level, not only the first. -/
theorem core_survives_every_derived_level (n : Nat) : Derived n coreCommutator := by
  induction n with
  | zero => exact .base _
  | succ n ih =>
    apply Derived.congruent
      (Derived.commutator (Derived.conjugate (.product (.inverse .g) .d) ih)
        (Derived.conjugate .g ih))
    intro p
    exact (core_commutator_fixed_point_identity p).symm

noncomputable def SolvableAction : Prop :=
  (Omega.Exists (fun n => ∀ w, Derived n w → ∀ p, (Omega.Eq (wordAction w p) (p))))

/-- A finite exact obstruction to solvability of the generated projective action. -/
theorem generated_action_not_solvable : (Omega.Not (SolvableAction)) := by
  intro h
  obtain ⟨n, hn⟩ := h
  have he := hn coreCommutator (core_survives_every_derived_level n) p1
  exact ProjectivePoint.noConfusion (core_commutator_nontrivial.symm.trans he)

end Omega.AffineCeilingAndExtensions

namespace Omega.AffineCeilingAndExtensions
open F4

private theorem am_local (a b c : F4) : (Omega.Eq (fadd (fadd a b) c) (fadd a (fadd b c))) :=
    F4.add_assoc a b c
private theorem ac_local (a b : F4) : (Omega.Eq (fadd a b) (fadd b a)) := F4.add_comm a b
private theorem aa_local (a : F4) : (Omega.Eq (fadd a a) (zero)) := F4.add_self a
private theorem az_local (a : F4) : (Omega.Eq (fadd a zero) (a)) := F4.add_zero a
private theorem za_local (a : F4) : (Omega.Eq (fadd zero a) (a)) := F4.zero_add a
private theorem mm_local (a b c : F4) : (Omega.Eq (fmul (fmul a b) c) (fmul a (fmul b c))) :=
    F4.mul_assoc a b c
private theorem mc_local (a b : F4) : (Omega.Eq (fmul a b) (fmul b a)) := F4.mul_comm a b
private theorem ma_local (a b c : F4) : (Omega.Eq (fmul a (fadd b c)) (fadd (fmul a b) (fmul a c))
    ) := F4.mul_add a b c

private theorem add_mul_local (a b c : F4) :
    (Omega.Eq (fmul (fadd a b) c) (fadd (fmul a c) (fmul b c))) := by
  rw [mc_local,ma_local,
    mc_local c a,mc_local c b]

private theorem shuffle_local (a b c d : F4) :
    (Omega.Eq (fadd (fadd a b) (fadd c d)) (fadd (fadd a c) (fadd b d))) := by
  rw [am_local,am_local]
  exact congrArg (fadd a)
    ((am_local b c d).symm.trans
      ((congrArg (fun z => fadd z d) (ac_local b c)).trans
        (am_local c b d)))

private theorem linear_comp_local (a b c d e f x y : F4) :
    (Omega.Eq (fadd (fmul (fadd (fmul a c) (fmul b e)) x)
      (fmul (fadd (fmul a d) (fmul b f)) y)) (fadd (fmul a (fadd (fmul c x) (fmul d y)))
      (fmul b (fadd (fmul e x) (fmul f y))))) := by
  rw [add_mul_local,add_mul_local,ma_local,ma_local]
  rw [mm_local,mm_local,
    mm_local,mm_local]
  exact shuffle_local _ _ _ _

noncomputable def vectorMulLocal (m : Mat2) (v : (Omega.Prod (F4) (F4))) : (Omega.Prod (F4) (F4)) :=
  (Omega.Prod.mk (fadd (fmul m.a v.1) (fmul m.b v.2)) (fadd (fmul m.c v.1) (fmul m.d v.2)))

theorem vector_matrix_composition_local (m n : Mat2) (v : (Omega.Prod (F4) (F4))) :
    (Omega.Eq (vectorMulLocal (matrixMul m n) v) (vectorMulLocal m (vectorMulLocal n v))) := by
  apply Prod.ext
  next =>
    exact linear_comp_local _ _ _ _ _ _ _ _
  next =>
    exact linear_comp_local _ _ _ _ _ _ _ _

private theorem normalized_vector_local (x y : F4) (h : (Omega.Ne ((Omega.Prod.mk (x) (y)))
    ((Omega.Prod.mk (zero) (zero))))) :
    (Omega.Exists (fun (k : F4) => (Omega.And ((Omega.Ne (k) (zero))) ((Omega.Eq (pointVector
        (project x y)) ((Omega.Prod.mk (fmul k x) (fmul k y)))))))) := by
  cases x <;> cases y <;>
    first
      | exact False.elim (h rfl)
      | exact ⟨one,by exact Omega.of_decide_eq_true rfl,rfl⟩
      | exact ⟨two,by exact Omega.of_decide_eq_true rfl,rfl⟩
      | exact ⟨three,by exact Omega.of_decide_eq_true rfl,rfl⟩

private theorem scaled_project_local (k x y : F4) (h : (Omega.Ne (k) (zero))) :
    (Omega.Eq (project (fmul k x) (fmul k y)) (project x y)) := by
  cases k <;> cases x <;> cases y <;> first | rfl | exact False.elim (h rfl)

private theorem scaled_linear_local (a b k x y : F4) :
    (Omega.Eq (fadd (fmul a (fmul k x)) (fmul b (fmul k y))) (fmul k (fadd (fmul a x) (fmul b y)))
        ) := by
  rw [ma_local]
  rw [← mm_local a k x,mc_local a k,
    mm_local k a x]
  rw [← mm_local b k y,mc_local b k,
    mm_local k b y]

private theorem project_normalization_local (m : Mat2) (v : (Omega.Prod (F4) (F4)))
    (h : (Omega.Ne (v) ((Omega.Prod.mk (zero) (zero))))) :
    (Omega.Eq (matrixAction m (project v.1 v.2)) (project (vectorMulLocal m v).1 (vectorMulLocal m
        v).2)) := by
  obtain ⟨k,hk,he⟩ := normalized_vector_local v.1 v.2 h
  change (Omega.Eq (project
    (fadd (fmul m.a (pointVector (project v.1 v.2)).1)
      (fmul m.b (pointVector (project v.1 v.2)).2))
    (fadd (fmul m.c (pointVector (project v.1 v.2)).1)
      (fmul m.d (pointVector (project v.1 v.2)).2))) (_))
  rw [he]
  change (Omega.Eq (project (fadd (fmul m.a (fmul k v.1)) (fmul m.b (fmul k v.2)))
    (fadd (fmul m.c (fmul k v.1)) (fmul m.d (fmul k v.2)))) (_))
  rw [scaled_linear_local,scaled_linear_local,scaled_project_local k _ _ hk]
  rfl

private theorem vector_nonzero_special_linear_local (m : Mat2)
    (hm : (Omega.Eq (determinant m) (one))) (p : ProjectivePoint) :
    (Omega.Ne (vectorMulLocal m (pointVector p)) ((Omega.Prod.mk (zero) (zero)))) := by
  rcases m with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> cases p <;>
    first | exact of_decide_eq_false rfl | exact False.elim (of_decide_eq_false rfl hm)

theorem projective_matrix_composition_local (m n : Mat2)
    (hn : (Omega.Eq (determinant n) (one))) (p : ProjectivePoint) :
    (Omega.Eq (matrixAction (matrixMul m n) p) (matrixAction m (matrixAction n p))) := by
  change (Omega.Eq (project (vectorMulLocal (matrixMul m n) (pointVector p)).1
    (vectorMulLocal (matrixMul m n) (pointVector p)).2) (_))
  rw [vector_matrix_composition_local]
  exact (project_normalization_local m (vectorMulLocal n (pointVector p))
    (vector_nonzero_special_linear_local n hn p)).symm
end Omega.AffineCeilingAndExtensions

namespace Omega.AffineCeilingAndExtensions
open F4
private theorem multiply_shuffle_local (a b c d : F4) :
    (Omega.Eq (fmul (fmul a b) (fmul c d)) (fmul (fmul a c) (fmul b d))) := by
  rw [mm_local,← mm_local b c d,
    mc_local b c,mm_local c b d,
    ← mm_local]

private theorem add_eight_cancel_local (u v w x y z : F4) :
    (Omega.Eq (fadd (fadd (fadd u v) (fadd w x)) (fadd (fadd u y) (fadd z x))) (fadd (fadd v y)
        (fadd w z))) := by
  rw [shuffle_local (fadd u v) (fadd w x) (fadd u y) (fadd z x),
    shuffle_local u v u y,shuffle_local w x z x,
    aa_local u,aa_local x,
    za_local,az_local]

theorem matrix_determinant_multiplicative_local (m n : Mat2) :
    (Omega.Eq (determinant (matrixMul m n)) (fmul (determinant m) (determinant n))) := by
  rcases m with ⟨a,b,c,d⟩
  rcases n with ⟨e,f,g,h⟩
  change (Omega.Eq (fadd
    (fmul (fadd (fmul a e) (fmul b g)) (fadd (fmul c f) (fmul d h)))
    (fmul (fadd (fmul a f) (fmul b h)) (fadd (fmul c e) (fmul d g)))) (fmul (fadd (fmul a d) (fmul
        b c)) (fadd (fmul e h) (fmul f g))))
  rw [add_mul_local,add_mul_local,ma_local,ma_local,
    ma_local,ma_local,
    multiply_shuffle_local a e c f,multiply_shuffle_local a e d h,
    multiply_shuffle_local b g c f,multiply_shuffle_local b g d h,
    multiply_shuffle_local a f c e,multiply_shuffle_local a f d g,
    multiply_shuffle_local b h c e,multiply_shuffle_local b h d g,
    mc_local f e,mc_local h e,
    mc_local h g,mc_local g f]
  rw [add_eight_cancel_local]
  rw [add_mul_local,ma_local,ma_local,
    ac_local (fmul (fmul b c) (fmul f g)) (fmul (fmul b c) (fmul e h))]
end Omega.AffineCeilingAndExtensions

namespace Omega.AffineCeilingAndExtensions
open F4
open ProjectivePoint
/-- Tables of five-point permutations; multiplication is function composition. -/
structure PermutationTable where
  p0Image : ProjectivePoint
  p1Image : ProjectivePoint
  pwImage : ProjectivePoint
  pw2Image : ProjectivePoint
  infinityImage : ProjectivePoint

noncomputable instance instDecidableEqPermutationTable : DecidableEq PermutationTable := fun s t =>
  @Omega.dite (Decidable ((Omega.Eq (s) (t)))) ((Omega.Eq (s.p0Image) (t.p0Image)))
    (instDecidableEqProjectivePoint s.p0Image t.p0Image)
    (fun h0 =>
      @Omega.dite (Decidable ((Omega.Eq (s) (t)))) ((Omega.Eq (s.p1Image) (t.p1Image)))
        (instDecidableEqProjectivePoint s.p1Image t.p1Image)
        (fun h1 =>
          @Omega.dite (Decidable ((Omega.Eq (s) (t)))) ((Omega.Eq (s.pwImage) (t.pwImage)))
            (instDecidableEqProjectivePoint s.pwImage t.pwImage)
            (fun hw =>
              @Omega.dite (Decidable ((Omega.Eq (s) (t)))) ((Omega.Eq (s.pw2Image) (t.pw2Image)))
                (instDecidableEqProjectivePoint s.pw2Image t.pw2Image)
                (fun hw2 =>
                  @Omega.dite (Decidable ((Omega.Eq (s) (t)))) ((Omega.Eq (s.infinityImage)
                      (t.infinityImage)))
                    (instDecidableEqProjectivePoint s.infinityImage t.infinityImage)
                    (fun hi => .isTrue
                      ((Eq.map₂ (fun a b =>
                        PermutationTable.mk a b s.pwImage s.pw2Image s.infinityImage) h0 h1).trans
                        ((Eq.map₂ (fun a b =>
                          PermutationTable.mk t.p0Image t.p1Image a b s.infinityImage) hw hw2).trans
                          (congrArg (PermutationTable.mk
                            t.p0Image t.p1Image t.pwImage t.pw2Image) hi))))
                    (fun h => .isFalse (fun he => h (congrArg PermutationTable.infinityImage he))))
                (fun h => .isFalse (fun he => h (congrArg PermutationTable.pw2Image he))))
            (fun h => .isFalse (fun he => h (congrArg PermutationTable.pwImage he))))
        (fun h => .isFalse (fun he => h (congrArg PermutationTable.p1Image he))))
    (fun h => .isFalse (fun he => h (congrArg PermutationTable.p0Image he)))

noncomputable def tableAction (t : PermutationTable) : ProjectivePoint → ProjectivePoint
  | .p0 => t.p0Image
  | .p1 => t.p1Image
  | .pw => t.pwImage
  | .pw2 => t.pw2Image
  | .infinity => t.infinityImage

theorem table_ext (s t : PermutationTable)
    (h : ∀ p, (Omega.Eq (tableAction s p) (tableAction t p))) : (Omega.Eq (s) (t)) := by
  rcases s with ⟨a,b,c,d,e⟩
  rcases t with ⟨a',b',c',d',e'⟩
  have h0 : (Omega.Eq (a) (a')) := h .p0
  have h1 : (Omega.Eq (b) (b')) := h .p1
  have h2 : (Omega.Eq (c) (c')) := h .pw
  have h3 : (Omega.Eq (d) (d')) := h .pw2
  have h4 : (Omega.Eq (e) (e')) := h .infinity
  cases h0; cases h1; cases h2; cases h3; cases h4
  rfl

noncomputable def matrixTable (m : Mat2) : PermutationTable :=
  ⟨matrixAction m .p0,matrixAction m .p1,matrixAction m .pw,
    matrixAction m .pw2,matrixAction m .infinity⟩

noncomputable def tableCode (t : PermutationTable) : Nat :=
  ((Omega.Nat.add ((Omega.Nat.mul (((Omega.Nat.add ((Omega.Nat.mul (((Omega.Nat.add
      ((Omega.Nat.mul (((Omega.Nat.add ((Omega.Nat.mul (pointCode t.p0Image) (5))) (pointCode
      t.p1Image)))) (5))) (pointCode t.pwImage)))) (5))) (pointCode t.pw2Image)))) (5)))
      (pointCode t.infinityImage)))

/-- Constructive insertion enumerates permutations independently of matrices. -/
noncomputable def insertEverywhere {A : Type} (a : A) : List A → List (List A)
  | Omega.List.nil => (Omega.List.cons ((Omega.List.cons (a) (Omega.List.nil))) (Omega.List.nil))
  | (Omega.List.cons (b) (rest)) =>
    (Omega.List.cons (((Omega.List.cons (a) ((Omega.List.cons (b) (rest)))))) ((insertEverywhere a
        rest).map (fun xs => Omega.List.cons b xs)))

noncomputable def permuteList {A : Type} : List A → List (List A)
  | Omega.List.nil => (Omega.List.cons (Omega.List.nil) (Omega.List.nil))
  | (Omega.List.cons (a) (rest)) => (permuteList rest).flatMap (insertEverywhere a)

noncomputable def projectivePoints : List ProjectivePoint := (Omega.List.cons (.p0)
    ((Omega.List.cons (.p1) ((Omega.List.cons (.pw) ((Omega.List.cons (.pw2) ((Omega.List.cons
    (.infinity) (Omega.List.nil))))))))))

noncomputable def tableOfList : List ProjectivePoint → PermutationTable
  | Omega.List.nil => ⟨.p0,.p0,.p0,.p0,.p0⟩
  | (Omega.List.cons (_) (Omega.List.nil)) => ⟨.p0,.p0,.p0,.p0,.p0⟩
  | (Omega.List.cons (_) ((Omega.List.cons (_) (Omega.List.nil)))) => ⟨.p0,.p0,.p0,.p0,.p0⟩
  | (Omega.List.cons (_) ((Omega.List.cons (_) ((Omega.List.cons (_) (Omega.List.nil)))))) =>
    ⟨.p0,.p0,.p0,.p0,.p0⟩
  | (Omega.List.cons (_) ((Omega.List.cons (_) ((Omega.List.cons (_) ((Omega.List.cons (_)
      (Omega.List.nil)))))))) =>
    ⟨.p0,.p0,.p0,.p0,.p0⟩
  | (Omega.List.cons (a) ((Omega.List.cons (b) ((Omega.List.cons (c) ((Omega.List.cons (d)
      ((Omega.List.cons (e) (_)))))))))) =>
    ⟨a,b,c,d,e⟩

/-- The standard inversion-number parity of a permutation. -/
noncomputable def smallerCount (a : ProjectivePoint) : List ProjectivePoint → Nat
  | Omega.List.nil => 0
  | (Omega.List.cons (b) (rest)) =>
    (Omega.Nat.add (((Omega.ite ((Omega.Nat.lt (pointCode b) (pointCode a))) (1) (0))))
        (smallerCount a rest))

noncomputable def inversions : List ProjectivePoint → Nat
  | Omega.List.nil => 0
  | (Omega.List.cons (a) (rest)) => (Omega.Nat.add (smallerCount a rest) (inversions rest))

noncomputable def alternatingFive : List PermutationTable :=
  ((permuteList projectivePoints).filter (fun xs => Omega.Decidable.decide ((Omega.Eq
      ((Omega.Nat.mod (inversions xs) (2))) (0))))).map tableOfList

noncomputable def specialLinearCodes : List Nat := specialLinearMatrices.map (fun m => tableCode
    (matrixTable m))
noncomputable def alternatingFiveCodes : List Nat := alternatingFive.map tableCode

theorem all_five_permutations_cardinality : (Omega.Eq ((permuteList projectivePoints).length)
    (120)) := rfl
theorem alternating_five_cardinality : (Omega.Eq (alternatingFive.length) (60)) := rfl

/-- A finite list-inclusion certificate, with a constructive membership interpretation. -/
noncomputable def containsCode (a : Nat) : List Nat → Bool
  | Omega.List.nil => Omega.Bool.false
  | (Omega.List.cons (b) (rest)) =>
    (Omega.ite ((Omega.Eq (a) (b))) (Omega.Bool.true) (containsCode a rest))

noncomputable def coveredCodes : List Nat → List Nat → Bool
  | Omega.List.nil, _ => Omega.Bool.true
  | (Omega.List.cons (a) (rest)), ys => (Omega.Bool.and (containsCode a ys) (coveredCodes rest ys))

theorem sl2_codes_in_alternating_five : (Omega.Eq (coveredCodes specialLinearCodes
    alternatingFiveCodes) (Omega.Bool.true)) := rfl
theorem alternating_five_codes_in_sl2 : (Omega.Eq (coveredCodes alternatingFiveCodes
    specialLinearCodes) (Omega.Bool.true)) := rfl

theorem andTruth (a b : Bool) (h : Omega.Eq (Omega.Bool.and a b) Omega.Bool.true) :
    Omega.And (Omega.Eq a Omega.Bool.true) (Omega.Eq b Omega.Bool.true) := by
  cases a <;> cases b <;>
    first | exact ⟨rfl,rfl⟩ | exact False.elim (Omega.Bool.ne_true_of_eq_false rfl h)

theorem containsCode_sound (a : Nat) (xs : List Nat) (h : (Omega.Eq (containsCode a xs)
    (Omega.Bool.true))) : (Omega.Membership.mem (xs) (a)) := by
  induction xs with
  | nil => exact False.elim (Omega.Bool.ne_true_of_eq_false rfl h)
  | cons b rest ih =>
    change (Omega.Eq (((Omega.ite ((Omega.Eq (a) (b))) (Omega.Bool.true) (containsCode a rest))))
        (Omega.Bool.true)) at h
    exact @Omega.dite _ (Omega.Eq a b) (Omega.Nat.decEq a b)
      (fun he => Omega.Eq.ndrec (motive := fun z => Omega.Membership.mem (List.cons b rest) z)
          (List.Mem.head rest) he.symm)
      (fun he => List.Mem.tail b (ih ((ite_eq_right he).symm.trans h)))

theorem coveredCodes_sound (xs ys : List Nat) (h : (Omega.Eq (coveredCodes xs ys)
    (Omega.Bool.true))) :
    ∀ a, (Omega.Membership.mem (xs) (a)) → (Omega.Membership.mem (ys) (a)) := by
  induction xs with
  | nil => intro _ hm; exact False.elim (List.not_mem_nil hm)
  | cons x rest ih =>
    have hpair := andTruth (containsCode x ys) (coveredCodes rest ys) h
    intro a hm
    cases hm with
    | head => exact containsCode_sound x ys hpair.1
    | tail _ hr => exact ih hpair.2 a hr

theorem map_member_preimage {A B : Type} (f : A → B) (xs : List A) (y : B)
    (h : (Omega.Membership.mem (xs.map f) (y))) : (Omega.Exists (fun x => (Omega.And
        ((Omega.Membership.mem (xs) (x))) ((Omega.Eq (f x) (y)))))) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil h)
  | cons a rest ih =>
    cases h with
    | head => exact ⟨a,.head rest,rfl⟩
    | tail _ hr =>
      obtain ⟨x,hx,he⟩ := ih hr
      exact ⟨x,.tail a hx,he⟩


private theorem canonical_succ_add (n m : Nat) :
    Omega.Eq (Omega.Nat.add (Omega.Nat.add n 1) m)
      (Omega.Nat.add (Omega.Nat.add n m) 1) := Nat.succ_add n m

theorem base_five_digit_unique (x y a b : Nat) (ha : (Omega.Nat.lt (a) (5))) (hb : (Omega.Nat.lt
    (b) (5)))
    (h : (Omega.Eq ((Omega.Nat.add ((Omega.Nat.mul (x) (5))) (a))) ((Omega.Nat.add ((Omega.Nat.mul
        (y) (5))) (b))))) : (Omega.And ((Omega.Eq (x) (y))) ((Omega.Eq (a) (b)))) := by
  have cannot (u v c d : Nat) (hc : (Omega.Nat.lt (c) (5))) (he : (Omega.Eq ((Omega.Nat.add
      ((Omega.Nat.mul (u) (5))) (c))) ((Omega.Nat.add ((Omega.Nat.mul (v) (5))) (d)))))
      (huv : (Omega.Nat.lt (u) (v))) : False := by
    have hfirst : Omega.Nat.lt (Omega.Nat.add (Omega.Nat.mul u 5) c)
        (Omega.Nat.add (Omega.Nat.mul u 5) 5) := Nat.add_lt_add_left hc _
    have hmiddle : Omega.Nat.le (Omega.Nat.mul (Omega.Nat.add u 1) 5)
        (Omega.Nat.mul v 5) := Nat.mul_le_mul_right 5 huv
    have hlast : Omega.Nat.le (Omega.Nat.mul v 5) (Omega.Nat.add (Omega.Nat.mul v 5) d) :=
      Nat.le_add_right _ _
    have lt : Omega.Nat.lt (Omega.Nat.add (Omega.Nat.mul u 5) c)
        (Omega.Nat.add (Omega.Nat.mul v 5) d) :=
      Nat.lt_of_lt_of_le (Omega.Eq.ndrec hfirst (Nat.succ_mul u 5).symm)
        (Nat.le_trans hmiddle hlast)
    rw [he] at lt
    exact Nat.lt_irrefl _ lt
  have he : (Omega.Eq (x) (y)) := Nat.le_antisymm
    (Nat.le_of_not_gt (fun hyx => cannot y x b a hb h.symm hyx))
    (Nat.le_of_not_gt (fun hxy => cannot x y a b ha h hxy))
  refine ⟨he, ?_⟩
  rw [he] at h
  have cancel (u v k : Nat) (he : (Omega.Eq ((Omega.Nat.add (k) (u))) ((Omega.Nat.add (k) (v)))))
      : (Omega.Eq (u) (v)) := by
    induction k with
    | zero => exact (Nat.zero_add u).symm.trans (he.trans (Nat.zero_add v))
    | succ k ih =>
      rw [canonical_succ_add,canonical_succ_add] at he
      exact ih (Nat.succ.inj he)
  exact cancel a b ((Omega.Nat.mul (y) (5))) h

theorem tableCode_injective (s t : PermutationTable) (h : (Omega.Eq (tableCode s) (tableCode t)))
    : (Omega.Eq (s) (t)) := by
  rcases s with ⟨a,b,c,d,e⟩
  rcases t with ⟨a',b',c',d',e'⟩
  have bound (p : ProjectivePoint) : (Omega.Nat.lt (pointCode p) (5)) := by
    cases p <;> exact Omega.of_decide_eq_true rfl
  have he := base_five_digit_unique _ _ _ _ (bound e) (bound e') h
  have hd := base_five_digit_unique _ _ _ _ (bound d) (bound d') he.1
  have hc := base_five_digit_unique _ _ _ _ (bound c) (bound c') hd.1
  have hb := base_five_digit_unique _ _ _ _ (bound b) (bound b') hc.1
  have hae : (Omega.Eq (a) (a')) := pointCode_injective _ _ hb.1
  have hbe := pointCode_injective _ _ hb.2
  have hce := pointCode_injective _ _ hc.2
  have hde := pointCode_injective _ _ hd.2
  have hee := pointCode_injective _ _ he.2
  cases hae; cases hbe; cases hce; cases hde; cases hee
  rfl

theorem matrixAction_table (m : Mat2) (p : ProjectivePoint) :
    (Omega.Eq (tableAction (matrixTable m) p) (matrixAction m p)) := by cases p <;> rfl

/-- Every determinant-one matrix induces an independently enumerated even permutation. -/
theorem sl2_action_in_alternating_five (m : Mat2) (hdet : (Omega.Eq (determinant m) (one))) :
    (Omega.Membership.mem (alternatingFive) (matrixTable m)) := by
  have hm := map_member (fun m => tableCode (matrixTable m))
    (every_special_linear_matrix m hdet)
  have hin := coveredCodes_sound specialLinearCodes alternatingFiveCodes
    sl2_codes_in_alternating_five _ hm
  obtain ⟨t,ht,he⟩ := map_member_preimage tableCode alternatingFive _ hin
  exact (Omega.Eq.ndrec (motive := fun z => Omega.Membership.mem alternatingFive z) ht
      (tableCode_injective t (matrixTable m) he))

theorem special_linear_member_determinant (m : Mat2) (h : (Omega.Membership.mem
    (specialLinearMatrices) (m))) :
    (Omega.Eq (determinant m) (one)) := by
  have fact {A : Type} (pred : A → Bool) (xs : List A) (a : A)
      (h : (Omega.Membership.mem (xs.filter pred) (a))) : (Omega.Eq (pred a) (Omega.Bool.true)) :=
          by
    induction xs with
    | nil => exact False.elim (List.not_mem_nil h)
    | cons x rest ih =>
      change (Omega.Membership.mem (((Omega.cond (pred x) ((Omega.List.cons (x) (rest.filter pred)
          )) (rest.filter pred)))) (a)) at h
      cases hx : pred x
      next =>
        rw [hx] at h
        exact ih h
      next =>
        rw [hx] at h
        cases h with
        | head => exact hx
        | tail _ hr => exact ih hr
  exact of_decide_eq_true (fact _ matrices m h)

/-- Every even permutation of five points is realized by a determinant-one matrix. -/
theorem alternating_five_realized_by_sl2 (t : PermutationTable) (ht : (Omega.Membership.mem
    (alternatingFive) (t))) :
    (Omega.Exists (fun (m : Mat2) => (Omega.And ((Omega.Eq (determinant m) (one))) ((Omega.Eq
        (matrixTable m) (t)))))) := by
  have hm := map_member tableCode ht
  have hin := coveredCodes_sound alternatingFiveCodes specialLinearCodes
    alternating_five_codes_in_sl2 _ hm
  obtain ⟨m,hm,he⟩ := map_member_preimage (fun m => tableCode (matrixTable m))
    specialLinearMatrices _ hin
  exact ⟨m,special_linear_member_determinant m hm,tableCode_injective _ _ he⟩

/-- Explicit inverse-carrier presentation of SL₂(F₄) ≅ A₅, with pointwise action. -/
theorem special_linear_alternating_five_correspondence :
    (Omega.And ((∀ m, (Omega.Eq (determinant m) (one)) → (Omega.Membership.mem (alternatingFive)
        (matrixTable m)))) ((Omega.And ((∀ t, (Omega.Membership.mem (alternatingFive) (t)) →
        (Omega.Exists (fun m => (Omega.And ((Omega.Eq (determinant m) (one))) ((Omega.Eq
        (matrixTable m) (t)))))))) ((∀ m n, (Omega.Eq (determinant m) (one)) → (Omega.Eq
        (determinant n) (one)) →
      (Omega.Eq (matrixTable m) (matrixTable n)) → (Omega.Eq (m) (n))))))) := by
  refine ⟨sl2_action_in_alternating_five,alternating_five_realized_by_sl2,?_⟩
  intro m n hm hn he
  apply special_linear_action_faithful m n hm hn
  intro p
  exact (matrixAction_table m p).symm.trans
    ((congrArg (fun t => tableAction t p) he).trans (matrixAction_table n p))

/-- Composition on the independent five-point permutation representation. -/
noncomputable def tableCompose (s t : PermutationTable) : PermutationTable :=
  ⟨tableAction s t.p0Image,tableAction s t.p1Image,tableAction s t.pwImage,
    tableAction s t.pw2Image,tableAction s t.infinityImage⟩

noncomputable def allChecks {A : Type} (p : A → Bool) : List A → Bool
  | Omega.List.nil => Omega.Bool.true
  | (Omega.List.cons (a) (rest)) => (Omega.Bool.and (p a) (allChecks p rest))


theorem allChecks_sound {A : Type} (p : A → Bool) (xs : List A)
    (h : (Omega.Eq (allChecks p xs) (Omega.Bool.true))) (a : A) (ha : (Omega.Membership.mem (xs)
        (a))) : (Omega.Eq (p a) (Omega.Bool.true)) := by
  induction xs with
  | nil => exact False.elim (List.not_mem_nil ha)
  | cons b rest ih =>
    have pair := andTruth (p b) (allChecks p rest) h
    cases ha with
    | head => exact pair.1
    | tail _ ha => exact ih pair.2 ha

theorem special_linear_product_and_action (m n : Mat2)
    (hm : (Omega.Eq (determinant m) (one))) (hn : (Omega.Eq (determinant n) (one))) :
    (Omega.And ((Omega.Eq (determinant (matrixMul m n)) (one))) ((Omega.Eq (matrixTable (matrixMul
        m n)) (tableCompose (matrixTable m) (matrixTable n))))) := by
  have hd : (Omega.Eq (determinant (matrixMul m n)) (one)) := by
    rw [matrix_determinant_multiplicative_local,hm,hn]
    rfl
  refine ⟨hd, ?_⟩
  have he (p : ProjectivePoint) := projective_matrix_composition_local m n hn p
  have ht : ∀ p, (Omega.Eq (tableAction (matrixTable (matrixMul m n)) p) (tableAction
      (tableCompose (matrixTable m) (matrixTable n)) p)) := by
    intro p
    exact (matrixAction_table _ p).trans ((he p).trans
      ((matrixAction_table m (matrixAction n p)).symm.trans
        ((congrArg (tableAction (matrixTable m)) (matrixAction_table n p).symm).trans
          (by cases p <;> rfl))))
  exact table_ext _ _ ht

theorem special_linear_action_composition (m n : Mat2)
    (hm : (Omega.Eq (determinant m) (one))) (hn : (Omega.Eq (determinant n) (one))) (p :
        ProjectivePoint) :
    (Omega.Eq (matrixAction (matrixMul m n) p) (matrixAction m (matrixAction n p))) := by
  have h := (special_linear_product_and_action m n hm hn).2
  have composeAction (s t : PermutationTable) (p : ProjectivePoint) :
      (Omega.Eq (tableAction (tableCompose s t) p) (tableAction s (tableAction t p))) := by
    cases p <;> rfl
  exact (matrixAction_table (matrixMul m n) p).symm.trans
    ((congrArg (fun t => tableAction t p) h).trans
      ((composeAction _ _ p).trans
        ((matrixAction_table m (tableAction (matrixTable n) p)).trans
          (congrArg (matrixAction m) (matrixAction_table n p)))))

/-- No two entries of the independently enumerated A₅ list represent the same permutation. -/
theorem alternating_five_codes_nodup : alternatingFiveCodes.Nodup := by
  exact Omega.of_decide_eq_true rfl

noncomputable def tableImages (t : PermutationTable) : List ProjectivePoint :=
  (Omega.List.cons (t.p0Image) ((Omega.List.cons (t.p1Image) ((Omega.List.cons (t.pwImage)
      ((Omega.List.cons (t.pw2Image) ((Omega.List.cons (t.infinityImage) (Omega.List.nil))))))))))

noncomputable def distinctPoints : List ProjectivePoint → Bool
  | Omega.List.nil => Omega.Bool.true
  | (Omega.List.cons (a) (rest)) =>
    (Omega.Bool.and (((Omega.Bool.not (rest.any (fun b => Omega.Decidable.decide ((Omega.Eq (a)
        (b)))))))) (distinctPoints rest))

noncomputable def isAlternatingTable (t : PermutationTable) : Bool :=
  (Omega.Bool.and (distinctPoints (tableImages t)) (Omega.Decidable.decide ((Omega.Eq
      ((Omega.Nat.mod (inversions (tableImages t)) (2))) (0)))))

noncomputable def allPointTables : List PermutationTable := projectivePoints.flatMap fun a =>
  projectivePoints.flatMap fun b => projectivePoints.flatMap fun c =>
    projectivePoints.flatMap fun d => projectivePoints.map fun e => ⟨a,b,c,d,e⟩

theorem every_projective_point (p : ProjectivePoint) : (Omega.Membership.mem (projectivePoints)
    (p)) := by
  cases p with
  | p0 => exact .head _
  | p1 => exact .tail _ (.head _)
  | pw => exact .tail _ (.tail _ (.head _))
  | pw2 => exact .tail _ (.tail _ (.tail _ (.head _)))
  | infinity => exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

theorem every_point_table (t : PermutationTable) : (Omega.Membership.mem (allPointTables) (t)) :=
  flat_member _ (every_projective_point t.p0Image)
    (flat_member _ (every_projective_point t.p1Image)
      (flat_member _ (every_projective_point t.pwImage)
        (flat_member _ (every_projective_point t.pw2Image)
          (map_member (fun e =>
            PermutationTable.mk t.p0Image t.p1Image t.pwImage t.pw2Image e)
              (every_projective_point t.infinityImage)))))

theorem alternating_five_entries_valid : (Omega.Eq (allChecks isAlternatingTable alternatingFive)
    (Omega.Bool.true)) := rfl

theorem alternating_five_exhaustive_certificate :
    (Omega.Eq (allChecks (fun t => (Omega.ite (isAlternatingTable t) (containsCode (tableCode t)
        alternatingFiveCodes) (Omega.Bool.true)))
      allPointTables) (Omega.Bool.true)) := rfl

/-- A₅ is exactly all bijective five-point tables having even inversion parity. -/
theorem alternating_five_exact (t : PermutationTable) :
    (Omega.Iff ((Omega.Membership.mem (alternatingFive) (t))) ((Omega.Eq (isAlternatingTable t)
        (Omega.Bool.true)))) := by
  constructor
  next =>
    exact allChecks_sound _ _ alternating_five_entries_valid t
  next =>
    intro ht
    have hc := allChecks_sound _ _ alternating_five_exhaustive_certificate t (every_point_table t)
    change (Omega.Eq (((Omega.ite (isAlternatingTable t) (containsCode (tableCode t)
        alternatingFiveCodes) (Omega.Bool.true)))) (Omega.Bool.true)) at hc
    rw [ht] at hc
    obtain ⟨s,hs,he⟩ := map_member_preimage tableCode alternatingFive (tableCode t)
      (containsCode_sound _ _ hc)
    exact (Omega.Eq.ndrec (motive := fun z => Omega.Membership.mem alternatingFive z) hs
        (tableCode_injective s t he))

/-- Constructive inverse lookup on the five named points. -/
noncomputable def inversePoint (t : PermutationTable) (p : ProjectivePoint) : ProjectivePoint :=
  (Omega.ite ((Omega.Eq (t.p0Image) (p))) (.p0) ((Omega.ite ((Omega.Eq (t.p1Image) (p))) (.p1)
      ((Omega.ite ((Omega.Eq (t.pwImage) (p))) (.pw) ((Omega.ite ((Omega.Eq (t.pw2Image) (p)))
      (.pw2) (.infinity))))))))

noncomputable def inverseTable (t : PermutationTable) : PermutationTable :=
  ⟨inversePoint t .p0,inversePoint t .p1,inversePoint t .pw,
    inversePoint t .pw2,inversePoint t .infinity⟩

noncomputable def tableInverseCheck (t : PermutationTable) : Bool :=
  (Omega.Bool.and (isAlternatingTable (inverseTable t)) (allChecks (fun p =>
    (Omega.Bool.and (Omega.Decidable.decide ((Omega.Eq (tableAction (inverseTable t) (tableAction
        t p)) (p)))) (Omega.Decidable.decide ((Omega.Eq (tableAction t (tableAction (inverseTable
        t) p)) (p)))))) projectivePoints))

theorem alternating_inverse_certificate : (Omega.Eq (allChecks tableInverseCheck alternatingFive)
    (Omega.Bool.true)) := rfl


/-- Every even table is an actual permutation, with an explicitly even inverse. -/
theorem alternating_table_inverse (t : PermutationTable) (ht : (Omega.Membership.mem
    (alternatingFive) (t))) :
    (Omega.And ((Omega.Membership.mem (alternatingFive) (inverseTable t))) (∀ p,
      (Omega.And ((Omega.Eq (tableAction (inverseTable t) (tableAction t p)) (p))) ((Omega.Eq
          (tableAction t (tableAction (inverseTable t) p)) (p)))))) := by
  have hc := allChecks_sound _ _ alternating_inverse_certificate t ht
  have pair := andTruth _ _ hc
  refine ⟨(alternating_five_exact _).mpr pair.1, ?_⟩
  intro p
  have hp := andTruth _ _ (allChecks_sound
    (fun p => (Omega.Bool.and (Omega.Decidable.decide ((Omega.Eq (tableAction (inverseTable t)
        (tableAction t p)) (p)))) (Omega.Decidable.decide ((Omega.Eq (tableAction t (tableAction
        (inverseTable t) p)) (p))))))
    projectivePoints pair.2 p (every_projective_point p))
  exact ⟨of_decide_eq_true hp.1,of_decide_eq_true hp.2⟩

theorem alternating_table_product (s t : PermutationTable)
    (hs : (Omega.Membership.mem (alternatingFive) (s))) (ht : (Omega.Membership.mem
        (alternatingFive) (t))) :
    (Omega.Membership.mem (alternatingFive) (tableCompose s t)) := by
  obtain ⟨m,hm,he⟩ := alternating_five_realized_by_sl2 s hs
  obtain ⟨n,hn,hf⟩ := alternating_five_realized_by_sl2 t ht
  have hp := special_linear_product_and_action m n hm hn
  have hvalid := sl2_action_in_alternating_five (matrixMul m n) hp.1
  rw [hp.2,he,hf] at hvalid
  exact hvalid

/-- A BFS certificate of short generator words; every word is checked in Lean. -/
noncomputable def alternatingGeneratorWords : List GateWord := (Omega.List.cons (.identity)
    ((Omega.List.cons ((.product .identity .d)) ((Omega.List.cons ((.product .identity .g))
    ((Omega.List.cons ((.product .identity (.inverse .d))) ((Omega.List.cons ((.product .identity
    (.inverse .g))) ((Omega.List.cons ((.product (.product .identity .d) .g)) ((Omega.List.cons
    ((.product (.product .identity .d) (.inverse .g))) ((Omega.List.cons ((.product (.product
    .identity .g) .d)) ((Omega.List.cons ((.product (.product .identity .g) (.inverse .d)))
    ((Omega.List.cons ((.product (.product .identity (.inverse .d)) .g)) ((Omega.List.cons
    ((.product (.product .identity (.inverse .d)) (.inverse .g))) ((Omega.List.cons ((.product
    (.product .identity (.inverse .g)) .d)) ((Omega.List.cons ((.product (.product .identity
    (.inverse .g)) (.inverse .d))) ((Omega.List.cons ((.product (.product (.product .identity .d)
    .g) .d)) ((Omega.List.cons ((.product (.product (.product .identity .d) .g) (.inverse .d)))
    ((Omega.List.cons ((.product (.product (.product .identity .d) (.inverse .g)) .d))
    ((Omega.List.cons ((.product (.product (.product .identity .d) (.inverse .g)) (.inverse .d)))
    ((Omega.List.cons ((.product (.product (.product .identity .g) .d) .g)) ((Omega.List.cons
    ((.product (.product (.product .identity .g) .d) (.inverse .g))) ((Omega.List.cons ((.product
    (.product (.product .identity .g) (.inverse .d)) .g)) ((Omega.List.cons ((.product (.product
    (.product .identity .g) (.inverse .d)) (.inverse .g))) ((Omega.List.cons ((.product (.product
    (.product .identity (.inverse .d)) .g) .d)) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .d)) .g) (.inverse .d))) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .d)) (.inverse .g)) .d)) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .d)) (.inverse .g)) (.inverse .d))) ((Omega.List.cons ((.product (.product
    (.product .identity (.inverse .g)) .d) .g)) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .g)) .d) (.inverse .g))) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .g)) (.inverse .d)) .g)) ((Omega.List.cons ((.product (.product (.product
    .identity (.inverse .g)) (.inverse .d)) (.inverse .g))) ((Omega.List.cons ((.product (.product
    (.product (.product .identity .d) .g) .d) .g)) ((Omega.List.cons ((.product (.product
    (.product (.product .identity .d) .g) .d) (.inverse .g))) ((Omega.List.cons ((.product
    (.product (.product (.product .identity .d) .g) (.inverse .d)) .g)) ((Omega.List.cons
    ((.product (.product (.product (.product .identity .d) .g) (.inverse .d)) (.inverse .g)))
    ((Omega.List.cons ((.product (.product (.product (.product .identity .d) (.inverse .g)) .d)
    .g)) ((Omega.List.cons ((.product (.product (.product (.product .identity .d) (.inverse .g))
    .d) (.inverse .g))) ((Omega.List.cons ((.product (.product (.product (.product .identity .d)
    (.inverse .g)) (.inverse .d)) .g)) ((Omega.List.cons ((.product (.product (.product (.product
    .identity .d) (.inverse .g)) (.inverse .d)) (.inverse .g))) ((Omega.List.cons ((.product
    (.product (.product (.product .identity .g) .d) .g) .d)) ((Omega.List.cons ((.product
    (.product (.product (.product .identity .g) .d) (.inverse .g)) .d)) ((Omega.List.cons
    ((.product (.product (.product (.product .identity .g) .d) (.inverse .g)) (.inverse .d)))
    ((Omega.List.cons ((.product (.product (.product (.product .identity .g) (.inverse .d)) .g)
    .d)) ((Omega.List.cons ((.product (.product (.product (.product .identity .g) (.inverse .d))
    .g) (.inverse .d))) ((Omega.List.cons ((.product (.product (.product (.product .identity .g)
    (.inverse .d)) (.inverse .g)) .d)) ((Omega.List.cons ((.product (.product (.product (.product
    .identity (.inverse .d)) .g) .d) .g)) ((Omega.List.cons ((.product (.product (.product
    (.product .identity (.inverse .d)) .g) .d) (.inverse .g))) ((Omega.List.cons ((.product
    (.product (.product (.product .identity (.inverse .d)) .g) (.inverse .d)) .g))
    ((Omega.List.cons ((.product (.product (.product (.product .identity (.inverse .d)) (.inverse
    .g)) .d) .g)) ((Omega.List.cons ((.product (.product (.product (.product .identity (.inverse
    .d)) (.inverse .g)) (.inverse .d)) .g)) ((Omega.List.cons ((.product (.product (.product
    (.product .identity (.inverse .d)) (.inverse .g)) (.inverse .d)) (.inverse .g)))
    ((Omega.List.cons ((.product (.product (.product (.product .identity (.inverse .g)) .d) .g)
    (.inverse .d))) ((Omega.List.cons ((.product (.product (.product (.product .identity (.inverse
    .g)) .d) (.inverse .g)) .d)) ((Omega.List.cons ((.product (.product (.product (.product
    .identity (.inverse .g)) (.inverse .d)) .g) .d)) ((Omega.List.cons ((.product (.product
    (.product (.product .identity (.inverse .g)) (.inverse .d)) (.inverse .g)) (.inverse .d)))
    ((Omega.List.cons ((.product (.product (.product (.product (.product .identity .d) .g) .d) .g)
    .d)) ((Omega.List.cons ((.product (.product (.product (.product (.product .identity .d) .g)
    (.inverse .d)) (.inverse .g)) .d)) ((Omega.List.cons ((.product (.product (.product (.product
    (.product .identity .d) (.inverse .g)) .d) (.inverse .g)) .d)) ((Omega.List.cons ((.product
    (.product (.product (.product (.product .identity .d) (.inverse .g)) (.inverse .d)) .g) .d))
    ((Omega.List.cons ((.product (.product (.product (.product (.product .identity .g) .d)
    (.inverse .g)) (.inverse .d)) .g)) ((Omega.List.cons ((.product (.product (.product (.product
    (.product .identity .g) (.inverse .d)) (.inverse .g)) .d) .g)) ((Omega.List.cons ((.product
    (.product (.product (.product (.product (.product .identity .d) .g) (.inverse .d)) (.inverse
    .g)) .d) .g)) (Omega.List.nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
    )))))))))))))))))))))))))))))))))))))))))))))))))))))))

noncomputable def wordTable (w : GateWord) : PermutationTable :=
  ⟨wordAction w .p0,wordAction w .p1,wordAction w .pw,
    wordAction w .pw2,wordAction w .infinity⟩

noncomputable def generatedTableCodes : List Nat := alternatingGeneratorWords.map (fun w =>
    tableCode (wordTable w))

theorem alternating_generator_list_cardinality : (Omega.Eq (alternatingGeneratorWords.length) (60)
    ) := rfl

theorem alternating_generators_cover_certificate :
    (Omega.Eq (coveredCodes alternatingFiveCodes generatedTableCodes) (Omega.Bool.true)) := rfl

/-- The two projective generators generate all of A₅, not just a nonsolvable subgroup. -/
theorem alternating_generators_cover (t : PermutationTable) (ht : (Omega.Membership.mem
    (alternatingFive) (t))) :
    (Omega.Exists (fun (w : GateWord) => ∀ p, (Omega.Eq (wordAction w p) (tableAction t p)))) := by
  have hin := coveredCodes_sound _ _ alternating_generators_cover_certificate _
    (map_member tableCode ht)
  obtain ⟨w,_hw,he⟩ := map_member_preimage (fun w => tableCode (wordTable w))
    alternatingGeneratorWords _ hin
  have heq := tableCode_injective (wordTable w) t he
  refine ⟨w, ?_⟩
  intro p
  have h := congrArg (fun tab => tableAction tab p) heq
  cases p <;> exact h

noncomputable def generalLinearMatrices : List Mat2 := matrices.filter (fun m =>
    Omega.Decidable.decide ((Omega.Ne (determinant m) (zero))))
theorem general_linear_cardinality : (Omega.Eq (generalLinearMatrices.length) (180)) := rfl

theorem special_linear_inverse_exists (m : Mat2) (hm : (Omega.Eq (determinant m) (one))) :
    (Omega.Exists (fun (n : Mat2) => (Omega.And ((Omega.Eq (determinant n) (one))) ((Omega.And
        ((Omega.Eq (matrixMul m n) (identityMatrix))) ((Omega.Eq (matrixMul n m) (identityMatrix))
        )))))) := by
  have ht := sl2_action_in_alternating_five m hm
  have inv := alternating_table_inverse (matrixTable m) ht
  obtain ⟨n,hn,he⟩ := alternating_five_realized_by_sl2 _ inv.1
  refine ⟨n,hn,?_,?_⟩
  next =>
    apply special_linear_action_faithful _ _
      (special_linear_product_and_action m n hm hn).1 rfl
    intro p
    rw [special_linear_action_composition m n hm hn,identity_matrix_action]
    have hv := (inv.2 p).2
    rw [← he,matrixAction_table,matrixAction_table] at hv
    exact hv
  next =>
    apply special_linear_action_faithful _ _
      (special_linear_product_and_action n m hn hm).1 rfl
    intro p
    rw [special_linear_action_composition n m hn hm,identity_matrix_action]
    have hv := (inv.2 p).1
    rw [← he,matrixAction_table,matrixAction_table] at hv
    exact hv

/-- Normalization uses only the original diagonal gates: D²E and DE². -/
theorem normalized_diagonals_generated :
    (Omega.And ((Omega.Eq (matrixMul (matrixMul D D) E) (specialD))) ((Omega.Eq (matrixMul D
        (matrixMul E E)) (specialE)))) :=
  ⟨rfl,rfl⟩

/-- Every determinant-one matrix is the exact matrix of a word in the normalized gates. -/
theorem normalized_generators_cover_sl2 (m : Mat2) (hm : (Omega.Eq (determinant m) (one))) :
    (Omega.Exists (fun (w : GateWord) => (Omega.Eq (gateListMatrix (wordGates w)) (m)))) := by
  obtain ⟨w,hw⟩ := alternating_generators_cover (matrixTable m)
    (sl2_action_in_alternating_five m hm)
  refine ⟨w, ?_⟩
  apply special_linear_action_faithful _ _ (gateList_determinant_one _) hm
  intro p
  exact (gateList_matrix_action _ p).trans
    (((wordGates_action w p).1).trans ((hw p).trans (matrixAction_table m p)))

end Omega.AffineCeilingAndExtensions
