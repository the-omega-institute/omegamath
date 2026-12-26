/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Basic

/-!
Omega original.

One negation on all three-by-three matrices over the field with four elements, and two words
in composition and this negation. On a projection, a matrix equal to its square, the negation
is `1 - X`. On every other matrix its value is prescribed separately: the matrix itself.

The words are meant for linear subspaces, each represented by the image of one chosen
projection. When the middle word `N(P) Q P Q` is a projection, one word is the projection onto
the intersection of the two images and the other is a projection onto their sum. The negation
does not commute with translations, so nothing is said about affine subspaces.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

namespace M3

/-- The negation: `1 - X` on projections, and `X` on every other matrix. -/
def neg (X : M3) : M3 := Bool.rec X (one.add X) (beq (X.mul X) X)

/-- The negation of a projection is its complement `1 - X`. -/
theorem neg_of_idempotent {X : M3} (h : Eq (X.mul X) X) : Eq X.neg (one.add X) :=
  congrArg (fun t => Bool.rec (motive := fun _ => M3) X (one.add X) t)
    ((beq_eq_true_iff _ _).mpr h)

/-- The negation leaves a matrix that is not a projection unchanged. -/
theorem neg_of_not_idempotent {X : M3} (h : Not (Eq (X.mul X) X)) : Eq X.neg X :=
  Bool.rec (motive := fun t => Eq (beq (X.mul X) X) t →
      Eq (Bool.rec (motive := fun _ => M3) X (one.add X) t) X)
    (fun _ => rfl) (fun e => False.elim (h ((beq_eq_true_iff _ _).mp e)))
    (beq (X.mul X) X) rfl

/-- The complement of a projection acts by subtracting the value of the projection. -/
theorem neg_act {X : M3} (h : Eq (X.mul X) X) (v : V3) : Eq (X.neg.act v) (v.add (X.act v)) :=
  (congrArg (fun Y => act Y v) (neg_of_idempotent h)).trans
    ((add_act _ _ v).trans (congrArg (fun t => V3.add t (X.act v)) (one_act v)))

/-- A projection fixes its values. -/
theorem act_act {X : M3} (h : Eq (X.mul X) X) (v : V3) : Eq (X.act (X.act v)) (X.act v) :=
  (mul_act X X v).symm.trans (congrArg (fun Y => act Y v) h)

/-- A matrix that fixes its values is a projection. -/
theorem idempotent_of_act {X : M3} (h : ∀ v, Eq (X.act (X.act v)) (X.act v)) : Eq (X.mul X) X :=
  ext_act (fun v => (mul_act X X v).trans (h v))

/-- The complement of a projection sends the values of the projection to zero. -/
theorem neg_act_act {X : M3} (h : Eq (X.mul X) X) (v : V3) : Eq (X.neg.act (X.act v)) .zero :=
  (neg_act h _).trans ((congrArg (V3.add (X.act v)) (act_act h v)).trans (V3.add_self _))

/-- A projection sends the values of its complement to zero. -/
theorem act_neg_act {X : M3} (h : Eq (X.mul X) X) (v : V3) : Eq (X.act (X.neg.act v)) .zero :=
  (congrArg X.act (neg_act h v)).trans ((act_add _ _ _).trans
    ((congrArg (V3.add (X.act v)) (act_act h v)).trans (V3.add_self _)))

/-- The complement of a projection is a projection. -/
theorem neg_idempotent {X : M3} (h : Eq (X.mul X) X) : Eq (X.neg.mul X.neg) X.neg :=
  idempotent_of_act (fun v => (neg_act h _).trans
    ((congrArg (V3.add (X.neg.act v)) (act_neg_act h v)).trans (V3.add_zero _)))

/-- The negation is an involution on all matrices. -/
theorem neg_neg (X : M3) : Eq X.neg.neg X :=
  Or.elim (em (X.mul X) X)
    (fun h => (neg_of_idempotent (neg_idempotent h)).trans
      ((congrArg (add one) (neg_of_idempotent h)).trans (add_self_add one X)))
    (fun h => (congrArg neg (neg_of_not_idempotent h)).trans (neg_of_not_idempotent h))

private theorem conj_mul {g h : M3} (hg : Eq (h.mul g) one) (X Y : M3) :
    Eq (((g.mul X).mul h).mul ((g.mul Y).mul h)) ((g.mul (X.mul Y)).mul h) :=
  ext_act (fun v => (mul_act _ _ v).trans ((mul_act _ _ _).trans ((mul_act _ _ _).trans
    ((congrArg (fun t => g.act (X.act (h.act t))) ((mul_act _ _ v).trans (mul_act _ _ _))).trans
      ((congrArg (fun t => g.act (X.act t)) ((mul_act h g _).symm.trans
        ((congrArg (fun Z => act Z _) hg).trans (one_act _)))).trans
        ((mul_act _ _ v).trans ((mul_act _ _ _).trans
          (congrArg g.act (mul_act _ _ _)))).symm)))))

private theorem conj_back {g h : M3} (hg : Eq (h.mul g) one) (X : M3) :
    Eq ((h.mul ((g.mul X).mul h)).mul g) X :=
  have back (v : V3) : Eq (h.act (g.act v)) v :=
    (mul_act h g v).symm.trans ((congrArg (fun Z => act Z v) hg).trans (one_act v))
  ext_act (fun v => (mul_act _ _ v).trans ((mul_act _ _ _).trans
    ((congrArg h.act ((mul_act _ _ _).trans (mul_act _ _ _))).trans
      ((back _).trans (congrArg X.act (back v))))))

/-- The negation commutes with every change of coordinates. -/
theorem neg_conj {g h : M3} (gh : Eq (g.mul h) one) (hg : Eq (h.mul g) one) (X : M3) :
    Eq ((g.mul X).mul h).neg ((g.mul X.neg).mul h) :=
  Or.elim (em (X.mul X) X)
    (fun hX =>
      have hY : Eq (((g.mul X).mul h).mul ((g.mul X).mul h)) ((g.mul X).mul h) :=
        (conj_mul hg X X).trans (congrArg (fun Z => (g.mul Z).mul h) hX)
      (neg_of_idempotent hY).trans
        (((congrArg (fun Z => mul (mul g Z) h) (neg_of_idempotent hX)).trans
          ((congrArg (fun Z => mul Z h) (mul_add g one X)).trans ((add_mul _ _ h).trans
            (congrArg (fun Z => add Z ((g.mul X).mul h))
              ((congrArg (fun Z => mul Z h) (mul_one g)).trans gh))))).symm))
    (fun hX =>
      have hY : Not (Eq (((g.mul X).mul h).mul ((g.mul X).mul h)) ((g.mul X).mul h)) := fun e =>
        hX ((conj_back hg (X.mul X)).symm.trans
          ((congrArg (fun Z => (h.mul Z).mul g) ((conj_mul hg X X).symm.trans e)).trans
            (conj_back hg X)))
      (neg_of_not_idempotent hY).trans
        (congrArg (fun Z => (g.mul Z).mul h) (neg_of_not_idempotent hX).symm))

/-- The negation commutes with transposition. -/
theorem neg_transpose (X : M3) : Eq X.transpose.neg X.neg.transpose :=
  Or.elim (em (X.mul X) X)
    (fun h => (neg_of_idempotent ((transpose_mul X X).symm.trans (congrArg transpose h))).trans
      (congrArg transpose (neg_of_idempotent h)).symm)
    (fun h => (neg_of_not_idempotent (fun e =>
        h (congrArg transpose ((transpose_mul X X).trans e)))).trans
      (congrArg transpose (neg_of_not_idempotent h)).symm)

/-- The word `N(P) Q P Q`, whose value decides both cases of the outer negation. -/
def middle (P Q : M3) : M3 := ((P.neg.mul Q).mul P).mul Q

/-- The word `Q P Q N(W)` with `W = N(P) Q P Q`. -/
def meet (P Q : M3) : M3 := ((Q.mul P).mul Q).mul (middle P Q).neg

/-- The word `N(N(W) N(P) N(Q) N(P))` with `W = N(P) Q P Q`. -/
def join (P Q : M3) : M3 := ((((middle P Q).neg.mul P.neg).mul Q.neg).mul P.neg).neg

/-- The middle word is applied one factor at a time, from right to left. -/
theorem middle_act (P Q : M3) (v : V3) :
    Eq ((middle P Q).act v) (P.neg.act (Q.act (P.act (Q.act v)))) :=
  (mul_act _ _ v).trans ((mul_act _ _ _).trans (mul_act _ _ _))

/-- The intersection word is applied one factor at a time, from right to left. -/
theorem meet_act (P Q : M3) (v : V3) :
    Eq ((meet P Q).act v) (Q.act (P.act (Q.act ((middle P Q).neg.act v)))) :=
  (mul_act _ _ v).trans ((mul_act _ _ _).trans (mul_act _ _ _))

/-- For projections `P` and `Q`, the middle word is also `N(P) N(Q) N(P) Q`. -/
theorem middle_eq {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q) :
    Eq (((P.neg.mul Q.neg).mul P.neg).mul Q) (middle P Q) :=
  ext_act (fun v =>
    have drop (w : V3) (h : Eq (Q.neg.act w) .zero) :
        Eq (P.neg.act (Q.neg.act (w.add (P.act w)))) (P.neg.act (Q.act (P.act w))) :=
      (congrArg P.neg.act ((act_add _ _ _).trans
        ((congrArg (fun t => V3.add t (Q.neg.act (P.act w))) h).trans
          (neg_act hQ _)))).trans ((act_add _ _ _).trans
          (congrArg (fun t => V3.add t (P.neg.act (Q.act (P.act w)))) (neg_act_act hP w)))
    (mul_act _ _ v).trans ((mul_act _ _ _).trans ((mul_act _ _ _).trans
      ((congrArg (fun t => P.neg.act (Q.neg.act t)) (neg_act hP _)).trans
        ((drop _ (neg_act_act hQ v)).trans (middle_act P Q v).symm)))))

end M3

open M3

/-- A matrix is a projection whose image is the intersection of the images of two matrices. -/
def ProjectsOntoMeet (P Q M : M3) : Prop :=
  And (Eq (M.mul M) M) (∀ v, Iff (InImage M v) (And (InImage P v) (InImage Q v)))

/-- A matrix is a projection whose image is the sum of the images of two matrices. -/
def ProjectsOntoSum (P Q J : M3) : Prop :=
  And (Eq (J.mul J) J) (∀ v, Iff (InImage J v)
    (Exists (fun x => Exists (fun y => And (InImage P x) (And (InImage Q y) (Eq v (x.add y)))))))

private theorem middle_neg_act {P Q : M3}
    (hW : Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (Eq ((middle P Q).mul (middle P Q)) zero)) (v : V3) :
    Eq ((middle P Q).act ((middle P Q).neg.act v)) .zero :=
  Or.elim (em ((middle P Q).mul (middle P Q)) (middle P Q)) (fun h => act_neg_act h v)
    (fun h => (congrArg (fun Z => (middle P Q).act (act Z v)) (neg_of_not_idempotent h)).trans
      ((mul_act _ _ v).symm.trans
        (congrArg (fun Z => act Z v) (Or.elim hW (fun e => False.elim (h e)) id))))

private theorem neg_middle_act {P Q : M3}
    (hW : Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (Eq ((middle P Q).mul (middle P Q)) zero)) (v : V3) :
    Eq ((middle P Q).neg.act ((middle P Q).act v)) .zero :=
  Or.elim (em ((middle P Q).mul (middle P Q)) (middle P Q)) (fun h => neg_act_act h v)
    (fun h => (congrArg (fun Z => act Z ((middle P Q).act v)) (neg_of_not_idempotent h)).trans
      ((mul_act _ _ v).symm.trans
        (congrArg (fun Z => act Z v) (Or.elim hW (fun e => False.elim (h e)) id))))

/-- For projections `P` and `Q` whose middle word `W` satisfies `W W = W`, or satisfies
`W W = 0` while the images of `P` and `Q` meet only in zero, the word `Q P Q N(W)` is a
projection onto the intersection of the two images. -/
theorem meet_of_middle {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q)
    (hW : Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (And (Eq ((middle P Q).mul (middle P Q)) zero)
        (∀ v, Eq (P.act v) v → Eq (Q.act v) v → Eq v .zero))) :
    ProjectsOntoMeet P Q (meet P Q) :=
  have square := hW.elim Or.inl (fun h => Or.inr h.left)
  have inP (v : V3) : Eq (P.act ((meet P Q).act v)) ((meet P Q).act v) :=
    (V3.eq_of_add_eq_zero ((neg_act hP _).symm.trans
      ((congrArg P.neg.act (meet_act P Q v)).trans
        ((middle_act P Q _).symm.trans (middle_neg_act square v))))).symm
  have inQ (v : V3) : Eq (Q.act ((meet P Q).act v)) ((meet P Q).act v) :=
    (congrArg Q.act (meet_act P Q v)).trans ((act_act hQ _).trans (meet_act P Q v).symm)
  have fixed (v : V3) (p : Eq (P.act v) v) (q : Eq (Q.act v) v) : Eq ((meet P Q).act v) v :=
    have inner : Eq (Q.act (P.act (Q.act v))) v :=
      (congrArg (fun t => Q.act (P.act t)) q).trans ((congrArg Q.act p).trans q)
    hW.elim
      (fun h =>
        have middle_zero : Eq ((middle P Q).act v) .zero :=
          (middle_act P Q v).trans ((congrArg P.neg.act inner).trans
            ((neg_act hP v).trans ((congrArg (V3.add v) p).trans (V3.add_self v))))
        (meet_act P Q v).trans ((congrArg (fun t => Q.act (P.act (Q.act t)))
          ((neg_act h v).trans ((congrArg (V3.add v) middle_zero).trans (V3.add_zero v)))).trans
            inner))
      (fun h =>
        have hv := h.right v p q
        (congrArg (meet P Q).act hv).trans ((act_zero _).trans hv.symm))
  have square_meet := idempotent_of_act (fun v => fixed _ (inP v) (inQ v))
  And.intro square_meet (fun v => Iff.intro
    (fun h => Eq.subst (motive := fun w => And (InImage P w) (InImage Q w))
      ((inImage_iff square_meet v).mp h)
      (And.intro (Exists.intro _ (inP v)) (Exists.intro _ (inQ v))))
    (fun h => Exists.intro v
      (fixed v ((inImage_iff hP v).mp h.left) ((inImage_iff hQ v).mp h.right))))

/-- A vector is the sum of a value of `P` and a value of `Q`. -/
def InSum (P Q : M3) (v : V3) : Prop :=
  Exists (fun s => Exists (fun t => Eq v ((P.act s).add (Q.act t))))

namespace InSum

/-- The sum of the two images is closed under addition. -/
theorem add {P Q : M3} {u v : V3} (hu : InSum P Q u) (hv : InSum P Q v) :
    InSum P Q (u.add v) :=
  hu.elim (fun s hs => hs.elim (fun t ht => hv.elim (fun s' hs' => hs'.elim (fun t' ht' =>
    Exists.intro (s.add s') (Exists.intro (t.add t')
      ((Eq.map₂ V3.add ht ht').trans ((V3.add_add_add_comm _ _ _ _).trans
        (Eq.map₂ V3.add (act_add P s s') (act_add Q t t')).symm)))))))

/-- The values of the first matrix lie in the sum of the two images. -/
theorem left (P Q : M3) (v : V3) : InSum P Q (P.act v) :=
  Exists.intro v (Exists.intro .zero
    ((congrArg (V3.add (P.act v)) (act_zero Q)).trans (V3.add_zero _)).symm)

/-- The values of the second matrix lie in the sum of the two images. -/
theorem right (P Q : M3) (v : V3) : InSum P Q (Q.act v) :=
  Exists.intro .zero (Exists.intro v (congrArg (fun t => V3.add t (Q.act v)) (act_zero P)).symm)

/-- The sum of the two images does not depend on their order. -/
theorem symm {P Q : M3} {v : V3} (h : InSum P Q v) : InSum Q P v :=
  h.elim (fun s hs => hs.elim (fun t ht =>
    Exists.intro t (Exists.intro s (ht.trans (V3.add_comm _ _)))))

/-- The sum of the two images is closed under multiples. -/
theorem smul {P Q : M3} {v : V3} (c : F4) (h : InSum P Q v) : InSum P Q (V3.smul c v) :=
  h.elim (fun s hs => hs.elim (fun t ht =>
    Exists.intro (V3.smul c s) (Exists.intro (V3.smul c t)
      ((congrArg (V3.smul c) ht).trans ((V3.smul_add _ _ _).trans
        (Eq.map₂ V3.add (act_smul P c s) (act_smul Q c t)).symm)))))

end InSum

/-- For projections `P` and `Q` whose middle word `W` satisfies `W W = W`, or satisfies
`W W = 0` while the images of `P` and `Q` together span the space, the word
`N(N(W) N(P) N(Q) N(P))` is a projection onto the sum of the two images. -/
theorem join_of_middle {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q)
    (hW : Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (And (Eq ((middle P Q).mul (middle P Q)) zero) (∀ v, InSum P Q v))) :
    ProjectsOntoSum P Q (join P Q) :=
  have square := hW.elim Or.inl (fun h => Or.inr h.left)
  let Y := (((middle P Q).neg.mul P.neg).mul Q.neg).mul P.neg
  let tail := fun v => P.neg.act (Q.neg.act (P.neg.act v))
  have Y_act (v : V3) : Eq (Y.act v) ((middle P Q).neg.act (tail v)) :=
    (mul_act _ _ v).trans ((mul_act _ _ _).trans (mul_act _ _ _))
  have zero_tail (h : V3) (e : Eq (tail h) .zero) : Eq (Y.act h) .zero :=
    (Y_act h).trans ((congrArg (middle P Q).neg.act e).trans (act_zero _))
  have YP (v : V3) : Eq (Y.act (P.act v)) .zero :=
    zero_tail _ ((congrArg (fun t => P.neg.act (Q.neg.act t)) (neg_act_act hP v)).trans
      ((congrArg P.neg.act (act_zero _)).trans (act_zero _)))
  have YQ (v : V3) : Eq (Y.act (Q.act v)) .zero :=
    (Y_act _).trans ((congrArg (middle P Q).neg.act
      (((mul_act _ _ v).trans ((mul_act _ _ _).trans (mul_act _ _ _))).symm.trans
        (congrArg (fun Z => act Z v) (middle_eq hP hQ)))).trans (neg_middle_act square v))
  have rest (v : V3) : InSum P Q ((Y.act v).add v) :=
    hW.elim
      (fun h =>
        have step {X : M3} (hX : Eq (X.mul X) X) (mem : ∀ w, InSum P Q (X.act w)) (w : V3) :
            InSum P Q ((X.neg.act w).add w) :=
          Eq.subst (motive := InSum P Q) ((V3.add_comm _ _).trans
            ((congrArg (V3.add w) (neg_act hX w)).trans (V3.add_self_add w _))).symm (mem w)
        have link {a b c : V3} (hab : InSum P Q (a.add b)) (hbc : InSum P Q (b.add c)) :
            InSum P Q (a.add c) :=
          Eq.subst (motive := InSum P Q) ((V3.add_assoc a b (b.add c)).trans
            (congrArg (V3.add a) (V3.add_self_add b c))) (hab.add hbc)
        have tail_mem : InSum P Q ((tail v).add v) :=
          link (step hP (InSum.left P Q) _)
            (link (step hQ (InSum.right P Q) _) (step hP (InSum.left P Q) v))
        have middle_mem (w : V3) : InSum P Q ((middle P Q).act w) :=
          Eq.subst (motive := InSum P Q) ((middle_act P Q w).trans (neg_act hP _)).symm
            ((InSum.right P Q _).add (InSum.left P Q _))
        Eq.subst (motive := fun t => InSum P Q (V3.add t v)) (Y_act v).symm
          (link (step h middle_mem _) tail_mem))
      (fun h => h.right _)
  have Y_sum {v : V3} (h : InSum P Q v) : Eq (Y.act v) .zero :=
    h.elim (fun s hs => hs.elim (fun t ht => (congrArg Y.act ht).trans
      ((act_add _ _ _).trans (Eq.map₂ V3.add (YP s) (YQ t)))))
  have Y_square : Eq (Y.mul Y) Y := idempotent_of_act (fun v =>
    V3.eq_of_add_eq_zero ((act_add _ _ _).symm.trans (Y_sum (rest v))))
  have J_act (v : V3) : Eq ((join P Q).act v) ((Y.act v).add v) :=
    (neg_act Y_square v).trans (V3.add_comm _ _)
  have J_square := neg_idempotent Y_square
  And.intro J_square (fun v => Iff.intro
    (fun h =>
      have sum : InSum P Q v := Eq.subst (motive := InSum P Q)
        ((J_act v).symm.trans ((inImage_iff J_square v).mp h)) (rest v)
      sum.elim (fun s hs => hs.elim (fun t ht => Exists.intro (P.act s)
        (Exists.intro (Q.act t) (And.intro (Exists.intro s rfl)
          (And.intro (Exists.intro t rfl) ht))))))
    (fun h => h.elim (fun _ hx => hx.elim (fun _ hy => Exists.intro v
      ((J_act v).trans (congrArg (fun t => V3.add t v) (Y_sum
        (hy.left.elim (fun s hs => hy.right.left.elim (fun t ht =>
          Exists.intro s (Exists.intro t
            (hy.right.right.trans (Eq.map₂ V3.add hs ht).symm))))))))))))

/-- For two commuting projections, the word `Q P Q N(W)` is their product and the word
`N(N(W) N(P) N(Q) N(P))` is `1 - (1 - P) (1 - Q)`. -/
theorem words_of_commute {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q)
    (h : Eq (P.mul Q) (Q.mul P)) :
    And (Eq (meet P Q) (P.mul Q))
      (Eq (join P Q) (one.add ((one.add P).mul (one.add Q)))) :=
  have swap (v : V3) : Eq (P.act (Q.act v)) (Q.act (P.act v)) :=
    (mul_act P Q v).symm.trans ((congrArg (fun Z => act Z v) h).trans (mul_act Q P v))
  have inner (v : V3) : Eq (Q.act (P.act (Q.act v))) (P.act (Q.act v)) :=
    (congrArg Q.act (swap v)).trans ((act_act hQ _).trans (swap v).symm)
  have middle_zero : Eq (middle P Q) .zero := ext_act (fun v => (middle_act P Q v).trans
    ((congrArg P.neg.act (inner v)).trans (neg_act_act hP _)))
  have neg_middle : Eq (middle P Q).neg one := congrArg M3.neg middle_zero
  have swap_neg (v : V3) : Eq (P.neg.act (Q.neg.act v)) (Q.neg.act (P.neg.act v)) :=
    have expand {X Y : M3} (hX : Eq (X.mul X) X) (hY : Eq (Y.mul Y) Y) :
        Eq (X.neg.act (Y.neg.act v)) ((v.add (Y.act v)).add ((X.act v).add (X.act (Y.act v)))) :=
      (neg_act hX _).trans ((congrArg (fun t => V3.add t (X.act t)) (neg_act hY v)).trans
        (congrArg (V3.add _) (act_add X v _)))
    (expand hP hQ).trans ((V3.add_add_add_comm _ _ _ _).trans
      ((congrArg (fun t => V3.add (v.add (P.act v)) (V3.add (Q.act v) t)) (swap v)).trans
        (expand hQ hP).symm))
  have body : Eq ((((middle P Q).neg.mul P.neg).mul Q.neg).mul P.neg) (P.neg.mul Q.neg) :=
    ext_act (fun v => (mul_act _ _ v).trans ((mul_act _ _ _).trans ((mul_act _ _ _).trans
      ((congrArg (fun Z => act Z (P.neg.act (Q.neg.act (P.neg.act v)))) neg_middle).trans
        ((one_act _).trans ((congrArg P.neg.act (swap_neg v).symm).trans
          ((act_act (neg_idempotent hP) _).trans (mul_act _ _ v).symm)))))))
  have square : Eq ((P.neg.mul Q.neg).mul (P.neg.mul Q.neg)) (P.neg.mul Q.neg) :=
    idempotent_of_act (fun v => (mul_act _ _ _).trans
      ((congrArg (fun t => P.neg.act (Q.neg.act t)) ((mul_act _ _ v).trans (swap_neg v))).trans
        ((congrArg P.neg.act (act_act (neg_idempotent hQ) _)).trans
          ((congrArg P.neg.act (swap_neg v).symm).trans
            ((act_act (neg_idempotent hP) _).trans (mul_act _ _ v).symm)))))
  And.intro
    (ext_act (fun v => (meet_act P Q v).trans ((inner _).trans
      ((congrArg (fun Z => P.act (Q.act (act Z v))) neg_middle).trans
        ((congrArg (fun t => P.act (Q.act t)) (one_act v)).trans (mul_act P Q v).symm)))))
    ((congrArg M3.neg body).trans ((neg_of_idempotent square).trans
      (congrArg one.add (Eq.map₂ M3.mul (neg_of_idempotent hP) (neg_of_idempotent hQ)))))

end Omega.F4Subspace
