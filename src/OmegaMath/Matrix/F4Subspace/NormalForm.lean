/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Negation

/-!
Omega original.

Explicit projections of the three-dimensional space over the field with four elements: zero,
one, the projection onto a line given by a column and a row, and the complement of such a
projection, whose image is a plane. For two of them the words in composition and the negation
give the projections onto the intersection and the sum of the images, under one trace
condition for two different planes and one for two different lines.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-- The complement of the product of a column and a row. -/
def plane (k a : V3) : M3 := one.add (outer k a)

/-- The projections given by explicit data: zero, one, the map `v ↦ a(v) p` with `a(p) = 1`,
whose image is the line through `p`, and the map `v ↦ v - a(v) k` with `a(k) = 1`, whose image
is the kernel of `a`. -/
inductive NormalForm : M3 → Prop where
  | zero : NormalForm M3.zero
  | one : NormalForm M3.one
  | point (p a : V3) (h : Eq (a.pair p) .one) : NormalForm (outer p a)
  | plane (k a : V3) (h : Eq (a.pair k) .one) : NormalForm (plane k a)

/-- Two vectors are proportional when one is a nonzero multiple of the other. -/
def Proportional (a b : V3) : Prop :=
  Exists (fun c : F4 => And (Not (Eq c .zero)) (Eq a (V3.smul c b)))

/-- If the two matrices are projections onto planes that are the kernels of rows which are not
proportional, then the trace of the product of their complements is not one. -/
def GoodMeet (P Q : M3) : Prop :=
  ∀ k a k' b, Eq (a.pair k) .one → Eq (b.pair k') .one → Eq P (plane k a) →
    Eq Q (plane k' b) → Not (Proportional a b) → Not (Eq ((a.pair k').mul (b.pair k)) .one)

/-- If the two matrices are projections onto lines whose direction vectors are not
proportional, then the trace of their product is not one. -/
def GoodJoin (P Q : M3) : Prop :=
  ∀ p a q b, Eq (a.pair p) .one → Eq (b.pair q) .one → Eq P (outer p a) →
    Eq Q (outer q b) → Not (Proportional p q) → Not (Eq ((a.pair q).mul (b.pair p)) .one)

/-- For every scalar `m` of the field with four elements, `m (1 - m)` is zero or one. -/
theorem mul_one_add_self (m : F4) :
    Or (Eq (m.mul (F4.add .one m)) .zero) (Eq (m.mul (F4.add .one m)) .one) :=
  F4.rec (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) m

/-- A multiple of a vector is zero only when the scalar or the vector is zero. -/
theorem smul_eq_zero {c : F4} {v : V3} (h : Eq (V3.smul c v) .zero) :
    Or (Eq c .zero) (Eq v .zero) :=
  Or.elim (V3.scalar_em c .zero) Or.inl
    (fun hc => Or.inr (((V3.smul_eq_iff hc v _).mp h).trans (V3.smul_zero _)))

/-- A nonzero scalar can be cancelled from two equal multiples. -/
theorem smul_cancel {c : F4} (hc : Not (Eq c .zero)) {u v : V3}
    (h : Eq (V3.smul c u) (V3.smul c v)) : Eq u v :=
  ((V3.smul_eq_iff hc u _).mp h).trans ((V3.smul_eq_iff hc v _).mp rfl).symm

/-- Proportionality of vectors is symmetric. -/
theorem Proportional.symm {a b : V3} (h : Proportional a b) : Proportional b a :=
  h.elim (fun c hc => Exists.intro c.inv (And.intro
    (fun e => F4.zero_ne_one ((congrArg (fun t => F4.mul t c) e).symm.trans
      (V3.inv_mul hc.left)))
    ((V3.smul_eq_iff hc.left b a).mp hc.right.symm)))

/-- A column and a row with value one give a projection. -/
theorem outer_idempotent {p a : V3} (h : Eq (a.pair p) .one) :
    Eq ((outer p a).mul (outer p a)) (outer p a) :=
  idempotent_of_act (fun v => (congrArg (outer p a).act (outer_act p a v)).trans
    ((act_smul _ _ p).trans ((congrArg (V3.smul (a.pair v))
      ((outer_act p a p).trans (congrArg (fun t => V3.smul t p) h))).trans (outer_act p a v).symm)))

/-- The complement of the projection onto a line is its negation. -/
theorem neg_outer {p a : V3} (h : Eq (a.pair p) .one) : Eq (outer p a).neg (plane p a) :=
  neg_of_idempotent (outer_idempotent h)

/-- The negation of the projection onto a plane is the projection onto the omitted line. -/
theorem neg_plane {k a : V3} (h : Eq (a.pair k) .one) : Eq (plane k a).neg (outer k a) :=
  (congrArg M3.neg (neg_outer h).symm).trans (neg_neg _)

/-- The complement of the projection onto a line is a projection. -/
theorem plane_idempotent {k a : V3} (h : Eq (a.pair k) .one) :
    Eq ((plane k a).mul (plane k a)) (plane k a) :=
  Eq.subst (motive := fun X => Eq (M3.mul X X) X) (neg_outer h)
    (neg_idempotent (outer_idempotent h))

/-- Every matrix in normal form is a projection. -/
theorem NormalForm.idempotent {P : M3} (h : NormalForm P) : Eq (P.mul P) P :=
  NormalForm.rec (motive := fun P _ => Eq (P.mul P) P) (idempotent_of_act (fun _ => rfl))
    (one_mul _) (fun _ _ h => outer_idempotent h) (fun _ _ h => plane_idempotent h) h

/-- The projection onto a plane subtracts a multiple of the omitted direction. -/
theorem plane_act (k a v : V3) : Eq ((plane k a).act v) (v.add (V3.smul (a.pair v) k)) :=
  (add_act _ _ v).trans (Eq.map₂ V3.add (one_act v) (outer_act k a v))

/-- The row of a plane vanishes on the values of its projection. -/
theorem pair_plane_act {k a : V3} (h : Eq (a.pair k) .one) (v : V3) :
    Eq (a.pair ((plane k a).act v)) .zero :=
  (congrArg a.pair (plane_act k a v)).trans ((V3.pair_add _ _ _).trans
    ((congrArg (F4.add (a.pair v)) ((V3.pair_smul _ _ _).trans
      ((congrArg (F4.mul (a.pair v)) h).trans (F4.mul_one _)))).trans (F4.add_self _)))

/-- The image of the projection onto a line consists of the multiples of its direction. -/
theorem inImage_outer {p a : V3} (h : Eq (a.pair p) .one) (v : V3) :
    Iff (InImage (outer p a) v) (Exists (fun c => Eq v (V3.smul c p))) :=
  Iff.intro
    (fun hv => Exists.intro (a.pair v)
      (((inImage_iff (outer_idempotent h) v).mp hv).symm.trans (outer_act p a v)))
    (fun hv => hv.elim (fun c hc => Exists.intro (V3.smul c p)
      ((act_smul _ c p).trans ((congrArg (V3.smul c) ((outer_act p a p).trans
        (congrArg (fun t => V3.smul t p) h))).trans hc.symm))))

/-- The image of the projection onto a plane is the kernel of its row. -/
theorem inImage_plane {k a : V3} (h : Eq (a.pair k) .one) (v : V3) :
    Iff (InImage (plane k a) v) (Eq (a.pair v) .zero) :=
  Iff.intro
    (fun hv => hv.elim (fun u hu => (congrArg a.pair hu.symm).trans (pair_plane_act h u)))
    (fun hv => Exists.intro v ((plane_act k a v).trans
      ((congrArg (fun t => V3.add v (V3.smul t k)) hv).trans (V3.add_zero v))))

/-- The product of the pairings in the condition for planes is the trace of the product of the
complements, and in the condition for lines the trace of the product of the projections. -/
theorem trace_outer_mul_outer (p a q b : V3) :
    Eq ((outer p a).mul (outer q b)).trace ((a.pair q).mul (b.pair p)) :=
  (trace_outer_mul p a (outer q b)).trans ((congrArg a.pair (outer_act q b p)).trans
    ((V3.pair_smul _ _ _).trans (F4.mul_comm _ _)))

/-- The word `Q P Q`. -/
def inner (P Q : M3) : M3 := (Q.mul P).mul Q

/-- The word `Q P Q` is applied one factor at a time, from right to left. -/
theorem inner_act (P Q : M3) (v : V3) : Eq ((inner P Q).act v) (Q.act (P.act (Q.act v))) :=
  (mul_act _ _ v).trans (mul_act _ _ _)

/-- For the projection onto the line of `p`, the word `Q P Q` has the direction `Q p`. -/
private theorem inner_point_left (p a : V3) (Q : M3) (v : V3) :
    Eq ((inner (outer p a) Q).act v) (V3.smul (a.pair (Q.act v)) (Q.act p)) :=
  (inner_act _ Q v).trans ((congrArg Q.act (outer_act p a _)).trans (act_smul _ _ _))

private theorem middle_point_left (p a : V3) (Q : M3) (v : V3) :
    Eq ((middle (outer p a) Q).act v)
      (V3.smul (a.pair (Q.act v)) ((outer p a).neg.act (Q.act p))) :=
  (middle_act _ Q v).trans ((congrArg (fun t => (outer p a).neg.act (Q.act t))
    (outer_act p a _)).trans ((congrArg (outer p a).neg.act (act_smul _ _ _)).trans
      (act_smul _ _ _)))

private theorem mul_one_add (m : F4) : Eq (m.add (m.mul m)) (m.mul (F4.add .one m)) :=
  ((F4.mul_add m .one m).trans (congrArg (fun t => F4.add t (m.mul m)) (F4.mul_one m))).symm

/-- If one of two projections is `v ↦ a(v) p`, the words `Q P Q` and `W = N(P) Q P Q` satisfy
`Q P Q W = n Q P Q` and `W W = n W`, where `n = m (1 - m)` and `m` is the trace of `P Q`. -/
theorem middle_identities_left {p a : V3} (h : Eq (a.pair p) .one) {Q : M3}
    (hQ : Eq (Q.mul Q) Q) :
    let P := outer p a
    let m := (P.mul Q).trace
    let n := m.mul (F4.add .one m)
    And (Eq ((inner P Q).mul (middle P Q)) (M3.smul n (inner P Q)))
      (Eq ((middle P Q).mul (middle P Q)) (M3.smul n (middle P Q))) :=
  let P := outer p a
  let m := (P.mul Q).trace
  let n := m.mul (F4.add .one m)
  have hm : Eq (a.pair (Q.act p)) m := (trace_outer_mul p a Q).symm
  have value : Eq (a.pair (Q.act (P.neg.act (Q.act p)))) n :=
    (congrArg (fun t => a.pair (Q.act t)) (neg_act (outer_idempotent h) _)).trans
      ((congrArg a.pair ((act_add _ _ _).trans (Eq.map₂ V3.add (act_act hQ p)
        ((congrArg Q.act (outer_act p a _)).trans (act_smul _ _ _))))).trans
        ((V3.pair_add _ _ _).trans ((congrArg (F4.add _) (V3.pair_smul _ _ _)).trans
          ((congrArg (fun t => F4.add t (t.mul t)) hm).trans (mul_one_add m)))))
  have scalar (v : V3) : Eq (a.pair (Q.act ((middle P Q).act v)))
      (n.mul (a.pair (Q.act v))) :=
    (congrArg (fun t => a.pair (Q.act t)) (middle_point_left p a Q v)).trans
      ((congrArg a.pair (act_smul _ _ _)).trans ((V3.pair_smul _ _ _).trans
        ((congrArg (F4.mul _) value).trans (F4.mul_comm _ _))))
  And.intro
    (ext_act (fun v => (mul_act _ _ v).trans ((inner_point_left p a Q _).trans
      ((congrArg (fun t => V3.smul t (Q.act p)) (scalar v)).trans
        ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
          (congrArg (V3.smul n) (inner_point_left p a Q v))).symm)))))
    (ext_act (fun v => (mul_act _ _ v).trans ((middle_point_left p a Q _).trans
      ((congrArg (fun t => V3.smul t (P.neg.act (Q.act p))) (scalar v)).trans
        ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
          (congrArg (V3.smul n) (middle_point_left p a Q v))).symm)))))

private theorem inner_point_right (P : M3) (q b v : V3) :
    Eq ((inner P (outer q b)).act v) (V3.smul ((b.pair v).mul (b.pair (P.act q))) q) :=
  (inner_act P _ v).trans ((outer_act q b _).trans (congrArg (fun t => V3.smul t q)
    ((congrArg (fun t => b.pair (P.act t)) (outer_act q b v)).trans
      ((congrArg b.pair (act_smul _ _ _)).trans (V3.pair_smul _ _ _)))))

/-- For the projection `Q = v ↦ b(v) q`, the middle word is `v ↦ b(v) b(P q) (q - P q)`. -/
theorem middle_point_right (P : M3) (q b v : V3) :
    Eq ((middle P (outer q b)).act v)
      (V3.smul ((b.pair v).mul (b.pair (P.act q))) (P.neg.act q)) :=
  (middle_act P _ v).trans ((congrArg P.neg.act
    ((inner_act P _ v).symm.trans (inner_point_right P q b v))).trans (act_smul _ _ _))

private theorem trace_right (P : M3) (q b : V3) :
    Eq (b.pair (P.act q)) (P.mul (outer q b)).trace :=
  ((trace_mul_comm _ _).trans (trace_outer_mul q b P)).symm

/-- If one of two projections is `v ↦ b(v) q`, the words `Q P Q` and `W = N(P) Q P Q` satisfy
`Q P Q W = n Q P Q` and `W W = n W`, where `n = m (1 - m)` and `m` is the trace of `P Q`. -/
theorem middle_identities_right {P : M3} (hP : Eq (P.mul P) P) {q b : V3}
    (h : Eq (b.pair q) .one) :
    let Q := outer q b
    let m := (P.mul Q).trace
    let n := m.mul (F4.add .one m)
    And (Eq ((inner P Q).mul (middle P Q)) (M3.smul n (inner P Q)))
      (Eq ((middle P Q).mul (middle P Q)) (M3.smul n (middle P Q))) :=
  let Q := outer q b
  let m := (P.mul Q).trace
  let n := m.mul (F4.add .one m)
  have hm : Eq (b.pair (P.act q)) m := trace_right P q b
  have value : Eq (b.pair (P.neg.act q)) (F4.add .one m) :=
    (congrArg b.pair (neg_act hP q)).trans ((V3.pair_add _ _ _).trans (Eq.map₂ F4.add h hm))
  have scalar (v : V3) : Eq ((b.pair ((middle P Q).act v)).mul (b.pair (P.act q)))
      (n.mul ((b.pair v).mul (b.pair (P.act q)))) :=
    have first : Eq (b.pair ((middle P Q).act v))
        (((b.pair v).mul (b.pair (P.act q))).mul (F4.add .one m)) :=
      (congrArg b.pair (middle_point_right P q b v)).trans ((V3.pair_smul _ _ _).trans
        (congrArg (F4.mul _) value))
    (Eq.map₂ F4.mul first hm).trans ((F4.mul_assoc _ _ _).trans
      ((congrArg (F4.mul _) (F4.mul_comm _ _)).trans (F4.mul_comm _ _)))
  And.intro
    (ext_act (fun v => (mul_act _ _ v).trans ((inner_point_right P q b _).trans
      ((congrArg (fun t => V3.smul t q) (scalar v)).trans
        ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
          (congrArg (V3.smul n) (inner_point_right P q b v))).symm)))))
    (ext_act (fun v => (mul_act _ _ v).trans ((middle_point_right P q b _).trans
      ((congrArg (fun t => V3.smul t (P.neg.act q)) (scalar v)).trans
        ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
          (congrArg (V3.smul n) (middle_point_right P q b v))).symm)))))

/-- If `P = v ↦ a(v) p` and `Q` are projections, `Q` does not fix `p` and the word
`W = N(P) Q P Q` is zero, then `Q P Q` is zero. -/
theorem inner_eq_zero_left {p a : V3} (h : Eq (a.pair p) .one) {Q : M3} (hQ : Eq (Q.mul Q) Q)
    (hp : Not (Eq (Q.act p) p)) (hW : Eq (middle (outer p a) Q) .zero) :
    Eq (inner (outer p a) Q) .zero :=
  Or.elim (V3.em (rowMul a Q) .zero)
    (fun e => ext_act (fun v => (inner_point_left p a Q v).trans
      (congrArg (fun t => V3.smul t (Q.act p)) ((rowMul_pair a Q v).symm.trans
        (congrArg (fun t => V3.pair t v) e)))))
    (fun e => (V3.exists_pair_eq_one e).elim (fun u hu =>
      have direction : Eq ((outer p a).neg.act (Q.act p)) .zero :=
        (congrArg (fun t => V3.smul t ((outer p a).neg.act (Q.act p)))
          ((rowMul_pair a Q u).symm.trans hu)).symm.trans
          ((middle_point_left p a Q u).symm.trans (congrArg (fun Z => act Z u) hW))
      have multiple : Eq (Q.act p) (V3.smul (a.pair (Q.act p)) p) :=
        (V3.eq_of_add_eq_zero ((neg_act (outer_idempotent h) _).symm.trans direction)).trans
          (outer_act p a _)
      have image_zero : Eq (Q.act p) .zero :=
        Or.elim (V3.scalar_em (a.pair (Q.act p)) .zero)
          (fun hm => multiple.trans (congrArg (fun t => V3.smul t p) hm))
          (fun hm => False.elim (hp (smul_cancel hm ((act_smul Q _ p).symm.trans
            ((congrArg Q.act multiple.symm).trans ((act_act hQ p).trans multiple))))))
      ext_act (fun v => (inner_point_left p a Q v).trans
        ((congrArg (V3.smul _) image_zero).trans (V3.smul_zero _)))))

/-- If `P` and `Q = v ↦ b(v) q` are projections, `P` does not fix `q` and the word
`W = N(P) Q P Q` is zero, then `Q P Q` is zero. -/
theorem inner_eq_zero_right {P : M3} (hP : Eq (P.mul P) P) {q b : V3} (h : Eq (b.pair q) .one)
    (hq : Not (Eq (P.act q) q)) (hW : Eq (middle P (outer q b)) .zero) :
    Eq (inner P (outer q b)) .zero :=
  have scalar : Eq (b.pair (P.act q)) .zero :=
    Or.elim (smul_eq_zero ((middle_point_right P q b q).symm.trans
        (congrArg (fun Z => act Z q) hW)))
      (fun e => (congrArg (fun t => F4.mul t (b.pair (P.act q))) h).symm.trans e)
      (fun e => False.elim (hq (V3.eq_of_add_eq_zero ((neg_act hP q).symm.trans e)).symm))
  ext_act (fun v => (inner_point_right P q b v).trans (congrArg (fun t => V3.smul t q)
    ((congrArg (F4.mul (b.pair v)) scalar).trans (F4.mul_zero _))))

/-- For two projections onto planes, with `l` the trace of the product of their complements,
the word `W = N(P) Q P Q` is `l` times the product of the direction omitted by the first with
the row of the first restricted by the second, and `W W = l (1 - l) W`. -/
theorem middle_planes {k a k' b : V3} (h : Eq (a.pair k) .one) (h' : Eq (b.pair k') .one) :
    let P := plane k a
    let Q := plane k' b
    let l := (a.pair k').mul (b.pair k)
    And (Eq (middle P Q) (M3.smul l (outer k (rowMul a Q))))
      (Eq ((middle P Q).mul (middle P Q))
        (M3.smul (l.mul (F4.add .one l)) (middle P Q))) :=
  let P := plane k a
  let Q := plane k' b
  let l := (a.pair k').mul (b.pair k)
  let r := fun v => a.pair (Q.act v)
  have row (v : V3) : Eq (a.pair (Q.act (P.act (Q.act v)))) (l.mul (r v)) :=
    have hb : Eq (b.pair (P.act (Q.act v))) ((r v).mul (b.pair k)) :=
      (congrArg b.pair (plane_act k a _)).trans ((V3.pair_add _ _ _).trans
        (Eq.map₂ F4.add (pair_plane_act h' v) (V3.pair_smul _ _ _)))
    (congrArg a.pair (plane_act k' b _)).trans ((V3.pair_add _ _ _).trans
      ((Eq.map₂ F4.add (pair_plane_act h _) (V3.pair_smul _ _ _)).trans
        ((congrArg (fun t => F4.mul t (a.pair k')) hb).trans
          ((F4.mul_comm _ _).trans ((congrArg (F4.mul (a.pair k')) (F4.mul_comm _ _)).trans
            (F4.mul_assoc _ _ _).symm)))))
  have value (v : V3) : Eq ((middle P Q).act v) (V3.smul (l.mul (r v)) k) :=
    (middle_act P Q v).trans ((congrArg (fun Z => act Z _) (neg_plane h)).trans
      ((outer_act k a _).trans (congrArg (fun t => V3.smul t k) (row v))))
  have rk : Eq (r k) (F4.add .one l) :=
    (congrArg a.pair (plane_act k' b k)).trans ((V3.pair_add _ _ _).trans
      (Eq.map₂ F4.add h ((V3.pair_smul _ _ _).trans (F4.mul_comm _ _))))
  And.intro
    (ext_act (fun v => (value v).trans ((V3.smul_smul _ _ _).symm.trans
      ((smul_act _ _ v).trans (congrArg (V3.smul l) ((outer_act _ _ v).trans
        (congrArg (fun t => V3.smul t k) (rowMul_pair a Q v))))).symm)))
    (ext_act (fun v => (mul_act _ _ v).trans ((value _).trans
      ((congrArg (fun t => V3.smul (l.mul t) k)
        ((congrArg r (value v)).trans ((congrArg a.pair (act_smul Q _ k)).trans
          ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _) rk).trans
            (F4.mul_comm _ _)))))).trans
        ((congrArg (fun t => V3.smul t k) (F4.mul_assoc _ _ _).symm).trans
          ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
            (congrArg (V3.smul _) (value v))).symm))))))

private theorem idempotent_of_zero {W : M3} (h : ∀ v, Eq (W.act v) .zero) : Eq (W.mul W) W :=
  idempotent_of_act (fun v => (h _).trans (h v).symm)

private theorem middle_zero_left {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q)
    (h : ∀ v, Eq (P.act (Q.act v)) (Q.act v)) (v : V3) : Eq ((middle P Q).act v) .zero :=
  (middle_act P Q v).trans ((congrArg (fun t => P.neg.act (Q.act t)) (h v)).trans
    ((congrArg P.neg.act ((act_act hQ v).trans (h v).symm)).trans (neg_act_act hP _)))

private theorem middle_zero_right {P Q : M3} (hP : Eq (P.mul P) P)
    (h : ∀ v, Eq (Q.act (P.act v)) (P.act v)) (v : V3) : Eq ((middle P Q).act v) .zero :=
  (middle_act P Q v).trans ((congrArg P.neg.act (h _)).trans (neg_act_act hP _))

/-- If one image contains the other, the middle word is zero and so a projection. -/
theorem middle_idempotent_of_image {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q)
    (h : Or (∀ v, Eq (P.act (Q.act v)) (Q.act v)) (∀ v, Eq (Q.act (P.act v)) (P.act v))) :
    Eq ((middle P Q).mul (middle P Q)) (middle P Q) :=
  idempotent_of_zero (h.elim (middle_zero_left hP hQ) (middle_zero_right hP))

private theorem square_cases {W : M3} {m : F4}
    (h : Eq (W.mul W) (M3.smul (m.mul (F4.add .one m)) W)) :
    Or (Eq (W.mul W) W) (Eq (W.mul W) .zero) :=
  Or.elim (mul_one_add_self m)
    (fun e => Or.inr (h.trans (congrArg (fun t => M3.smul t W) e)))
    (fun e => Or.inl (h.trans (congrArg (fun t => M3.smul t W) e)))

/-- For two matrices in normal form, the middle word `N(P) Q P Q` is a projection or its
square is zero. -/
theorem middle_square {P Q : M3} (hP : NormalForm P) (hQ : NormalForm Q) :
    Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (Eq ((middle P Q).mul (middle P Q)) .zero) :=
  have iQ := hQ.idempotent
  NormalForm.rec (motive := fun P _ => Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
      (Eq ((middle P Q).mul (middle P Q)) .zero))
    (Or.inl (middle_idempotent_of_image NormalForm.zero.idempotent iQ
      (Or.inr (fun _ => act_zero Q))))
    (Or.inl (middle_idempotent_of_image NormalForm.one.idempotent iQ
      (Or.inl (fun _ => one_act _))))
    (fun _ _ h => square_cases (middle_identities_left h iQ).right)
    (fun k a h =>
      let P := plane k a
      have iP := plane_idempotent h
      NormalForm.rec (motive := fun Q _ =>
          Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
            (Eq ((middle P Q).mul (middle P Q)) .zero))
        (Or.inl (middle_idempotent_of_image iP NormalForm.zero.idempotent
          (Or.inl (fun _ => act_zero _))))
        (Or.inl (middle_idempotent_of_image iP NormalForm.one.idempotent
          (Or.inr (fun _ => one_act _))))
        (fun _ _ h' => square_cases (middle_identities_right iP h').right)
        (fun _ _ h' => square_cases (middle_planes h h').right) hQ)
    hP

private theorem fixed_or_disjoint (p a : V3) (Q : M3) :
    Or (∀ v, Eq (Q.act ((outer p a).act v)) ((outer p a).act v))
      (∀ v, Eq ((outer p a).act v) v → Eq (Q.act v) v → Eq v .zero) :=
  Or.elim (V3.em (Q.act p) p)
    (fun e => Or.inl (fun v => (congrArg Q.act (outer_act p a v)).trans ((act_smul _ _ _).trans
      ((congrArg (V3.smul _) e).trans (outer_act p a v).symm))))
    (fun e => Or.inr (fun v hv hQv =>
      have multiple : Eq v (V3.smul (a.pair v) p) := hv.symm.trans (outer_act p a v)
      Or.elim (V3.scalar_em (a.pair v) .zero)
        (fun z => multiple.trans (congrArg (fun t => V3.smul t p) z))
        (fun z => False.elim (e (smul_cancel z ((act_smul Q _ p).symm.trans
          ((congrArg Q.act multiple.symm).trans (hQv.trans multiple))))))))

private theorem fixed_or_span (k a : V3) (Q : M3) :
    Or (∀ v, Eq ((plane k a).act (Q.act v)) (Q.act v)) (∀ v, InSum (plane k a) Q v) :=
  let P := plane k a
  Or.elim (V3.em (rowMul a Q) .zero)
    (fun e => Or.inl (fun v => (plane_act k a _).trans ((congrArg
      (fun t => V3.add (Q.act v) (V3.smul t k)) ((rowMul_pair a Q v).symm.trans
        (congrArg (fun t => V3.pair t v) e))).trans (V3.add_zero _))))
    (fun e => Or.inr ((V3.exists_pair_eq_one e).elim (fun u hu v =>
      have direction : Eq ((Q.act u).add (P.act (Q.act u))) k :=
        (congrArg (V3.add (Q.act u)) ((plane_act k a _).trans (congrArg
          (fun t => V3.add (Q.act u) (V3.smul t k)) ((rowMul_pair a Q u).symm.trans hu)))).trans
          (V3.add_self_add _ k)
      have mem : InSum P Q k := Eq.subst (motive := InSum P Q) direction
        ((InSum.right P Q u).add (InSum.left P Q _))
      Eq.subst (motive := InSum P Q)
        ((congrArg (fun t => V3.add t (V3.smul (a.pair v) k)) (plane_act k a v)).trans
          (V3.add_add_self v _)) ((InSum.left P Q v).add (mem.smul (a.pair v))))))

private theorem middle_good {l : F4} {W R : M3} (hl : Not (Eq l .one))
    (hW : Eq W (M3.smul l R)) (square : Eq (W.mul W) (M3.smul (l.mul (F4.add .one l)) W)) :
    Eq (W.mul W) W :=
  F4.rec (motive := fun t => Eq l t → Eq (W.mul W) W)
    (fun e =>
      have hz : Eq W .zero := hW.trans (congrArg (fun t => M3.smul t R) e)
      idempotent_of_zero (fun v => congrArg (fun Z => act Z v) hz))
    (fun e => False.elim (hl e))
    (fun e => square.trans (congrArg (fun t : F4 => M3.smul (t.mul (F4.add .one t)) W) e))
    (fun e => square.trans (congrArg (fun t : F4 => M3.smul (t.mul (F4.add .one t)) W) e))
    l rfl

/-- Two projections onto planes satisfy the condition for intersections only if their middle
word is a projection. -/
private theorem planes_good {k a k' b : V3} (h : Eq (a.pair k) .one)
    (h' : Eq (b.pair k') .one) (good : GoodMeet (plane k a) (plane k' b)) :
    Eq ((middle (plane k a) (plane k' b)).mul (middle (plane k a) (plane k' b)))
      (middle (plane k a) (plane k' b)) :=
  have W := middle_planes h h'
  (em _ _).elim id (fun no =>
    have apart : Not (Proportional a b) := fun ab => no (middle_idempotent_of_image
      (plane_idempotent h) (plane_idempotent h') (Or.inl (fun v => ab.elim (fun c hc =>
        (inImage_iff (plane_idempotent h) _).mp ((inImage_plane h _).mpr
          ((congrArg (fun t => V3.pair t _) hc.right).trans ((V3.smul_pair _ _ _).trans
            ((congrArg (F4.mul c) (pair_plane_act h' v)).trans (F4.mul_zero c)))))))))
    middle_good (good k a k' b h h' rfl rfl apart) W.left W.right)

private theorem points_good {p a q b : V3} (h : Eq (a.pair p) .one) (h' : Eq (b.pair q) .one)
    (good : GoodJoin (outer p a) (outer q b)) :
    Eq ((middle (outer p a) (outer q b)).mul (middle (outer p a) (outer q b)))
      (middle (outer p a) (outer q b)) :=
  let P := outer p a
  let Q := outer q b
  have hl := trace_outer_mul_outer p a q b
  have scaled : Eq (middle P Q) (M3.smul (P.mul Q).trace (outer (P.neg.act q) b)) :=
    ext_act (fun v => (middle_point_right P q b v).trans
      ((congrArg (fun t => V3.smul t (P.neg.act q)) ((F4.mul_comm _ _).trans
        (congrArg (fun t => F4.mul t (b.pair v)) (trace_right P q b)))).trans
        ((V3.smul_smul _ _ _).symm.trans ((smul_act _ _ v).trans
          (congrArg (V3.smul _) (outer_act _ b v))).symm)))
  (em _ _).elim id (fun no =>
    have apart : Not (Proportional p q) := fun pq => no (middle_idempotent_of_image
      (outer_idempotent h) (outer_idempotent h') (Or.inl (fun v => pq.symm.elim (fun c hc =>
        (inImage_iff (outer_idempotent h) _).mp ((inImage_outer h _).mpr
          (Exists.intro ((b.pair v).mul c) ((outer_act q b v).trans
            ((congrArg (V3.smul _) hc.right).trans (V3.smul_smul _ _ _)))))))))
    middle_good (fun e => good p a q b h h' rfl rfl apart (hl.symm.trans e)) scaled
      (middle_identities_left h (outer_idempotent h')).right)

/-- For two matrices `P` and `Q` in normal form, the word `Q P Q N(N(P) Q P Q)` is a projection
whose image is the intersection of the images of `P` and `Q`, provided that for two different
planes the trace of the product of the complements is not one. -/
theorem meet_projects {P Q : M3} (hP : NormalForm P) (hQ : NormalForm Q) (good : GoodMeet P Q) :
    ProjectsOntoMeet P Q (meet P Q) :=
  have iP := hP.idempotent
  have iQ := hQ.idempotent
  let Goal := fun P Q => Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
    (∀ v, Eq (P.act v) v → Eq (Q.act v) v → Eq v .zero)
  have contained {P Q : M3} (hP : NormalForm P) (hQ : NormalForm Q)
      (h : Or (∀ v, Eq (P.act (Q.act v)) (Q.act v)) (∀ v, Eq (Q.act (P.act v)) (P.act v))) :
      Goal P Q := Or.inl (middle_idempotent_of_image hP.idempotent hQ.idempotent h)
  have cases : Goal P Q :=
    NormalForm.rec (motive := fun P _ => GoodMeet P Q → Goal P Q)
      (fun _ => contained .zero hQ (Or.inr (fun _ => act_zero Q)))
      (fun _ => contained .one hQ (Or.inl (fun _ => one_act _)))
      (fun p a h _ => (fixed_or_disjoint p a Q).elim
        (fun e => contained (.point p a h) hQ (Or.inr e)) Or.inr)
      (fun k a h => NormalForm.rec (motive := fun Q _ => GoodMeet (plane k a) Q →
          Goal (plane k a) Q)
        (fun _ => contained (.plane k a h) .zero (Or.inl (fun _ => act_zero _)))
        (fun _ => contained (.plane k a h) .one (Or.inr (fun _ => one_act _)))
        (fun q b h' _ => (fixed_or_disjoint q b (plane k a)).elim
          (fun e => contained (.plane k a h) (.point q b h') (Or.inl e))
          (fun e => Or.inr (fun v p q => e v q p)))
        (fun _ _ h' good => Or.inl (planes_good h h' good)) hQ)
      hP good
  meet_of_middle iP iQ ((middle_square hP hQ).elim Or.inl (fun square =>
    cases.elim Or.inl (fun disjoint => Or.inr (And.intro square disjoint))))

/-- For two matrices `P` and `Q` in normal form, the word `N(N(W) N(P) N(Q) N(P))` with
`W = N(P) Q P Q` is a projection whose image is the sum of the images of `P` and `Q`, provided
that for two different lines the trace of the product of the projections is not one. -/
theorem join_projects {P Q : M3} (hP : NormalForm P) (hQ : NormalForm Q) (good : GoodJoin P Q) :
    ProjectsOntoSum P Q (join P Q) :=
  have iP := hP.idempotent
  have iQ := hQ.idempotent
  let Goal := fun P Q => Or (Eq ((middle P Q).mul (middle P Q)) (middle P Q))
    (∀ v, InSum P Q v)
  have contained {P Q : M3} (hP : NormalForm P) (hQ : NormalForm Q)
      (h : Or (∀ v, Eq (P.act (Q.act v)) (Q.act v)) (∀ v, Eq (Q.act (P.act v)) (P.act v))) :
      Goal P Q := Or.inl (middle_idempotent_of_image hP.idempotent hQ.idempotent h)
  have cases : Goal P Q :=
    NormalForm.rec (motive := fun P _ => GoodJoin P Q → Goal P Q)
      (fun _ => contained .zero hQ (Or.inr (fun _ => act_zero Q)))
      (fun _ => contained .one hQ (Or.inl (fun _ => one_act _)))
      (fun p a h => NormalForm.rec (motive := fun Q _ => GoodJoin (outer p a) Q →
          Goal (outer p a) Q)
        (fun _ => contained (.point p a h) .zero (Or.inl (fun _ => act_zero _)))
        (fun _ => contained (.point p a h) .one (Or.inr (fun _ => one_act _)))
        (fun _ _ h' good => Or.inl (points_good h h' good))
        (fun k b h' _ => (fixed_or_span k b (outer p a)).elim
          (fun e => contained (.point p a h) (.plane k b h') (Or.inr e))
          (fun e => Or.inr (fun v => (e v).symm))) hQ)
      (fun k a h _ => (fixed_or_span k a Q).elim
        (fun e => contained (.plane k a h) hQ (Or.inl e)) Or.inr)
      hP good
  join_of_middle iP iQ ((middle_square hP hQ).elim Or.inl (fun square =>
    cases.elim Or.inl (fun span => Or.inr (And.intro square span))))

end Omega.F4Subspace
