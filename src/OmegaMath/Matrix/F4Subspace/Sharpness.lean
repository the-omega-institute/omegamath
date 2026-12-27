/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Classification

/-!
Omega original.

The trace conditions are necessary. For arbitrary projections of the three-dimensional space
over the field with four elements, each of the two words gives a projection onto the
intersection or the sum of the images exactly when its trace condition holds.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

private theorem square_zero_of_one {l : F4} {W : M3} (hl : Eq l .one)
    (h : Eq (W.mul W) (M3.smul (l.mul (F4.add .one l)) W)) : Eq (W.mul W) .zero :=
  h.trans (congrArg (fun t : F4 => M3.smul (t.mul (F4.add .one t)) W) hl)

private theorem ne_zero_of_pair_one {a v : V3} (h : Eq (a.pair v) .one) : Not (Eq a .zero) :=
  fun e => F4.zero_ne_one ((congrArg (fun r => V3.pair r v) e).symm.trans h)

private theorem left_ne_zero {c d : F4} (h : Eq (c.mul d) .one) : Not (Eq c .zero) :=
  fun e => F4.zero_ne_one ((congrArg (fun t => F4.mul t d) e).symm.trans h)

private theorem planes_sharp {k a k' b : V3} (h : Eq (a.pair k) .one) (h' : Eq (b.pair k') .one)
    (apart : Not (Proportional a b)) (l : Eq ((a.pair k').mul (b.pair k)) .one) :
    Not (ProjectsOntoMeet (plane k a) (plane k' b) (meet (plane k a) (plane k' b))) :=
  fun meets =>
    let P := plane k a
    let Q := plane k' b
    have forms := middle_planes h h'
    have square := square_zero_of_one l forms.right
    have value (v : V3) : Eq ((middle P Q).act v) (V3.smul (a.pair (Q.act v)) k) :=
      (congrArg (fun Z => act Z v) (forms.left.trans
        (congrArg (fun t => M3.smul t (outer k (rowMul a Q))) l))).trans
        ((outer_act _ _ v).trans (congrArg (fun t => V3.smul t k) (rowMul_pair a Q v)))
    have k₀ : Not (Eq k .zero) := fun e =>
      F4.zero_ne_one (((congrArg a.pair e).trans (V3.pair_zero a)).symm.trans h)
    have not_square : Not (Eq ((middle P Q).mul (middle P Q)) (middle P Q)) := fun e =>
      have W₀ : Eq (middle P Q) .zero := e.symm.trans square
      apart (Exists.intro (a.pair k') (And.intro (left_ne_zero l) (V3.ext_pair (fun v =>
        have hv : Eq (a.pair (Q.act v)) .zero :=
          (smul_eq_zero ((value v).symm.trans (congrArg (fun Z => act Z v) W₀))).elim id
            (fun z => False.elim (k₀ z))
        have sum := ((congrArg a.pair (plane_act k' b v)).trans (V3.pair_add _ _ _)).symm.trans hv
        ((F4.add_add_self _ _).symm.trans (congrArg (fun t => F4.add t _) sum)).trans
          ((V3.pair_smul _ _ _).trans ((F4.mul_comm _ _).trans (V3.smul_pair _ _ _).symm))))))
    (exists_common_zero (ne_zero_of_pair_one h) (ne_zero_of_pair_one h') apart).elim
      (fun v hv =>
        have zeros := (hv.right v).mpr (Exists.intro .one (V3.one_smul v).symm)
        have inP := (inImage_plane h v).mpr zeros.left
        have inQ := (inImage_plane h' v).mpr zeros.right
        have fixed := (inImage_iff meets.left v).mp ((meets.right v).mpr (And.intro inP inQ))
        have middle_zero : Eq ((middle P Q).act v) .zero :=
          (value v).trans (congrArg (fun t => V3.smul t k) ((congrArg a.pair
            ((inImage_iff (plane_idempotent h') v).mp inQ)).trans zeros.left))
        have vanish : Eq ((meet P Q).act v) .zero :=
          (meet_act P Q v).trans ((congrArg (fun t => Q.act (P.act (Q.act t)))
            ((congrArg (fun Z => act Z v) (neg_of_not_idempotent not_square)).trans
              middle_zero)).trans ((congrArg (fun t => Q.act (P.act t)) (act_zero Q)).trans
                ((congrArg Q.act (act_zero P)).trans (act_zero Q))))
        hv.left (fixed.symm.trans vanish))

private theorem points_sharp {p a q b : V3} (h : Eq (a.pair p) .one) (h' : Eq (b.pair q) .one)
    (apart : Not (Proportional p q)) (l : Eq ((a.pair q).mul (b.pair p)) .one) :
    Not (ProjectsOntoSum (outer p a) (outer q b) (join (outer p a) (outer q b))) :=
  fun sums =>
    let P := outer p a
    let Q := outer q b
    have hP := outer_idempotent h
    have hQ := outer_idempotent h'
    let u := P.neg.act q
    have scalar : Eq (b.pair (P.act q)) .one :=
      (congrArg b.pair (outer_act p a q)).trans ((V3.pair_smul _ _ _).trans l)
    have value (v : V3) : Eq ((middle P Q).act v) (V3.smul (b.pair v) u) :=
      (middle_point_right P q b v).trans (congrArg (fun t => V3.smul t u)
        ((congrArg (F4.mul (b.pair v)) scalar).trans (F4.mul_one _)))
    have bu : Eq (b.pair u) .zero :=
      (congrArg b.pair (neg_act hP q)).trans ((V3.pair_add _ _ _).trans
        (Eq.map₂ F4.add h' scalar))
    have u₀ : Not (Eq u .zero) := fun e => apart (Proportional.symm (Exists.intro (a.pair q)
      (And.intro (left_ne_zero l)
        ((V3.eq_of_add_eq_zero ((neg_act hP q).symm.trans e)).trans (outer_act p a q)))))
    have not_square : Not (Eq ((middle P Q).mul (middle P Q)) (middle P Q)) := fun e =>
      u₀ ((congrArg (fun t => V3.smul t u) h').symm.trans ((value q).symm.trans
        ((congrArg (fun Z => act Z q) e).symm.trans ((mul_act _ _ q).trans ((value _).trans
          (congrArg (fun t => V3.smul t u) ((congrArg b.pair (value q)).trans
            ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _) bu).trans (F4.mul_zero _))))))))))
    let Y := (((middle P Q).neg.mul P.neg).mul Q.neg).mul P.neg
    have Y_act (v : V3) : Exists (fun c => Eq (Y.act v) (V3.smul c u)) :=
      Exists.intro _ ((mul_act _ _ v).trans ((mul_act _ _ _).trans ((mul_act _ _ _).trans
        ((congrArg (fun Z => act Z (P.neg.act (Q.neg.act (P.neg.act v))))
          (neg_of_not_idempotent not_square)).trans (value _)))))
    have Yu : Eq (Y.act u) .zero :=
      have Pu : Eq (P.neg.act u) u := act_act (neg_idempotent hP) q
      have Qu : Eq (Q.neg.act u) u := (neg_act hQ u).trans ((congrArg (V3.add u)
        ((outer_act q b u).trans (congrArg (fun t => V3.smul t q) bu))).trans (V3.add_zero u))
      (mul_act _ _ u).trans ((mul_act _ _ _).trans ((mul_act _ _ _).trans
        ((congrArg (fun t => (middle P Q).neg.act (P.neg.act (Q.neg.act t))) Pu).trans
          ((congrArg (fun t => (middle P Q).neg.act (P.neg.act t)) Qu).trans
            ((congrArg (middle P Q).neg.act Pu).trans
              ((congrArg (fun Z => act Z u) (neg_of_not_idempotent not_square)).trans
                ((value u).trans (congrArg (fun t => V3.smul t u) bu))))))))
    have Y_twice (v : V3) : Eq (Y.act (Y.act v)) .zero := (Y_act v).elim (fun c hc =>
      (congrArg Y.act hc).trans ((act_smul _ _ _).trans
        ((congrArg (V3.smul c) Yu).trans (V3.smul_zero c))))
    have Y_square : Eq (Y.mul Y) Y := (M3.em _ _).elim id (fun no =>
      False.elim (no (Eq.subst (motive := fun X => Eq (M3.mul X X) X)
        (neg_of_not_idempotent no) sums.left)))
    have join_one (v : V3) : Eq ((join P Q).act v) v :=
      (neg_act Y_square v).trans ((congrArg (V3.add v)
        ((act_act Y_square v).symm.trans (Y_twice v))).trans (V3.add_zero v))
    have p₀ : Not (Eq p .zero) := ne_zero_of_pair_one ((V3.pair_comm _ _).trans h)
    have q₀ : Not (Eq q .zero) := ne_zero_of_pair_one ((V3.pair_comm _ _).trans h')
    (exists_common_zero p₀ q₀ apart).elim (fun f hf =>
      have zeros := (hf.right f).mpr (Exists.intro .one (V3.one_smul f).symm)
      have kill {s c : V3} (hs : Eq (s.pair f) .zero) (x : V3)
          (hx : InImage (outer s c) x) : Eq (f.pair x) .zero := hx.elim (fun w hw =>
        (congrArg f.pair (hw.symm.trans (outer_act s c w))).trans ((V3.pair_smul _ _ _).trans
          ((congrArg (F4.mul _) ((V3.pair_comm _ _).trans hs)).trans (F4.mul_zero _))))
      (V3.exists_pair_eq_one hf.left).elim (fun v hv =>
        ((sums.right v).mp (Exists.intro v (join_one v))).elim (fun x hx => hx.elim (fun y hy =>
          F4.zero_ne_one (((congrArg f.pair hy.right.right).trans ((V3.pair_add _ _ _).trans
            (Eq.map₂ F4.add (kill zeros.left x hy.left)
              (kill zeros.right y hy.right.left)))).symm.trans hv)))))

/-- For arbitrary projections `P` and `Q`, the word `Q P Q N(N(P) Q P Q)` is a projection onto
the intersection of the two images exactly when `P` and `Q` are not projections onto two
different planes whose complements have a product of trace one. -/
theorem meet_projects_iff {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q) :
    Iff (ProjectsOntoMeet P Q (meet P Q)) (GoodMeet P Q) :=
  Iff.intro
    (fun meets _ _ _ _ h h' eP eQ apart l => planes_sharp h h' apart l
      (Eq.subst (motive := fun X => ProjectsOntoMeet X _ (meet X _)) eP
        (Eq.subst (motive := fun X => ProjectsOntoMeet P X (meet P X)) eQ meets)))
    (meet_projects (normalForm_of_idempotent hP) (normalForm_of_idempotent hQ))

/-- For arbitrary projections `P` and `Q`, the word `N(N(W) N(P) N(Q) N(P))` with
`W = N(P) Q P Q` is a projection onto the sum of the two images exactly when `P` and `Q` are
not projections onto two different lines whose product has trace one. -/
theorem join_projects_iff {P Q : M3} (hP : Eq (P.mul P) P) (hQ : Eq (Q.mul Q) Q) :
    Iff (ProjectsOntoSum P Q (join P Q)) (GoodJoin P Q) :=
  Iff.intro
    (fun sums _ _ _ _ h h' eP eQ apart l => points_sharp h h' apart l
      (Eq.subst (motive := fun X => ProjectsOntoSum X _ (join X _)) eP
        (Eq.subst (motive := fun X => ProjectsOntoSum P X (join P X)) eQ sums)))
    (join_projects (normalForm_of_idempotent hP) (normalForm_of_idempotent hQ))

/-- The row, or the column, with coordinates `(1, 1, 0)`. -/
private def diagonalVector : V3 := ⟨.one, .one, .zero⟩

private theorem not_proportional : Not (Proportional V3.e₁ diagonalVector) := fun h =>
  h.elim (fun c hc => hc.left ((F4.mul_one c).symm.trans (congrArg V3.y hc.right).symm))

/-- The condition for planes cannot be dropped: for the complements of `v ↦ v₁ e₁` and
`v ↦ (v₁ + v₂) e₁`, the word `Q P Q N(N(P) Q P Q)` is not a projection onto the intersection
of the two images. -/
theorem meet_needs_condition :
    let P := plane ⟨.one, .zero, .zero⟩ ⟨.one, .zero, .zero⟩
    let Q := plane ⟨.one, .zero, .zero⟩ ⟨.one, .one, .zero⟩
    And (And (Eq (P.mul P) P) (Eq (Q.mul Q) Q)) (Not (ProjectsOntoMeet P Q (meet P Q))) :=
  And.intro (And.intro (plane_idempotent (k := V3.e₁) (a := V3.e₁) rfl)
      (plane_idempotent (k := V3.e₁) (a := diagonalVector) rfl))
    (planes_sharp (k := V3.e₁) (a := V3.e₁) (k' := V3.e₁) (b := diagonalVector) rfl rfl
      not_proportional rfl)

/-- The condition for lines cannot be dropped: for the projections `v ↦ v₁ (1, 0, 0)` and
`v ↦ v₁ (1, 1, 0)`, the word `N(N(W) N(P) N(Q) N(P))` with `W = N(P) Q P Q` is not a projection
onto the sum of the two images. -/
theorem join_needs_condition :
    let P := outer ⟨.one, .zero, .zero⟩ ⟨.one, .zero, .zero⟩
    let Q := outer ⟨.one, .one, .zero⟩ ⟨.one, .zero, .zero⟩
    And (And (Eq (P.mul P) P) (Eq (Q.mul Q) Q)) (Not (ProjectsOntoSum P Q (join P Q))) :=
  And.intro (And.intro (outer_idempotent (p := V3.e₁) (a := V3.e₁) rfl)
      (outer_idempotent (p := diagonalVector) (a := V3.e₁) rfl))
    (points_sharp (p := V3.e₁) (a := V3.e₁) (q := diagonalVector) (b := V3.e₁) rfl rfl
      not_proportional rfl)

end Omega.F4Subspace
