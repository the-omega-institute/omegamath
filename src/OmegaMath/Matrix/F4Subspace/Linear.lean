/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Classification

/-!
Omega original.

Every linear subspace of the three-dimensional space over the field with four elements is the
image of exactly one of the forty-four chosen projections. A linear subspace is given by a
predicate on vectors that contains zero and is closed under sums and multiples, and membership
is assumed to be decided for every vector.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-- A predicate on vectors that holds for zero and is closed under sums and multiples. -/
def IsLinear (S : V3 → Prop) : Prop :=
  And (S .zero) (And (∀ u v, S u → S v → S (u.add v)) (∀ c v, S v → S (V3.smul c v)))

private theorem search_scalar {T : F4 → Prop} (h : ∀ c, Or (Exists fun d => T d) (Not (T c))) :
    Or (Exists fun c => T c) (∀ c, Not (T c)) :=
  (h .zero).elim Or.inl (fun h₀ => (h .one).elim Or.inl (fun h₁ => (h .two).elim Or.inl
    (fun h₂ => (h .three).elim Or.inl (fun h₃ => Or.inr (F4.rec h₀ h₁ h₂ h₃)))))

/-- A decided property of vectors holds for some vector or fails for all of them. -/
theorem exists_or_forall_not {T : V3 → Prop} (h : ∀ v, Or (T v) (Not (T v))) :
    Or (Exists fun v => T v) (∀ v, Not (T v)) :=
  have third (x y : F4) : Or (Exists fun v => T v) (∀ z, Not (T ⟨x, y, z⟩)) :=
    (search_scalar (T := fun z => T ⟨x, y, z⟩) (fun z => (h ⟨x, y, z⟩).elim
      (fun e => Or.inl (Exists.intro z e)) Or.inr)).elim
        (fun e => Or.inl (e.elim (fun _ hz => Exists.intro _ hz))) Or.inr
  have second (x : F4) : Or (Exists fun v => T v) (∀ y z, Not (T ⟨x, y, z⟩)) :=
    (third x .zero).elim Or.inl (fun h₀ => (third x .one).elim Or.inl (fun h₁ =>
      (third x .two).elim Or.inl (fun h₂ => (third x .three).elim Or.inl (fun h₃ =>
        Or.inr (F4.rec h₀ h₁ h₂ h₃)))))
  (second .zero).elim Or.inl (fun h₀ => (second .one).elim Or.inl (fun h₁ =>
    (second .two).elim Or.inl (fun h₂ => (second .three).elim Or.inl (fun h₃ =>
      Or.inr (fun v => (F4.rec h₀ h₁ h₂ h₃ :
        ∀ x y z, Not (T ⟨x, y, z⟩)) v.x v.y v.z)))))

/-- A linear subspace contains a vector outside a given one, or lies inside it, when membership
is decided for both. -/
private theorem outside_or_inside {S T : V3 → Prop} (hS : ∀ v, Or (S v) (Not (S v)))
    (hT : ∀ v, Or (T v) (Not (T v))) :
    Or (Exists fun v => And (S v) (Not (T v))) (∀ v, S v → T v) :=
  (exists_or_forall_not (T := fun v => And (S v) (Not (T v))) (fun v => (hS v).elim
    (fun s => (hT v).elim (fun t => Or.inr (fun e => e.right t))
      (fun t => Or.inl (And.intro s t)))
    (fun s => Or.inr (fun e => s e.left)))).elim Or.inl
    (fun none => Or.inr (fun v s => (hT v).elim id (fun t => False.elim (none v (And.intro s t)))))

private theorem pair_ne {a v : V3} (h : Eq (a.pair v) .one) : Not (Eq v .zero) := fun e =>
  F4.zero_ne_one (((congrArg a.pair e).trans (V3.pair_zero a)).symm.trans h)

/-- Two columns and two rows that are dual to each other give a projection. -/
private theorem two_idempotent {p a q b : V3} (ap : Eq (a.pair p) .one)
    (aq : Eq (a.pair q) .zero) (bp : Eq (b.pair p) .zero) (bq : Eq (b.pair q) .one) :
    let R := (outer p a).add (outer q b)
    And (Eq (R.mul R) R) (And (Eq (R.act p) p) (Eq (R.act q) q)) :=
  let R := (outer p a).add (outer q b)
  have value (v : V3) : Eq (R.act v) ((V3.smul (a.pair v) p).add (V3.smul (b.pair v) q)) :=
    (add_act _ _ v).trans (Eq.map₂ V3.add (outer_act p a v) (outer_act q b v))
  have coefficients {v : V3} {c d : F4} (hc : Eq (a.pair v) c) (hd : Eq (b.pair v) d) :
      Eq (R.act v) ((V3.smul c p).add (V3.smul d q)) :=
    (value v).trans (Eq.map₂ (fun s t => (V3.smul s p).add (V3.smul t q)) hc hd)
  have Rp : Eq (R.act p) p := (coefficients ap bp).trans (V3.add_zero p)
  have Rq : Eq (R.act q) q := coefficients aq bq
  And.intro (idempotent_of_act (fun v => (congrArg R.act (value v)).trans ((act_add R _ _).trans
    ((Eq.map₂ V3.add ((act_smul R _ p).trans (congrArg (V3.smul _) Rp))
      ((act_smul R _ q).trans (congrArg (V3.smul _) Rq))).trans (value v).symm))))
    (And.intro Rp Rq)

/-- Every linear subspace with decided membership is the image of a projection. -/
theorem exists_projection_of_linear {S : V3 → Prop} (linear : IsLinear S)
    (decided : ∀ v, Or (S v) (Not (S v))) :
    Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v))) :=
  have sum := linear.right.left
  have multiple := linear.right.right
  have finish {P : M3} (hP : Eq (P.mul P) P) (above : ∀ v, S v → InImage P v)
      (below : ∀ v, S (P.act v)) :
      Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v))) :=
    Exists.intro P (And.intro hP (fun v => Iff.intro (above v)
      (fun h => h.elim (fun u hu => Eq.subst (motive := S) hu (below u)))))
  have fixed {P : M3} (hP : Eq (P.mul P) P) (v : V3) : Or (InImage P v) (Not (InImage P v)) :=
    (V3.em (P.act v) v).elim (fun e => Or.inl (Exists.intro v e))
      (fun e => Or.inr (fun h => e ((inImage_iff hP v).mp h)))
  have next {P : M3} (hP : Eq (P.mul P) P) (below : ∀ v, S (P.act v)) :
      Or (Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v))))
        (Exists (fun q => And (S q) (And (Not (Eq q .zero)) (Eq (P.act q) .zero)))) :=
    (outside_or_inside decided (fixed hP)).elim
      (fun h => Or.inr (h.elim (fun v hv => Exists.intro (P.neg.act v) (And.intro
        (Eq.subst (motive := S) (neg_act hP v).symm (sum _ _ hv.left (below v)))
        (And.intro (fun e => hv.right (Exists.intro v
          (V3.eq_of_add_eq_zero ((neg_act hP v).symm.trans e)).symm)) (act_neg_act hP v))))))
      (fun h => Or.inl (finish hP h below))
  (next (P := .zero) (idempotent_of_act (fun _ => rfl)) (fun _ => linear.left)).elim id
    (fun h => h.elim (fun p hp => (V3.exists_pair_eq_one hp.right.left).elim (fun a pa =>
      have ap : Eq (a.pair p) .one := (V3.pair_comm _ _).trans pa
      (next (P := outer p a) (outer_idempotent ap) (fun v => Eq.subst (motive := S)
        (outer_act p a v).symm (multiple _ p hp.left))).elim id
        (fun h => h.elim (fun q hq => (V3.exists_pair_eq_one hq.right.left).elim (fun b' qb =>
          have aq : Eq (a.pair q) .zero := (smul_eq_zero ((outer_act p a q).symm.trans
            hq.right.right)).elim id (fun e => False.elim (hp.right.left e))
          let b := b'.add (V3.smul (b'.pair p) a)
          have value (v : V3) : Eq (b.pair v) ((b'.pair v).add ((b'.pair p).mul (a.pair v))) :=
            (V3.add_pair _ _ v).trans (congrArg (F4.add _) (V3.smul_pair _ _ _))
          have bp : Eq (b.pair p) .zero := (value p).trans ((congrArg (F4.add (b'.pair p))
            ((congrArg (F4.mul _) ap).trans (F4.mul_one _))).trans (F4.add_self _))
          have bq : Eq (b.pair q) .one := (value q).trans (Eq.map₂ F4.add
            ((V3.pair_comm _ _).trans qb) ((congrArg (F4.mul _) aq).trans (F4.mul_zero _)))
          let R := (outer p a).add (outer q b)
          have hR := two_idempotent ap aq bp bq
          have inside (v : V3) : S (R.act v) := Eq.subst (motive := S)
            ((add_act _ _ v).trans (Eq.map₂ V3.add (outer_act p a v) (outer_act q b v))).symm
            (sum _ _ (multiple _ p hp.left) (multiple _ q hq.left))
          (next hR.left inside).elim id (fun h => h.elim (fun r hr =>
            have omitted {v : V3} (hv : Eq (R.act v) v) : Eq (R.neg.act v) .zero :=
              (congrArg R.neg.act hv.symm).trans (neg_act_act hR.left v)
            have Np := omitted hR.right.left
            have Nq := omitted hR.right.right
            have Nr : Eq (R.neg.act r) r := (neg_act hR.left r).trans
              ((congrArg (V3.add r) hr.right.right).trans (V3.add_zero r))
            have whole (inside' : ∀ v, S (R.neg.act v)) :
                Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v))) :=
              finish (P := one) (one_mul one) (fun v _ => Exists.intro v (one_act v))
                (fun v => Eq.subst (motive := S)
                  (((congrArg (fun t => V3.add t (R.act v)) (neg_act hR.left v)).trans
                    (V3.add_add_self v _)).trans (one_act v).symm)
                  (sum _ _ (inside' v) (inside v)))
            NormalForm.rec (motive := fun N _ => Eq (N.act p) .zero → Eq (N.act q) .zero →
                Eq (N.act r) r → ((∀ v, S (N.act v)) →
                  Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v)))) →
                Exists (fun P : M3 => And (Eq (P.mul P) P) (∀ v, Iff (S v) (InImage P v))))
              (fun _ _ e _ => False.elim (hr.right.left e.symm))
              (fun e _ _ _ => False.elim (hp.right.left ((one_act p).symm.trans e)))
              (fun s c _ _ _ e use => use (fun v =>
                have hs : Eq r (V3.smul (c.pair r) s) := e.symm.trans (outer_act s c r)
                have c₀ : Not (Eq (c.pair r) .zero) := fun z => hr.right.left
                  (hs.trans (congrArg (fun t => V3.smul t s) z))
                Eq.subst (motive := S) (outer_act s c v).symm (multiple _ s
                  (Eq.subst (motive := S) ((V3.smul_eq_iff c₀ s r).mp hs.symm).symm
                    (multiple _ r hr.left)))))
              (fun k c _ ep eq _ _ =>
                have along {v : V3} (e : Eq ((plane k c).act v) .zero) :
                    Eq v (V3.smul (c.pair v) k) :=
                  V3.eq_of_add_eq_zero ((plane_act k c v).symm.trans e)
                have pk := (congrArg b.pair (along ep)).trans (V3.pair_smul _ _ _)
                have qk := (congrArg b.pair (along eq)).trans (V3.pair_smul _ _ _)
                False.elim (((F4.mul_eq_zero_iff _ _).mp (pk.symm.trans bp)).elim
                  (fun e => hp.right.left ((along ep).trans (congrArg (fun t => V3.smul t k) e)))
                  (fun e => F4.zero_ne_one ((((congrArg (F4.mul (c.pair q)) e).trans
                    (F4.mul_zero _)).symm.trans qk.symm).trans bq))))
              (normalForm_of_idempotent (neg_idempotent hR.left)) Np Nq Nr whole))))))))

/-- Every linear subspace of the three-dimensional space over the field with four elements,
with decided membership, is the image of exactly one of the forty-four chosen projections. -/
theorem Subspace.exists_unique_of_linear {S : V3 → Prop} (linear : IsLinear S)
    (decided : ∀ v, Or (S v) (Not (S v))) :
    Exists (fun U : Subspace => And (∀ v, Iff (S v) (InImage U.projection v))
      (∀ V : Subspace, (∀ v, Iff (S v) (InImage V.projection v)) → Eq V U)) :=
  (exists_projection_of_linear linear decided).elim (fun _ hP =>
    (exists_unique_image hP.left).elim (fun U hU => Exists.intro U (And.intro
      (fun v => (hP.right v).trans (hU.left v))
      (fun V hV => hU.right V (fun v => (hP.right v).symm.trans (hV v))))))

/-- The image of every matrix is a linear subspace. -/
theorem isLinear_image (X : M3) : IsLinear (InImage X) :=
  And.intro (Exists.intro .zero (act_zero X)) (And.intro
    (fun _ _ hu hv => hu.elim (fun s hs => hv.elim (fun t ht => Exists.intro (s.add t)
      ((act_add X s t).trans (Eq.map₂ V3.add hs ht)))))
    (fun c _ hv => hv.elim (fun s hs => Exists.intro (V3.smul c s)
      ((act_smul X c s).trans (congrArg (V3.smul c) hs)))))

end Omega.F4Subspace
