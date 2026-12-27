/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Matrix.F4Subspace.Subspaces

/-!
Omega original.

Every projection of the three-dimensional space over the field with four elements is zero, one,
the projection onto a line given by a column and a row, or the complement of such a projection.
So the forty-four chosen projections represent the image of every projection exactly once.
-/

noncomputable section

@[expose] public section

namespace Omega.F4Subspace

open M3

/-- The cross product; its pairing with a row is the determinant of the three rows. -/
def cross (a b : V3) : V3 :=
  ⟨(a.y.mul b.z).add (a.z.mul b.y), (a.z.mul b.x).add (a.x.mul b.z),
    (a.x.mul b.y).add (a.y.mul b.x)⟩

/-- The rows chosen for two lines, completed to a basis of rows, and its dual basis. -/
private def completes (l m : Line) : Bool :=
  let a := traceRow l.direction
  let b := traceRow m.direction
  let v := cross a b
  let t := traceRow v
  ((F4.beq (a.pair v) .zero).and (F4.beq (b.pair v) .zero)).and ((F4.beq (t.pair v) .one).and
    (M3.beq (((outer (cross b t) a).add (outer (cross t a) b)).add (outer v t)) one))

private theorem completes_of_ne (l m : Line) : Or (Eq l m) (Eq (completes l m) .true) :=
  have table : ∀ l m, Or (Eq (V3.beq l.direction m.direction) .true)
      (Eq (completes l m) .true) := fun l m =>
    have h := Line.of_all (Line.of_all (f := fun l => Line.all (fun m =>
      (V3.beq l.direction m.direction).or (completes l m))) rfl l) m
    Bool.rec (motive := fun t => Eq (t.or (completes l m)) .true →
      Or (Eq t .true) (Eq (completes l m) .true)) Or.inr (fun _ => Or.inl rfl)
      (V3.beq l.direction m.direction) h
  (table l m).elim (fun h => Or.inl ((lineOf_smul l (fun e => F4.zero_ne_one e.symm)).symm.trans
    ((congrArg lineOf ((V3.beq_eq_true_iff _ _).mp h)).trans
      (lineOf_smul m (fun e => F4.zero_ne_one e.symm))))) Or.inr

/-- The columns on which two rows that are nonzero and not proportional both vanish are exactly
the multiples of one nonzero column. -/
theorem exists_common_zero {a b : V3} (ha : Not (Eq a .zero)) (hb : Not (Eq b .zero))
    (apart : Not (Proportional a b)) :
    Exists (fun v => And (Not (Eq v .zero)) (∀ x, Iff
      (And (Eq (a.pair x) .zero) (Eq (b.pair x) .zero)) (Exists (fun c => Eq x (V3.smul c v))))) :=
  let l := lineOfRow a
  let m := lineOfRow b
  let a' := traceRow l.direction
  let b' := traceRow m.direction
  let c := a.pair l.direction
  let d := b.pair m.direction
  have ha' : Eq a (V3.smul c a') := eq_smul_traceRow a
  have hb' : Eq b (V3.smul d b') := eq_smul_traceRow b
  have hc : Not (Eq c .zero) := fun e => ha (ha'.trans (congrArg (fun t => V3.smul t a') e))
  have hd : Not (Eq d .zero) := fun e => hb (hb'.trans (congrArg (fun t => V3.smul t b') e))
  have back := (V3.smul_eq_iff hd b' b).mp hb'.symm
  have ne : Not (Eq l m) := fun e => apart (Exists.intro (c.mul d.inv) (And.intro
    (fun z => ((F4.mul_eq_zero_iff _ _).mp z).elim hc (fun z' => F4.zero_ne_one
      ((congrArg (fun t => F4.mul t d) z').symm.trans (V3.inv_mul hd))))
    (ha'.trans ((congrArg (fun l => V3.smul c (traceRow (Line.direction l))) e).trans
      ((congrArg (V3.smul c) back).trans (V3.smul_smul _ _ _))))))
  have check := (completes_of_ne l m).elim (fun e => False.elim (ne e)) id
  have parts := (BinaryCochain.and_eq_true_iff _ _).mp check
  have zeros := (BinaryCochain.and_eq_true_iff _ _).mp parts.left
  have rest := (BinaryCochain.and_eq_true_iff _ _).mp parts.right
  let v := cross a' b'
  let t := traceRow v
  have av : Eq (a'.pair v) .zero := (F4.beq_eq_true_iff _ _).mp zeros.left
  have bv : Eq (b'.pair v) .zero := (F4.beq_eq_true_iff _ _).mp zeros.right
  have tv : Eq (t.pair v) .one := (F4.beq_eq_true_iff _ _).mp rest.left
  have sum := (M3.beq_eq_true_iff _ _).mp rest.right
  have expand (x : V3) : Eq (((V3.smul (a'.pair x) (cross b' t)).add
      (V3.smul (b'.pair x) (cross t a'))).add (V3.smul (t.pair x) v)) x :=
    ((add_act _ _ x).trans (Eq.map₂ V3.add ((add_act _ _ x).trans (Eq.map₂ V3.add
      (outer_act _ _ x) (outer_act _ _ x))) (outer_act _ _ x))).symm.trans
      ((congrArg (fun X => act X x) sum).trans (one_act x))
  have scaled {r r' : V3} {s : F4} (hr : Eq r (V3.smul s r')) (x : V3) :
      Eq (r.pair x) (s.mul (r'.pair x)) :=
    (congrArg (fun r => V3.pair r x) hr).trans (V3.smul_pair _ _ _)
  Exists.intro v (And.intro
    (fun e => F4.zero_ne_one (((congrArg t.pair e).trans (V3.pair_zero t)).symm.trans tv))
    (fun x => Iff.intro
      (fun h =>
        have hx : Eq (a'.pair x) .zero :=
          ((F4.mul_eq_zero_iff _ _).mp ((scaled ha' x).symm.trans h.left)).elim
            (fun e => False.elim (hc e)) id
        have hy : Eq (b'.pair x) .zero :=
          ((F4.mul_eq_zero_iff _ _).mp ((scaled hb' x).symm.trans h.right)).elim
            (fun e => False.elim (hd e)) id
        Exists.intro (t.pair x) ((expand x).symm.trans (congrArg (fun y => V3.add y _)
          (Eq.map₂ (fun r s => V3.add (V3.smul r (cross b' t)) (V3.smul s (cross t a')))
            hx hy))))
      (fun h => h.elim (fun e he =>
        have vanish {r r' : V3} {s : F4} (hr : Eq r (V3.smul s r')) (hv : Eq (r'.pair v) .zero) :
            Eq (r.pair x) .zero :=
          (congrArg r.pair he).trans ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul e)
            ((scaled hr v).trans ((congrArg (F4.mul s) hv).trans (F4.mul_zero s)))).trans
              (F4.mul_zero e)))
        And.intro (vanish ha' av) (vanish hb' bv)))))

/-- A nonzero matrix has a nonzero value. -/
theorem exists_act_ne_zero {X : M3} (h : Not (Eq X .zero)) :
    Exists (fun v => Not (Eq (X.act v) .zero)) :=
  Or.elim (V3.em (X.act .e₁) .zero)
    (fun h₁ => Or.elim (V3.em (X.act .e₂) .zero)
      (fun h₂ => Or.elim (V3.em (X.act .e₃) .zero)
        (fun h₃ =>
          have row (r : V3) (f : V3 → F4) (hr : ∀ v, Eq (f (X.act v)) (r.pair v))
              (hz : Eq (f .zero) .zero) : Eq r .zero :=
            have entry {e : V3} (he : Eq (X.act e) .zero) : Eq (r.pair e) .zero :=
              (hr e).symm.trans ((congrArg f he).trans hz)
            V3.ext ((V3.pair_e₁ r).symm.trans (entry h₁)) ((V3.pair_e₂ r).symm.trans (entry h₂))
              ((V3.pair_e₃ r).symm.trans (entry h₃))
          False.elim (h (M3.ext (row X.row₁ V3.x (fun _ => rfl) rfl)
            (row X.row₂ V3.y (fun _ => rfl) rfl) (row X.row₃ V3.z (fun _ => rfl) rfl))))
        (fun h₃ => Exists.intro .e₃ h₃))
      (fun h₂ => Exists.intro .e₂ h₂))
    (fun h₁ => Exists.intro .e₁ h₁)

private theorem ne_zero_of_pair {a v : V3} (h : Eq (a.pair v) .one) : Not (Eq a .zero) :=
  fun e => F4.zero_ne_one ((congrArg (fun r => V3.pair r v) e).symm.trans h)

private theorem line_of_image {R : M3} (hR : Eq (R.mul R) R) {p k f : V3}
    (hp : Eq (R.act p) p) (p₀ : Not (Eq p .zero)) (hk : Eq (R.act k) .zero)
    (k₀ : Not (Eq k .zero)) (f₀ : Not (Eq f .zero)) (fp : Eq (f.pair p) .zero)
    (fk : Eq (f.pair k) .zero) (image : ∀ v, Eq (f.pair (R.act v)) .zero) :
    Exists (fun a => And (Eq (a.pair p) .one) (Eq R (outer p a))) :=
  (V3.exists_pair_eq_one p₀).elim (fun h ph => (V3.exists_pair_eq_one k₀).elim (fun h' kh =>
    let u := rowMul h' R.neg
    have uk : Eq (u.pair k) .one := (rowMul_pair _ _ k).trans ((congrArg h'.pair
      ((neg_act hR k).trans ((congrArg (V3.add k) hk).trans (V3.add_zero k)))).trans
        ((V3.pair_comm _ _).trans kh))
    have uR (v : V3) : Eq (u.pair (R.act v)) .zero := (rowMul_pair _ _ _).trans
      ((congrArg h'.pair (neg_act_act hR v)).trans (V3.pair_zero _))
    have apart : Not (Proportional f u) := fun fu => fu.elim (fun c hc => hc.left
      ((((congrArg (fun r => V3.pair r k) hc.right).trans (V3.smul_pair _ _ _)).trans
        ((congrArg (F4.mul c) uk).trans (F4.mul_one c))).symm.trans fk))
    (exists_common_zero f₀ (ne_zero_of_pair uk) apart).elim (fun w hw =>
      have up : Eq (u.pair p) .zero := (congrArg u.pair hp.symm).trans (uR p)
      ((hw.right p).mp (And.intro fp up)).elim (fun c hc =>
        have c₀ : Not (Eq c .zero) := fun e => p₀ (hc.trans (congrArg (fun t => V3.smul t w) e))
        have back := (V3.smul_eq_iff c₀ w p).mp hc.symm
        have hp₁ : Eq (h.pair p) .one := (V3.pair_comm _ _).trans ph
        Exists.intro (rowMul h R) (And.intro
          ((rowMul_pair _ _ p).trans ((congrArg h.pair hp).trans hp₁))
          (ext_act (fun v =>
            ((hw.right (R.act v)).mp (And.intro (image v) (uR v))).elim (fun d hd =>
              have multiple : Eq (R.act v) (V3.smul (d.mul c.inv) p) :=
                hd.trans ((congrArg (V3.smul d) back).trans (V3.smul_smul _ _ _))
              have value : Eq ((rowMul h R).pair v) (d.mul c.inv) :=
                (rowMul_pair _ _ v).trans ((congrArg h.pair multiple).trans
                  ((V3.pair_smul _ _ _).trans ((congrArg (F4.mul _) hp₁).trans (F4.mul_one _))))
              multiple.trans ((congrArg (fun t => V3.smul t p) value.symm).trans
                (outer_act _ _ v).symm)))))))))

/-- Every projection is in normal form. -/
theorem normalForm_of_idempotent {P : M3} (hP : Eq (P.mul P) P) : NormalForm P :=
  have transport {X : M3} (e : Eq P X) (h : NormalForm X) : NormalForm P :=
    Eq.subst (motive := NormalForm) e.symm h
  Or.elim (M3.em P .zero) (fun e => transport e .zero) (fun P₀ =>
    Or.elim (M3.em P .one) (fun e => transport e .one) (fun P₁ =>
      have N₀ : Not (Eq P.neg .zero) := fun e => P₁ ((neg_neg P).symm.trans
        ((congrArg M3.neg e).trans rfl))
      (exists_act_ne_zero P₀).elim (fun w hw => (exists_act_ne_zero N₀).elim (fun w' hw' =>
        let p := P.act w
        let k := P.neg.act w'
        have hN := neg_idempotent hP
        have hp : Eq (P.act p) p := act_act hP w
        have hk : Eq (P.act k) .zero := act_neg_act hP w'
        have apart : Not (Proportional p k) := fun pk => pk.elim (fun c hc => hw
          (hp.symm.trans ((congrArg P.act hc.right).trans ((act_smul _ _ _).trans
            ((congrArg (V3.smul c) hk).trans (V3.smul_zero c))))))
        (exists_common_zero hw hw' apart).elim (fun f hf =>
          have zeros := (hf.right f).mpr (Exists.intro .one (V3.one_smul f).symm)
          have fp : Eq (f.pair p) .zero := (V3.pair_comm _ _).trans zeros.left
          have fk : Eq (f.pair k) .zero := (V3.pair_comm _ _).trans zeros.right
          have row := (hf.right (rowMul f P)).mp (And.intro
            ((V3.pair_comm _ _).trans ((rowMul_pair _ _ p).trans ((congrArg f.pair hp).trans fp)))
            ((V3.pair_comm _ _).trans ((rowMul_pair _ _ k).trans ((congrArg f.pair hk).trans
              (V3.pair_zero f)))))
          row.elim (fun c hc =>
            have value (v : V3) : Eq (f.pair (P.act v)) (c.mul (f.pair v)) :=
              (rowMul_pair f P v).symm.trans ((congrArg (fun r => V3.pair r v) hc).trans
                (V3.smul_pair _ _ _))
            have square : Eq (c.mul c) c := (V3.exists_pair_eq_one hf.left).elim (fun v hv =>
              have once : Eq (f.pair (P.act v)) c :=
                (value v).trans ((congrArg (F4.mul c) hv).trans (F4.mul_one c))
              ((value _).trans (congrArg (F4.mul c) once)).symm.trans
                ((congrArg f.pair (act_act hP v)).trans once))
            ((F4.mul_self_eq_self_iff c).mp square).elim
              (fun c₀ => (line_of_image hP hp hw hk hw' hf.left fp fk (fun v =>
                (value v).trans (congrArg (fun t => F4.mul t (f.pair v)) c₀))).elim
                (fun a ha => transport ha.right (.point p a ha.left)))
              (fun c₁ => (line_of_image hN (act_act hN w') hw' (neg_act_act hP w) hw hf.left
                fk fp (fun v => (congrArg f.pair (neg_act hP v)).trans ((V3.pair_add _ _ _).trans
                  ((congrArg (F4.add (f.pair v)) ((value v).trans
                    (congrArg (fun t => F4.mul t (f.pair v)) c₁))).trans (F4.add_self _))))).elim
                (fun a ha => transport ((neg_neg P).symm.trans ((congrArg M3.neg ha.right).trans
                  (neg_outer ha.left))) (.plane k a ha.left)))))))))

/-- A matrix is a projection exactly when it is in normal form. -/
theorem idempotent_iff_normalForm (P : M3) : Iff (Eq (P.mul P) P) (NormalForm P) :=
  Iff.intro normalForm_of_idempotent NormalForm.idempotent

/-- The image of every projection is the image of exactly one of the forty-four chosen
projections. -/
theorem Subspace.exists_unique_image {P : M3} (h : Eq (P.mul P) P) :
    Exists (fun U : Subspace => And (Subspace.SameImage P U.projection)
      (∀ V : Subspace, Subspace.SameImage P V.projection → Eq V U)) :=
  Subspace.exists_unique_sameImage (normalForm_of_idempotent h)

end Omega.F4Subspace
