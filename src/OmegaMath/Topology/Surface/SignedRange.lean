/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.SignedMultigraph
public import OmegaMath.Topology.Surface.Curl

/-!
Omega original.

Which face functions are signed curls away from a set of removed faces. A class without removed
faces must have an even sum, and sum zero after any orientation; a class with a removed face
imposes nothing.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Bool)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The class of `q` contains no face of `S`. -/
def Avoids (S : F → Prop) (q : F) : Prop := ∀ f, M.Linked q f → Not (S f)

/-- Every linked class contains a face of `S` or avoids `S`. -/
def MeetsOrAvoids (S : F → Prop) : Prop :=
  ∀ q, Or (Exists (fun f => And (M.Linked q f) (S f))) (M.Avoids S q)

/-- Off the faces of `S` the face function agrees with some signed curl. -/
def IsCurlOff (S : F → Prop) (v : F → A) : Prop :=
  Exists (fun c : E → A => ∀ f, Not (S f) → G.eqv (M.signedCurl G sign c f) (v f))

/-- When a Boolean test decides which faces lie in `S`, every linked class contains a face of `S`
or avoids `S`. -/
theorem meetsOrAvoids_of_test (faces : Enumeration F) (S : F → Bool) :
    M.MeetsOrAvoids (fun f => Eq (S f) .true) := fun q =>
  (faces.search (fun f => Bool.and (M.linkedTest q f) (S f))).elim
    (fun found => Or.inl (found.elim (fun f t =>
      have both := (BinaryCochain.and_eq_true_iff _ _).mp t
      Exists.intro f (And.intro ((M.linkedTest_iff q f).mp both.left) both.right))))
    (fun none => Or.inr (fun f link t => Bool.ne_false_of_eq_true
      ((BinaryCochain.and_eq_true_iff _ _).mpr
        (And.intro ((M.linkedTest_iff q f).mpr link) t)) (none f)))

/-- On a connected surface with a named face in `S`, every linked class contains a face of `S`. -/
theorem meetsOrAvoids_of_connected {S : F → Prop} (conn : ∀ f g, M.Linked f g) {f₀ : F}
    (removed : S f₀) : M.MeetsOrAvoids S :=
  fun q => Or.inl (Exists.intro f₀ (And.intro (conn q f₀) removed))

variable {G} (law : G.CommLaws)
include law

/-- Off the faces of `S`, the signed curls form a subgroup. -/
theorem isCurlOff_isSubgroup (S : F → Prop) :
    (G.functionsOn (fun f => Not (S f))).IsSubgroup (M.IsCurlOff sign G S) :=
  (law.pointwise E).range_isSubgroup (law.functionsOn _)
    (And.intro (fun _ _ h f _ => (M.signedCurl_isHom law sign).congr h f)
      (fun c d f _ => (M.signedCurl_isHom law sign).map_add c d f))

/-- A chain of signed faces carries an edge function whose signed curl sits at its two ends. -/
theorem exists_signed_transport (x : A) {p q : Prod F Bool} (h : (M.cover sign).Linked p q) :
    Exists (fun c : E → A => ∀ k, G.eqv (M.signedCurl G sign c k)
      (G.sub (G.single M.test p.fst (G.signed p.snd x) k)
        (G.single M.test q.fst (G.signed q.snd x) k))) :=
  have hom := M.signedCurl_isHom law sign
  have edges := law.pointwise E
  have faces := law.pointwise F
  let P (p q : Prod F Bool) : Prop := Exists (fun c : E → A => ∀ k,
    G.eqv (M.signedCurl G sign c k) (G.sub (G.single M.test p.fst (G.signed p.snd x) k)
      (G.single M.test q.fst (G.signed q.snd x) k)))
  Linked.rec (motive := fun p q _ => P p q)
    (fun e => Exists.intro (G.single M.edges.test e.fst (G.signed e.snd x)) (fun k =>
      law.trans (M.signedCurl_single law sign e.fst (G.signed e.snd x) k)
        (law.sub_congr (law.refl _) (law.pick_congr _ (law.signed_signed _ _ x)))))
    (fun _ => Exists.intro (G.pointwise E).zero (fun k =>
      law.trans (hom.map_zero edges faces k) (law.symm (law.sub_self _))))
    (fun {p q : Prod F Bool} _ (ih : P p q) => ih.elim (fun c e =>
      Exists.intro ((G.pointwise E).neg c) (fun k =>
        law.trans (hom.map_neg edges faces c k)
          (law.trans (law.neg_congr (e k)) (law.neg_sub _ _)))))
    (fun {p q r : Prod F Bool} _ _ (ih : P p q) (ih' : P q r) => ih.elim (fun c e =>
      ih'.elim (fun d e' => Exists.intro ((G.pointwise E).add c d) (fun k =>
        law.trans (hom.map_add c d k)
          (law.trans (law.add_congr (e k) (e' k)) (law.sub_add_sub _ _ _)))))) h

/-- The signed sum of a signed curl over a linked class, written edge by edge. -/
theorem classSum_signedCurl (faces : Enumeration F) (q : F) (ε : F → Bool) (c : E → A) :
    G.eqv (M.classSum G faces q (fun f => G.signed (ε f) (M.signedCurl G sign c f)))
      (G.sum M.edges.list (fun e => G.pick (M.linkedTest q (M.source e))
        (G.sub (G.signed (ε (M.source e)) (c e))
          (G.signed (BooleanColoringParity.xor (ε (M.target e)) (sign e)) (c e))))) :=
  law.trans
    (M.sum_hom_signedCurl law law faces sign
      (fun f => (law.signed_isHom (ε f)).comp law (law.pick_isHom (M.linkedTest q f))) c)
    (law.sum_congr _ (fun e => law.trans
      (law.sub_congr (law.refl _)
        (law.trans (law.of_eq (congrArg (fun b => G.pick b _)
            (M.linkedTest_congr q (.edge e)).symm))
          (law.pick_congr _ (law.signed_signed _ _ (c e)))))
      (law.symm ((law.pick_isHom _).map_sub law law _ _))))

/-- If a face function is a signed curl off `S`, then on every class without removed faces its sum
is a double, and its sum after any orientation is zero. -/
theorem totals_of_isCurlOff (faces : Enumeration F) (S : F → Prop) {v : F → A}
    (h : M.IsCurlOff sign G S v) {q : F} (avoids : M.Avoids S q) :
    And (G.IsDouble (M.classSum G faces q v))
      (∀ ε, M.Orients sign q ε →
        G.eqv (M.classSum G faces q (fun f => G.signed (ε f) (v f))) G.zero) :=
  h.elim (fun c e =>
    have replace (ε : F → Bool) := law.trans
      (M.classSum_congr law faces q (fun f link =>
        law.signed_congr (ε f) (law.symm (e f (avoids f link)))))
      (M.classSum_signedCurl sign law faces q ε c)
    And.intro
      (law.isDouble_isSubgroup.left _ _ (law.symm (replace (fun _ => .false)))
        (law.isDouble_isSubgroup.sum _ (fun d => law.isDouble_isSubgroup.pick _
          (law.isDouble_sub_signed _ (c d)))))
      (fun ε orients => law.trans (replace ε) (law.sum_zero _ (fun d =>
        law.trans (law.pick_congr_of (fun t => (law.sub_eq_zero_iff _ _).mpr
          (law.of_eq (congrArg (fun s => G.signed s (c d))
            ((orients d ((M.linkedTest_iff _ _).mp t)).trans (BinaryCochain.xor_comm _ _))))))
          (law.pick_zero _)))))

/-- A face function is a signed curl off `S` as soon as every representative of a class without
removed faces has sum zero for some orientation, or has no orientation and an even sum. -/
theorem isCurlOff_of_totals (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    (v : F → A)
    (h : ∀ q, Eq (M.representative q) q → M.Avoids S q →
      Or (Exists (fun ε => And (M.Orients sign q ε)
          (G.eqv (M.classSum G faces q (fun f => G.signed (ε f) (v f))) G.zero)))
        (And (Not (M.Orientable sign q)) (G.IsDouble (M.classSum G faces q v)))) :
    M.IsCurlOff sign G S v :=
  let H := G.functionsOn (fun f => Not (S f))
  have curls : H.IsSubgroup (M.IsCurlOff sign G S) := M.isCurlOff_isSubgroup sign law S
  let r (f : F) : Bool := M.relativeSign sign f (M.representative f)
  let y (f : F) : A := G.signed (r f) (v f)
  let total (g : F) : A := M.classSum G faces g y
  let moved (f k : F) : A := G.sub (G.single M.test f (v f) k)
    (G.single M.test (M.representative f) (y f) k)
  let rest (g k : F) : A := G.pick (M.test.same (M.representative g) g)
    (G.single M.test g (total g) k)
  have zeroCurl {w : F → A} (z : ∀ k, G.eqv (w k) G.zero) : M.IsCurlOff sign G S w :=
    curls.left H.zero w (fun k _ => law.symm (z k)) curls.right.left
  have movedCurl (f : F) : M.IsCurlOff sign G S (moved f) :=
    (M.exists_signed_transport sign law (v f)
      (M.linked_relativeSign sign (M.linked_representative f))).elim
      (fun c e => Exists.intro c (fun k _ => e k))
  have atRepresentative (g : F) (root : Eq (M.representative g) g) :
      M.IsCurlOff sign G S (G.single M.test g (total g)) :=
    (cases g).elim
      (fun meets => meets.elim (fun _ hf => (M.exists_cover sign hf.left).elim (fun _ link =>
        (M.exists_signed_transport sign law (total g) link).elim (fun c e =>
          Exists.intro c (fun k out => law.trans (e k)
            (law.trans (law.sub_congr (law.refl _) (law.of_eq (congrArg (fun b => G.pick b _)
              (M.test.of_ne (fun same => out
                (Eq.subst (motive := S) same hf.right))))))
              (law.sub_zero _)))))))
      (fun avoids => (h g root avoids).elim
        (fun oriented => oriented.elim (fun ε hε =>
          have factor : G.eqv (total g)
              (G.signed (ε g) (M.classSum G faces g (fun f => G.signed (ε f) (v f)))) :=
            law.trans
              (M.classSum_congr law faces g (fun f link =>
                have target : Eq (M.representative f) g :=
                  ((M.linked_iff g f).mp link).symm.trans root
                have value : Eq (r f) (BooleanColoringParity.xor (ε g) (ε f)) :=
                  (Orients.relativeSign_eq M sign hε.left link (M.linked_representative f)).trans
                    (congrArg (fun g => BooleanColoringParity.xor (ε g) (ε f)) target)
                law.trans (law.of_eq (congrArg (fun s => G.signed s (v f)) value))
                  (law.symm (law.signed_signed (ε g) (ε f) (v f)))))
              (law.symm (M.map_classSum law law (law.signed_isHom (ε g)) faces g _))
          zeroCurl (fun _ => law.trans (law.pick_congr _ (law.trans factor
            (law.trans (law.signed_congr _ hε.right) (law.signed_zero _)))) (law.pick_zero _))))
        (fun none =>
          have even : G.IsDouble (total g) :=
            law.isDouble_isSubgroup.left
              (G.sub (M.classSum G faces g v)
                (M.classSum G faces g ((G.pointwise F).sub v y))) _
              (law.trans (law.sub_congr (law.refl _)
                ((M.classSum_isHom law faces g).map_sub (law.pointwise F) law v y))
                (law.sub_sub_self _ _))
              (law.isDouble_isSubgroup.right.right.left _ _ none.right
                (law.isDouble_isSubgroup.right.right.right _
                  (law.isDouble_isSubgroup.sum _ (fun f => law.isDouble_isSubgroup.pick _
                    (law.isDouble_sub_signed (r f) (v f))))))
          even.elim (fun x hx =>
            (M.exists_signed_transport sign law x (M.linked_opposite sign none.left)).elim
              (fun c e => Exists.intro c (fun k _ => law.trans (e k)
                (law.trans (law.symm ((law.pick_isHom _).map_sub law law x (G.neg x)))
                  (law.pick_congr _ (law.trans (law.add_congr (law.refl x) (law.neg_neg x))
                    (law.symm hx)))))))))
  have restCurl (g : F) : M.IsCurlOff sign G S (rest g) :=
    (Bool.eq_false_or_eq_true (M.test.same (M.representative g) g)).symm.elim
      (fun f => zeroCurl (fun k => law.of_eq
        (congrArg (fun b => G.pick b (G.single M.test g (total g) k)) f)))
      (fun t => curls.left _ _
        (fun k _ => law.of_eq
          (congrArg (fun b => G.pick b (G.single M.test g (total g) k)) t).symm)
        (atRepresentative g ((M.test.same_iff _ _).mp t)))
  curls.left (H.add (H.sum faces.list moved) (H.sum faces.list rest)) v
    (fun k _ => law.trans
      (law.add_congr
        (law.trans (law.of_eq (G.sum_functionsOn _ faces.list moved k))
          (law.trans (law.sum_sub _ _ _) (law.sub_congr (law.sum_same' faces M.test k v)
            (M.sum_at_representatives law faces y k))))
        (law.trans (law.of_eq (G.sum_functionsOn _ faces.list rest k))
          (law.trans (law.sum_congr _ (fun _ => law.pick_comm _ _ _))
            (law.sum_same' faces M.test k (fun g =>
              G.pick (M.test.same (M.representative g) g) (total g))))))
      (law.sub_add_cancel (v k) _))
    (curls.right.right.left _ _ (curls.sum faces.list movedCurl) (curls.sum faces.list restCurl))

/-- Prescribed values off `S` are signed curls exactly when every class without removed faces has
an even sum, and sum zero after any orientation. Classes with a removed face impose nothing. -/
theorem isCurlOff_iff (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    (v : F → A) :
    Iff (M.IsCurlOff sign G S v)
      (∀ q, M.Avoids S q → And (G.IsDouble (M.classSum G faces q v))
        (∀ ε, M.Orients sign q ε →
          G.eqv (M.classSum G faces q (fun f => G.signed (ε f) (v f))) G.zero)) :=
  Iff.intro (fun h _ avoids => M.totals_of_isCurlOff sign law faces S h avoids)
    (fun h => M.isCurlOff_of_totals sign law faces S cases v (fun q _ avoids =>
      (M.orientable_or_not sign q).elim
        (fun o => o.elim (fun ε hε =>
          Or.inl (Exists.intro ε (And.intro hε ((h q avoids).right ε hε)))))
        (fun n => Or.inr (And.intro n (h q avoids).left))))

end Omega.Multigraph
