/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Topology.Surface.SignedRange

/-!
Omega original.

Second cohomology of a signed cell surface with removed faces, for every commutative coefficient
group. An orientable class without removed faces contributes its oriented sum, a non-orientable
one its sum modulo doubles, and a class with a removed face contributes nothing.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Bool)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The face `q` is the representative of an orientable class without faces of `S`. -/
def OrientableClass (S : F → Prop) (q : F) : Prop :=
  And (Eq (M.representative q) q) (And (M.Avoids S q) (M.Orientable sign q))

/-- The face `q` is the representative of a non-orientable class without faces of `S`. -/
def NonorientableClass (S : F → Prop) (q : F) : Prop :=
  And (Eq (M.representative q) q) (And (M.Avoids S q) (Not (M.Orientable sign q)))

/-- The face functions modulo those that agree off `S` with a signed curl. Since every function
supported on `S` is among the latter, this is the group of functions on the faces outside `S`
modulo the signed curls read there. -/
def secondCohomology (S : F → Prop) :
    GroupOps (F → A) (fun v w => M.IsCurlOff sign G S ((G.pointwise F).sub v w)) :=
  (G.pointwise F).quotient (M.IsCurlOff sign G S)

/-- One copy of the coefficients for each orientable class without removed faces, and one copy of
the coefficients modulo doubles for each non-orientable one. -/
def classValues (S : F → Prop) :
    GroupOps (Prod (F → A) (F → A)) (fun a b =>
      And (∀ q, M.OrientableClass sign S q → relation (a.fst q) (b.fst q))
        (∀ q, M.NonorientableClass sign S q → G.IsDouble (G.sub (a.snd q) (b.snd q)))) :=
  (G.functionsOn (M.OrientableClass sign S)).prod
    ((G.quotient G.IsDouble).functionsOn (M.NonorientableClass sign S))

/-- The sums of a face function over every class, after the orientation `ε q` and without it. -/
def totals (faces : Enumeration F) (ε : F → F → Bool) (v : F → A) : Prod (F → A) (F → A) :=
  ⟨fun q => M.classSum G faces q (fun f => G.signed (ε q f) (v f)),
    fun q => M.classSum G faces q v⟩

/-- The face function supported on representatives that has prescribed sums over the classes. -/
def spread (ε : F → F → Bool) (a : Prod (F → A) (F → A)) (f : F) : A :=
  G.pick (M.test.same (M.representative f) f)
    (Bool.rec (motive := fun _ => A) (a.snd f) (G.signed (ε f f) (a.fst f))
      (M.orientableTest sign f))

variable {G} (law : G.CommLaws)
include law

/-- The face functions that agree off `S` with a signed curl form a subgroup. -/
theorem isCurlOff_isSubgroup_pointwise (S : F → Prop) :
    (G.pointwise F).IsSubgroup (M.IsCurlOff sign G S) :=
  And.intro (fun _ _ h => (M.isCurlOff_isSubgroup sign law S).left _ _ (fun f _ => h f))
    (M.isCurlOff_isSubgroup sign law S).right

/-- Second cohomology satisfies the laws of a commutative group. -/
theorem secondCohomology_laws (S : F → Prop) : (M.secondCohomology sign G S).CommLaws :=
  (law.pointwise F).quotient _ (M.isCurlOff_isSubgroup_pointwise sign law S)

/-- The values on classes satisfy the laws of a commutative group. -/
theorem classValues_laws (S : F → Prop) : (M.classValues sign G S).CommLaws :=
  (law.functionsOn _).prod ((law.quotient _ law.isDouble_isSubgroup).functionsOn _)

/-- Taking the sums over all classes is a homomorphism. -/
theorem totals_isHom (faces : Enumeration F) (S : F → Prop) (ε : F → F → Bool) :
    (G.pointwise F).IsHom (M.classValues sign G S) (M.totals G faces ε) :=
  have oriented (q : F) : (G.pointwise F).IsHom G
      (fun v => M.classSum G faces q (fun f => G.signed (ε q f) (v f))) :=
    GroupOps.IsHom.comp (G := G.pointwise F) (H := G.pointwise F)
      (f := fun v f => G.signed (ε q f) (v f))
      (And.intro (fun _ _ h f => law.signed_congr _ (h f))
        (fun v w f => (law.signed_isHom (ε q f)).map_add (v f) (w f)))
      law (M.classSum_isHom law faces q)
  And.intro
    (fun _ _ h => And.intro (fun q _ => (oriented q).congr h)
      (fun q _ => law.quotient_of_eqv law.isDouble_isSubgroup
        ((M.classSum_isHom law faces q).congr h)))
    (fun v w => And.intro (fun q _ => (oriented q).map_add v w)
      (fun q _ => law.quotient_of_eqv law.isDouble_isSubgroup
        ((M.classSum_isHom law faces q).map_add v w)))

/-- A face function agrees off `S` with a signed curl exactly when its oriented sums vanish on
the orientable classes without removed faces and its sums are doubles on the non-orientable
ones. -/
theorem isCurlOff_iff_totals (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    {ε : F → F → Bool}
    (orients : ∀ q, M.OrientableClass sign S q → M.Orients sign q (ε q)) (v : F → A) :
    Iff (M.IsCurlOff sign G S v)
      ((M.classValues sign G S).eqv (M.totals G faces ε v) (M.classValues sign G S).zero) :=
  have half (x : A) : Iff (G.IsDouble x) (G.IsDouble (G.sub x G.zero)) :=
    Iff.intro (law.isDouble_isSubgroup.left _ _ (law.symm (law.sub_zero x)))
      (law.isDouble_isSubgroup.left _ _ (law.sub_zero x))
  Iff.intro
    (fun h => And.intro
      (fun q hq => (M.totals_of_isCurlOff sign law faces S h hq.right.left).right (ε q)
        (orients q hq))
      (fun _ hq => (half _).mp (M.totals_of_isCurlOff sign law faces S h hq.right.left).left))
    (fun h => M.isCurlOff_of_totals sign law faces S cases v (fun q root avoids =>
      (M.orientable_or_not sign q).elim
        (fun o =>
          have hq : M.OrientableClass sign S q := And.intro root (And.intro avoids o)
          Or.inl (Exists.intro (ε q) (And.intro (orients q hq) (h.left q hq))))
        (fun n => Or.inr (And.intro n
          ((half _).mpr (h.right q (And.intro root (And.intro avoids n))))))))

/-- The signed sum over the class of a representative sees only the value at the representative
when the face function is supported on representatives. -/
theorem classSum_spread (faces : Enumeration F) (ε : F → F → Bool) (a : Prod (F → A) (F → A))
    (s : F → Bool) {q : F} (root : Eq (M.representative q) q) :
    G.eqv (M.classSum G faces q (fun f => G.signed (s f) (M.spread sign G ε a f)))
      (G.signed (s q) (Bool.rec (motive := fun _ => A) (a.snd q) (G.signed (ε q q) (a.fst q))
        (M.orientableTest sign q))) :=
  let value (f : F) : A := Bool.rec (motive := fun _ => A) (a.snd f) (G.signed (ε f f) (a.fst f))
    (M.orientableTest sign f)
  have term (f : F) : G.eqv
      (G.pick (M.linkedTest q f) (G.signed (s f) (M.spread sign G ε a f)))
      (G.pick (M.test.same q f) (G.signed (s f) (value f))) :=
    (M.test.eq_or_ne q f).elim
      (fun e =>
        have rootF : Eq (M.representative f) f :=
          Eq.subst (motive := fun f => Eq (M.representative f) f) e root
        have link : Eq (M.linkedTest q f) (M.test.same q f) :=
          (Eq.subst (motive := fun f => Eq (M.linkedTest q f) .true) e
            ((M.linkedTest_iff q q).mpr (.refl q))).trans ((M.test.same_iff q f).mpr e).symm
        law.trans (law.of_eq (congrArg (fun b => G.pick b _) link))
          (law.pick_congr _ (law.signed_congr _
            (law.of_eq (congrArg (fun b => G.pick b (value f))
              ((M.test.same_iff _ f).mpr rootF))))))
      (fun ne => law.trans
        (law.trans
          (law.pick_congr_of (a' := G.zero) (fun t =>
            have apart : Not (Eq (M.representative f) f) := fun rootF =>
              ne (root.symm.trans (((M.linked_iff q f).mp ((M.linkedTest_iff q f).mp t)).trans
                rootF))
            law.trans (law.signed_congr _ (law.of_eq (congrArg (fun b => G.pick b (value f))
              (M.test.of_ne apart)))) (law.signed_zero _)))
          (law.pick_zero _))
        (law.of_eq (congrArg (fun b => G.pick b (G.signed (s f) (value f)))
          (M.test.of_ne ne)).symm))
  law.trans (law.sum_congr _ term)
    (law.sum_same faces M.test q (fun f => G.signed (s f) (value f)))

/-- The face function spread from prescribed values has these values as its sums. -/
theorem totals_spread (faces : Enumeration F) (S : F → Prop) (ε : F → F → Bool)
    (a : Prod (F → A) (F → A)) :
    (M.classValues sign G S).eqv (M.totals G faces ε (M.spread sign G ε a)) a :=
  And.intro
    (fun q hq => law.trans (M.classSum_spread sign law faces ε a (ε q) hq.left)
      (law.trans (law.signed_congr _ (law.of_eq (congrArg
          (fun b => Bool.rec (motive := fun _ => A) (a.snd q) (G.signed (ε q q) (a.fst q)) b)
          ((M.orientableTest_iff sign q).mpr hq.right.right))))
        (law.signed_twice (ε q q) (a.fst q))))
    (fun q hq => law.quotient_of_eqv law.isDouble_isSubgroup
      (law.trans (M.classSum_spread sign law faces ε a (fun _ => .false) hq.left)
        (law.of_eq (congrArg
          (fun b => Bool.rec (motive := fun _ => A) (a.snd q) (G.signed (ε q q) (a.fst q)) b)
          (Bool.eq_false_of_ne_true (fun t =>
            hq.right.right ((M.orientableTest_iff sign q).mp t)))))))

/-- Second cohomology with the faces in `S` removed, for every commutative coefficient group and
every choice of orientations `ε`: the class of a face function is given by its oriented sums over
the orientable classes without removed faces and by its sums modulo doubles over the
non-orientable ones, and all values occur. Every linked class is assumed to contain a face of `S`
or to avoid `S`, which restricts the statement to such sets. Some hypothesis on `S` is needed: for
arbitrary sets the statement would make every proposition false or not false. -/
theorem second_cohomology (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    (ε : F → F → Bool) (orients : ∀ q, M.OrientableClass sign S q → M.Orients sign q (ε q)) :
    (M.secondCohomology sign G S).IsIso (M.classValues sign G S) (M.totals G faces ε)
      (M.spread sign G ε) :=
  (law.pointwise F).quotient_isIso (M.classValues_laws sign law S)
    (M.totals_isHom sign law faces S ε) (M.isCurlOff_iff_totals sign law faces S cases orients)
    (M.totals_spread sign law faces S ε)

/-- Second cohomology when a Boolean test decides which faces are removed. The test is one way to
know that every class contains a removed face or avoids them; a connected surface with a named
removed face needs no test. -/
theorem second_cohomology_of_test (faces : Enumeration F) (S : F → Bool) (ε : F → F → Bool)
    (orients : ∀ q, M.OrientableClass sign (fun f => Eq (S f) .true) q →
      M.Orients sign q (ε q)) :
    (M.secondCohomology sign G (fun f => Eq (S f) .true)).IsIso
      (M.classValues sign G (fun f => Eq (S f) .true)) (M.totals G faces ε)
      (M.spread sign G ε) :=
  M.second_cohomology sign law faces _ (M.meetsOrAvoids_of_test faces S) ε orients

/-- Orientations exist: the relative signs computed on the double cover serve for every class, so
second cohomology is always computed by its sums over the classes. -/
theorem second_cohomology_relativeSign (faces : Enumeration F) (S : F → Prop)
    (cases : M.MeetsOrAvoids S) :
    (M.secondCohomology sign G S).IsIso (M.classValues sign G S)
      (M.totals G faces (M.relativeSign sign)) (M.spread sign G (M.relativeSign sign)) :=
  M.second_cohomology sign law faces S cases (M.relativeSign sign)
    (fun _ h => Orientable.orients M sign h.right.right)

/-- Second cohomology read on the faces outside `S`: restriction is an isomorphism onto the
functions on these faces modulo the restricted signed curls. The inverse extends a function by zero,
which uses the test. -/
theorem secondCohomology_restrict_isIso (S : F → Bool) :
    (M.secondCohomology sign G (fun f => Eq (S f) .true)).IsIso
      ((G.pointwise (Subtype (fun f => Eq (S f).not .true))).quotient (fun v =>
        Exists (fun c : E → A => ∀ f, G.eqv (M.signedCurl G sign c f.val) (v f))))
      (fun v f => v f.val) (G.extend (fun f => (S f).not)) :=
  have outside {f : F} (h : Not (Eq (S f) .true)) : Eq (S f).not .true :=
    congrArg Bool.not (Bool.eq_false_of_ne_true h)
  have inside {f : F} (h : Eq (S f).not .true) : Not (Eq (S f) .true) :=
    fun t => Bool.ne_false_of_eq_true h (congrArg Bool.not t)
  And.intro
    (And.intro
      (fun _ _ h => h.elim (fun c e => Exists.intro c (fun f => e f.val (inside f.property))))
      (fun v w h => h.elim (fun c e => Exists.intro c (fun f out =>
        law.trans (e ⟨f, outside out⟩) (law.sub_congr
          (law.symm (law.extend_eqv _ v ⟨f, outside out⟩))
          (law.symm (law.extend_eqv _ w ⟨f, outside out⟩)))))))
    (And.intro
      (fun v w => Exists.intro (G.pointwise E).zero (fun f => law.trans
        ((M.signedCurl_isHom law sign).map_zero (law.pointwise E) (law.pointwise F) f.val)
        (law.symm (law.sub_self (G.add (v f.val) (w f.val))))))
      (And.intro
        (fun v => Exists.intro (G.pointwise E).zero (fun f out => law.trans
          ((M.signedCurl_isHom law sign).map_zero (law.pointwise E) (law.pointwise F) f)
          (law.symm ((law.sub_eq_zero_iff _ _).mpr
            (law.extend_eqv _ (fun f => v f.val) ⟨f, outside out⟩)))))
        (fun v => Exists.intro (G.pointwise E).zero (fun f => law.trans
          ((M.signedCurl_isHom law sign).map_zero (law.pointwise E) (law.pointwise F) f.val)
          (law.symm ((law.sub_eq_zero_iff _ _).mpr (law.extend_eqv _ v f)))))))

end Omega.Multigraph
