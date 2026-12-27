/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Group.Count
public import OmegaMath.Topology.Surface.FirstCohomology

/-!
Omega original.

The numbers of elements of first and second cohomology of a signed cell surface with removed faces,
for every finite commutative coefficient group. Linked classes are counted as faces or vertices up
to being linked.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

open FiniteCount

private theorem product_left (h c r b q : Nat) :
    Eq (Nat.mul h (Nat.mul (Nat.mul c r) (Nat.mul b q)))
      (Nat.mul (Nat.mul h (Nat.mul c (Nat.mul b q))) r) :=
  (congrArg (Nat.mul h) (Nat.mul_right_comm c r (Nat.mul b q))).trans (Nat.mul_assoc h _ r).symm

private theorem product_right (h c k b q : Nat) :
    Eq (Nat.mul (Nat.mul (Nat.mul (Nat.mul k h) b) c) q)
      (Nat.mul (Nat.mul h (Nat.mul c (Nat.mul b q))) k) :=
  have first : Eq (Nat.mul (Nat.mul (Nat.mul k h) b) c) (Nat.mul k (Nat.mul (Nat.mul h c) b)) :=
    (Nat.mul_right_comm (Nat.mul k h) b c).trans
      ((congrArg (fun x => Nat.mul x b) (Nat.mul_assoc k h c)).trans (Nat.mul_assoc k _ b))
  (congrArg (fun x => Nat.mul x q) first).trans ((Nat.mul_assoc k _ q).trans
    ((Nat.mul_comm k _).trans (congrArg (fun x => Nat.mul x k)
      ((Nat.mul_assoc (Nat.mul h c) b q).trans (Nat.mul_assoc h c (Nat.mul b q))))))

private theorem power_positive {n : Nat} (h : Nat.lt Nat.zero n) (k : Nat) :
    Nat.lt Nat.zero (Nat.pow n k) :=
  Nat.rec (motive := fun k => Nat.lt Nat.zero (Nat.pow n k)) (Nat.zero_lt_succ Nat.zero)
    (fun _ ih => Nat.mul_pos ih h) k

/-! ### Counting linked classes -/

section

variable {E : Type u} {V : Type v} (N : Multigraph E V)

/-- Being linked is an equivalence relation. -/
theorem linkedEquivalence : Equivalence N.Linked := Equivalence.mk .refl .symm .trans

/-- A property of linked classes holds for as many classes as there are representatives with it. -/
theorem hasCount_representatives {P : V → Prop} (respects : Respects N.Linked P) {k : Nat}
    (h : HasCount N.Linked P k) :
    HasCount (Eq (α := V)) (fun v => And (Eq (N.representative v) v) (P v)) k :=
  HasCount.image eqEquivalence h N.representative
    (fun v p => And.intro (N.representative_idem v)
      (respects _ _ (N.linked_representative v) p))
    (fun v w _ _ link => (N.linked_iff v w).mp link) (fun v w _ _ e => (N.linked_iff v w).mpr e)
    (fun v p => Exists.intro v (And.intro p.right p.left.symm))

variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)
include law

/-- Over a group with `n` elements, on `v` vertices in `c` linked classes, the number `r` of
gradients satisfies `n ^ v = n ^ c * r`. -/
theorem exists_gradient_count {n v c : Nat} (hA : HasCard G.eqv n) (hV : HasCard (Eq (α := V)) v)
    (hc : HasCard N.Linked c) :
    Exists (fun r => And (Eq (Nat.pow n v) (Nat.mul (Nat.pow n c) r))
      (HasCount (G.pointwise E).eqv (N.IsGradient G) r)) :=
  have edges := law.pointwise E
  have vertices := law.pointwise V
  have functions : HasCard (G.pointwise E).eqv (Nat.pow n N.edges.list.length) :=
    HasCard.functions law.equivalence (N.edges.test.hasNumbering N.edges.hasCard) hA
  have whole : HasCard (G.pointwise V).eqv (Nat.pow n v) :=
    HasCard.functions law.equivalence (N.test.hasNumbering hV) hA
  have classes : HasNumbering N.Linked c :=
    (hasNumbering_iff N.linkedEquivalence).mpr
      (And.intro hc (Exists.intro N.linkedTest N.linkedTest_iff))
  have constants : HasCount (G.pointwise V).eqv
      (fun g => (G.pointwise E).eqv (N.gradient G g) (G.pointwise E).zero) (Nat.pow n c) :=
    (HasCount.functions law.equivalence classes hA (fun _ _ _ _ => True.intro)).congr
      (fun g => Iff.intro (fun h => (N.gradient_eq_zero_iff law g).mpr h.left)
        (fun h => And.intro ((N.gradient_eq_zero_iff law g).mp h) (fun _ => True.intro)))
  (vertices.left.exists_kernel_range_count edges.left (N.gradient_isHom law) whole
    (fun _ _ => functions.rel_or_not edges.equivalence True.intro True.intro)).elim
    (fun _ h => h.elim (fun r h => Exists.intro r (And.intro
      (Eq.subst (motive := fun k => Eq (Nat.pow n v) (Nat.mul k r))
        (h.right.left.unique vertices.equivalence constants) h.left)
      (h.right.right.congr (fun _ => Iff.intro
        (fun h => h.elim (fun g e => Exists.intro g (fun d => law.symm (e d))))
        (fun h => h.elim (fun g e => Exists.intro g (fun d => law.symm (e d)))))))))

end

variable {E : Type u} {F : Type v} (M : Multigraph E F) (sign : E → Bool)

/-- Linked faces have the same orientations. -/
theorem orientable_respects : Respects M.Linked (M.Orientable sign) := fun _ _ link h =>
  h.elim (fun ε o => Exists.intro ε (fun e l => o e (link.trans l)))

/-- Linked faces lie in the same classes that avoid `S`. -/
theorem avoids_respects (S : F → Prop) : Respects M.Linked (M.Avoids S) :=
  fun _ _ link h f l => h f (link.trans l)

/-- If the faces outside `S` can be counted, every linked class contains a face that is not outside
`S`, or avoids `S`. -/
theorem meetsOrAvoids_of_count (faces : Enumeration F) {S : F → Prop} {s : Nat}
    (hS : HasCount (Eq (α := F)) (fun f => Not (S f)) s) :
    M.MeetsOrAvoids (fun f => Not (Not (S f))) := fun q =>
  (faces.test.exists_test hS).elim (fun t same =>
    (M.meetsOrAvoids_of_test faces (fun f => (t f).not) q).elim
      (fun found => Or.inl (found.elim (fun f h => Exists.intro f (And.intro h.left
        (fun out => Bool.ne_false_of_eq_true h.right
          (congrArg Bool.not ((same f).mpr out)))))))
      (fun none => Or.inr (fun f link inside => (Bool.eq_false_or_eq_true (t f)).symm.elim
        (fun no => none f link (congrArg Bool.not no))
        (fun yes => inside ((same f).mp yes)))))

variable {V : Type x} (N : Multigraph E V)
variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)
include law

/-- **The number of elements of second cohomology.** Over a group with `n` elements, of which `t`
have zero double, each of the `p` orientable classes without removed faces contributes a factor `n`
and each of the `m` non-orientable ones a factor `t`. -/
theorem card_second_cohomology (faces : Enumeration F) (S : F → Prop) (cases : M.MeetsOrAvoids S)
    {n t p m : Nat} (hA : HasCard G.eqv n)
    (ht : HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero) t)
    (hp : HasCount M.Linked (fun q => And (M.Avoids S q) (M.Orientable sign q)) p)
    (hm : HasCount M.Linked (fun q => And (M.Avoids S q) (Not (M.Orientable sign q))) m) :
    HasCard (M.secondCohomology sign G S).eqv (Nat.mul (Nat.pow n p) (Nat.pow t m)) :=
  have doubles := law.quotient _ law.isDouble_isSubgroup
  have halves : HasCard (G.quotient G.IsDouble).eqv t :=
    (law.left.hasCard_mod_doubles_iff law.right hA).mpr ht
  have orientable := law.hasCard_functionsOn M.test (M.hasCount_representatives
    (fun _ _ l h => And.intro (M.avoids_respects S _ _ l h.left)
      (M.orientable_respects sign _ _ l h.right)) hp) hA
  have nonorientable := doubles.hasCard_functionsOn M.test (M.hasCount_representatives
    (P := fun q => And (M.Avoids S q) (Not (M.Orientable sign q)))
    (fun _ _ l h => And.intro (M.avoids_respects S _ _ l h.left)
      (fun o => h.right (M.orientable_respects sign _ _ l.symm o))) hm) halves
  have iso := M.second_cohomology_relativeSign sign law faces S cases
  HasCard.of_bijection (M.classValues_laws sign law S).equivalence
    (M.secondCohomology_laws sign law S).equivalence
    (HasCard.prod (law.functionsOn _).equivalence (doubles.functionsOn _).equivalence
      orientable nonorientable)
    (IsBijection.inverse (And.intro iso.left iso.right.right))

/-- **The number of elements of first cohomology.** Let the coefficient group have `n` elements, of
which `t` have zero double, and let there be `e` edges, `v` vertices in `c` linked classes and `s`
faces outside `S`. Let `p` classes of faces be orientable and avoid `S`, and `m` be non-orientable
and avoid `S`. If first cohomology has `h` elements, then all gradients are closed off `S` exactly
when `h * n ^ (v + s) = n ^ (e + c + p) * t ^ m`. The vertices and the faces belong to unrelated
multigraphs on the same edges. About `S` it is only assumed that the faces outside it are
counted. -/
theorem card_first_cohomology (faces : Enumeration F) (S : F → Prop) {n t e v c s p m h : Nat}
    (hA : HasCard G.eqv n) (ht : HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero) t)
    (he : HasCard (Eq (α := E)) e) (hv : HasCard (Eq (α := V)) v) (hc : HasCard N.Linked c)
    (hs : HasCount (Eq (α := F)) (fun f => Not (S f)) s)
    (hp : HasCount M.Linked (fun q => And (M.Avoids S q) (M.Orientable sign q)) p)
    (hm : HasCount M.Linked (fun q => And (M.Avoids S q) (Not (M.Orientable sign q))) m)
    (hh : HasCard (M.firstCohomology sign N law S).eqv h) :
    Iff (∀ g : V → A, M.SignedClosedOff sign G S (N.gradient G g))
      (Eq (Nat.mul h (Nat.pow n (Nat.add v s)))
        (Nat.mul (Nat.pow n (Nat.add (Nat.add e c) p)) (Nat.pow t m))) :=
  have edges := law.pointwise E
  have outside := law.functionsOn (fun f => Not (S f))
  have closed := M.signedClosedOff_isSubgroup sign law S
  have exact := N.isGradient_isSubgroup law
  have edgeFunctions : HasCard (G.pointwise E).eqv (Nat.pow n e) :=
    HasCard.functions law.equivalence (M.edges.test.hasNumbering he) hA
  have faceFunctions := law.hasCard_functionsOn M.test hs hA
  -- The set of faces that are not outside `S` has the same signed curls.
  let S' (f : F) : Prop := Not (Not (S f))
  have cases : M.MeetsOrAvoids S' := M.meetsOrAvoids_of_count faces hs
  have avoids (q : F) : Iff (M.Avoids S q) (M.Avoids S' q) :=
    Iff.intro (fun a f l i => i (a f l)) (fun a f l i => a f l (fun o => o i))
  have curls (w : F → A) : Iff (M.IsCurlOff sign G S w) (M.IsCurlOff sign G S' w) :=
    Iff.intro
      (fun h => h.elim (fun d k => Exists.intro d (fun f o => k f (fun i => o (fun j => j i)))))
      (fun h => h.elim (fun d k => Exists.intro d (fun f o => k f (fun i => i o))))
  have second : HasCard (M.secondCohomology sign G S').eqv (Nat.mul (Nat.pow n p) (Nat.pow t m)) :=
    M.card_second_cohomology sign law faces S' cases hA ht
      (hp.congr (fun q => Iff.intro (fun h => And.intro ((avoids q).mp h.left) h.right)
        (fun h => And.intro ((avoids q).mpr h.left) h.right)))
      (hm.congr (fun q => Iff.intro (fun h => And.intro ((avoids q).mp h.left) h.right)
        (fun h => And.intro ((avoids q).mpr h.left) h.right)))
  have cokernel : HasCard ((G.functionsOn (fun f => Not (S f))).quotient
      (M.IsCurlOff sign G S)).eqv (Nat.mul (Nat.pow n p) (Nat.pow t m)) :=
    HasCard.of_bijection (M.secondCohomology_laws sign law S').equivalence
      (outside.quotient _ (M.isCurlOff_isSubgroup sign law S)).equivalence second
      (f := fun w => w) (g := fun w => w)
      (And.intro (And.intro (fun _ _ h => (curls _).mpr h) (fun _ _ h => (curls _).mp h))
        (And.intro (M.secondCohomology_laws sign law S').refl
          (outside.quotient _ (M.isCurlOff_isSubgroup sign law S)).refl))
  (N.exists_gradient_count law hA hv hc).elim (fun r gradients =>
  (edges.left.exists_kernel_range_count outside.left
    (And.intro (fun _ _ h f _ => (M.signedCurl_isHom law sign).congr h f)
      (fun a b f _ => (M.signedCurl_isHom law sign).map_add a b f)) edgeFunctions
    (fun _ _ => faceFunctions.rel_or_not outside.equivalence True.intro True.intro)).elim
  (fun z rest => rest.elim (fun b counts =>
  (gradients.right.split edges.equivalence closed.left
    (fun c _ => counts.right.left.or_not edges.equivalence edgeFunctions closed.left c)).elim
  (fun k rest => rest.elim (fun _ parts =>
    have kernel : Eq z (Nat.mul k h) :=
      HasCount.unique edges.equivalence counts.right.left
        (edges.hasCount_of_quotient closed exact (parts.left.congr (fun _ =>
          Iff.intro (fun h => And.intro h.right h.left) (fun h => And.intro h.right h.left))) hh)
    have range : Eq (Nat.pow n s) (Nat.mul b (Nat.mul (Nat.pow n p) (Nat.pow t m))) :=
      HasCount.unique outside.equivalence faceFunctions
        (outside.left.hasCard_of_right_cosets (M.isCurlOff_isSubgroup sign law S)
          counts.right.right cokernel)
    let P := Nat.mul h (Nat.mul (Nat.pow n c) (Nat.mul b (Nat.mul (Nat.pow n p) (Nat.pow t m))))
    have left : Eq (Nat.mul h (Nat.pow n (Nat.add v s))) (Nat.mul P r) :=
      (congrArg (Nat.mul h) ((Nat.pow_add n v s).trans
        (congr (congrArg Nat.mul gradients.left) range))).trans (product_left h _ r b _)
    have right : Eq (Nat.mul (Nat.pow n (Nat.add (Nat.add e c) p)) (Nat.pow t m)) (Nat.mul P k) :=
      (congrArg (fun x => Nat.mul x (Nat.pow t m)) ((Nat.pow_add n _ p).trans
        (congrArg (fun x => Nat.mul x (Nat.pow n p)) (Nat.pow_add n e c)))).trans
        ((Nat.mul_assoc _ _ _).trans
          ((congrArg (fun x => Nat.mul (Nat.mul x (Nat.pow n c))
              (Nat.mul (Nat.pow n p) (Nat.pow t m)))
            (counts.left.trans (congrArg (fun x => Nat.mul x b) kernel))).trans
            (product_right h _ k b _)))
    have positive : Nat.lt Nat.zero P :=
      Nat.mul_pos (hh.pos_iff.mpr (Exists.intro (M.firstCohomology sign N law S).zero True.intro))
        (Nat.mul_pos (power_positive (hA.pos_iff.mpr (Exists.intro G.zero True.intro)) c)
          (Eq.subst (motive := Nat.lt Nat.zero) range
            (faceFunctions.pos_iff.mpr (Exists.intro (fun _ => G.zero) True.intro))))
    Iff.intro
      (fun all =>
        have same : Eq r k := HasCount.unique edges.equivalence gradients.right
          (parts.left.congr (fun _ => Iff.intro (fun h => h.left)
            (fun h => And.intro h (h.elim (fun g e =>
              closed.left _ _ (fun d => law.symm (e d)) (all g))))))
        left.trans ((congrArg (Nat.mul P) same).trans right.symm))
      (fun equal g =>
        have same : Eq r k :=
          Nat.eq_of_mul_eq_mul_left positive (left.symm.trans (equal.trans right))
        (HasCount.imp_of_eq edges.equivalence
          (Eq.subst (motive := HasCount _ _) same.symm parts.left) gradients.right
          (fun _ h => h.left)
          (fun a b l h => And.intro (exact.left a b l h.left) (closed.left a b l h.right))
          (Exists.intro g (fun _ => law.refl _))).right))))))

/-- All counts in `card_first_cohomology` exist when the coefficients, the vertices and the faces
are finite and it is decided which faces lie outside `S`. -/
theorem exists_cohomology_counts (faces : Enumeration F) (S : F → Prop) {n v : Nat}
    (hA : HasCard G.eqv n) (hv : HasCard (Eq (α := V)) v)
    (decided : ∀ f, Or (Not (S f)) (Not (Not (S f)))) :
    And (Exists (HasCount G.eqv (fun a => G.eqv (G.add a a) G.zero)))
      (And (Exists (HasCard (Eq (α := E)))) (And (Exists (HasCard N.Linked))
        (And (Exists (HasCount (Eq (α := F)) (fun f => Not (S f))))
          (And (Exists (HasCount M.Linked (fun q => And (M.Avoids S q) (M.Orientable sign q))))
            (And (Exists (HasCount M.Linked
                (fun q => And (M.Avoids S q) (Not (M.Orientable sign q)))))
              (Exists (HasCard (M.firstCohomology sign N law S).eqv))))))) :=
  have edges := law.pointwise E
  have outside := law.functionsOn (fun f => Not (S f))
  have closed := M.signedClosedOff_isSubgroup sign law S
  have exact := N.isGradient_isSubgroup law
  have related (a b : A) : Or (G.eqv a b) (Not (G.eqv a b)) :=
    hA.rel_or_not law.equivalence True.intro True.intro
  have edgeFunctions : HasCard (G.pointwise E).eqv _ :=
    HasCard.functions law.equivalence (M.edges.test.hasNumbering M.edges.hasCard) hA
  have both {P Q : Prop} (hP : Or P (Not P)) (hQ : Or Q (Not Q)) : Or (And P Q) (Not (And P Q)) :=
    hP.elim (fun p => hQ.elim (fun q => Or.inl (And.intro p q))
      (fun q => Or.inr (fun h => q h.right))) (fun p => Or.inr (fun h => p h.left))
  have negated {P : Prop} (hP : Or P (Not P)) : Or (Not P) (Not (Not P)) :=
    hP.elim (fun p => Or.inr (fun h => h p)) Or.inl
  (hA.count law.equivalence (Q := fun a => G.eqv (G.add a a) G.zero)
    (fun _ _ e z => law.trans (law.symm (law.add_congr e e)) z) (fun _ => related _ _)).elim
  (fun t ht =>
  (HasCount.exists_classes N.linkedEquivalence (fun a _ e => Eq.subst (motive := N.Linked a) e
    (.refl a)) hv (fun a b _ _ => N.linked_or_not a b)).elim (fun c hc =>
  (faces.hasCard.count eqEquivalence (Q := fun f => Not (S f))
    (fun _ _ e h => Eq.subst (motive := fun f => Not (S f)) e h) decided).elim (fun s hs =>
  (HasCount.exists_classes M.linkedEquivalence (fun a _ e => Eq.subst (motive := M.Linked a) e
    (.refl a)) faces.hasCard (fun a b _ _ => M.linked_or_not a b)).elim (fun _ hf =>
  have avoids (q : F) : Or (M.Avoids S q) (Not (M.Avoids S q)) :=
    (M.meetsOrAvoids_of_count faces hs.right q).elim
      (fun found => Or.inr (fun a => found.elim (fun f h => h.right (a f h.left))))
      (fun none => Or.inl (fun f l i => none f l (fun o => o i)))
  (HasCard.count M.linkedEquivalence hf.right
    (Q := fun q => And (M.Avoids S q) (M.Orientable sign q))
    (fun _ _ l h => And.intro (M.avoids_respects S _ _ l h.left)
      (M.orientable_respects sign _ _ l h.right))
    (fun q => both (avoids q) (M.orientable_or_not sign q))).elim (fun p hp =>
  (HasCard.count M.linkedEquivalence hf.right
    (Q := fun q => And (M.Avoids S q) (Not (M.Orientable sign q)))
    (fun _ _ l h => And.intro (M.avoids_respects S _ _ l h.left)
      (fun o => h.right (M.orientable_respects sign _ _ l.symm o)))
    (fun q => both (avoids q) (negated (M.orientable_or_not sign q)))).elim (fun m hm =>
  (N.exists_gradient_count law hA hv hc.right).elim (fun _ gradients =>
  (edges.left.exists_kernel_range_count outside.left
    (And.intro (fun _ _ h f _ => (M.signedCurl_isHom law sign).congr h f)
      (fun a b f _ => (M.signedCurl_isHom law sign).map_add a b f)) edgeFunctions
    (fun _ _ => (law.hasCard_functionsOn M.test hs.right hA).rel_or_not outside.equivalence
      True.intro True.intro)).elim (fun _ rest => rest.elim (fun _ counts =>
  have cochains := M.signedClosedOffGroup_laws sign law S
  have within := edges.comap_subgroup closed exact
  (HasCount.exists_classes (K := (M.firstCohomology sign N law S).eqv)
    (M.firstCohomology_laws sign N law S).equivalence
    (fun _ _ e => cochains.quotient_of_eqv within e)
    ((hasCard_subtype_iff edges.equivalence).mpr counts.right.left)
    (fun a b _ _ => gradients.right.or_not edges.equivalence edgeFunctions exact.left
      ((G.pointwise E).sub a.val b.val))).elim (fun h hh =>
  And.intro (Exists.intro t ht.right) (And.intro (Exists.intro _ M.edges.hasCard)
    (And.intro (Exists.intro c hc.right) (And.intro (Exists.intro s hs.right)
      (And.intro (Exists.intro p hp.right) (And.intro (Exists.intro m hm.right)
        (Exists.intro h hh.right))))))))))))))))

end Omega.Multigraph
