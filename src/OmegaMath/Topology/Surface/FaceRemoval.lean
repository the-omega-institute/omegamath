/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Topology.Surface.Curl

/-!
Omega original.

Relations between the face equations, and what removing faces does. Edge functions whose curl
vanishes off a set of faces, modulo those whose curl vanishes everywhere, are classified by their
curl. On a connected surface the curls at all removed faces but one can be prescribed freely.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {F : Type v} (M : Multigraph E F)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The curl vanishes at every face outside `S`. -/
def ClosedOff (S : F → Prop) (c : E → A) : Prop := ∀ f, Not (S f) → G.eqv (M.curl G c f) G.zero

/-- The curl vanishes at every face. -/
def Closed (c : E → A) : Prop := ∀ f, G.eqv (M.curl G c f) G.zero

/-- A face function that vanishes outside `S` and sums to zero over every linked class. -/
def Balanced (faces : Enumeration F) (S : F → Prop) (v : F → A) : Prop :=
  And (∀ f, Not (S f) → G.eqv (v f) G.zero) (∀ f, G.eqv (M.classSum G faces f v) G.zero)

variable {G} (law : G.CommLaws)
include law

/-- Homomorphisms chosen for every face annihilate all curls exactly when linked faces have the
same homomorphism. These are all the additive relations between the face equations. -/
theorem curl_relation_iff {B : Type x} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) (faces : Enumeration F) {a : F → A → B} (hom : ∀ f, G.IsHom H (a f)) :
    Iff (∀ c : E → A, H.eqv (H.sum faces.list (fun f => a f (M.curl G c f))) H.zero)
      (∀ f g, M.Linked f g → ∀ x, H.eqv (a f x) (a g x)) :=
  Iff.intro
    (fun h f g linked x => (M.exists_transport law x linked).elim (fun c e =>
      (law'.sub_eq_zero_iff _ _).mp (law'.trans
        (law'.symm (law'.trans
          (law'.sum_congr faces.list (fun k => law'.trans ((hom k).congr (e k))
            (law'.trans ((hom k).map_sub law law' _ _)
              (law'.sub_congr (law.map_pick law' (hom k) _ x)
                (law.map_pick law' (hom k) _ x)))))
          (law'.trans (law'.sum_sub _ _ _)
            (law'.sub_congr (law'.sum_same faces M.test f (fun k => a k x))
              (law'.sum_same faces M.test g (fun k => a k x))))))
        (h c))))
    (fun h c => law'.trans (M.sum_hom_curl law law' faces hom c)
      (law'.sum_zero _ (fun e =>
        (law'.sub_eq_zero_iff _ _).mpr (h _ _ (.edge e) (c e)))))

/-- The edge functions whose curl vanishes off `S` form a subgroup. -/
theorem closedOff_isSubgroup (S : F → Prop) : (G.pointwise E).IsSubgroup (M.ClosedOff G S) :=
  (law.pointwise E).preimage (law.pointwise F) (M.curl_isHom law)
    (law.vanishing_isSubgroup (fun f => Not (S f)))

/-- The balanced face functions form a subgroup. -/
theorem balanced_isSubgroup (faces : Enumeration F) (S : F → Prop) :
    (G.pointwise F).IsSubgroup (M.Balanced G faces S) :=
  (law.vanishing_isSubgroup (fun f => Not (S f))).and
    (GroupOps.IsSubgroup.forall (fun f =>
      (law.pointwise F).preimage law (M.classSum_isHom law faces f) law.zero_isSubgroup))

/-- The group of the edge functions whose curl vanishes off `S`. -/
def closedOffGroup (S : F → Prop) :
    GroupOps (Subtype (M.ClosedOff G S)) (fun c d => ∀ e, relation (c.val e) (d.val e)) :=
  (G.pointwise E).subgroup (M.ClosedOff G S) (M.closedOff_isSubgroup law S)

/-- The group of the face functions that vanish off `S` and sum to zero over every class. -/
def balancedGroup (faces : Enumeration F) (S : F → Prop) :
    GroupOps (Subtype (M.Balanced G faces S)) (fun v w => ∀ f, relation (v.val f) (w.val f)) :=
  (G.pointwise F).subgroup (M.Balanced G faces S) (M.balanced_isSubgroup law faces S)

/-- The edge functions whose curl vanishes off `S` satisfy the laws of a commutative group. -/
theorem closedOffGroup_laws (S : F → Prop) : (M.closedOffGroup law S).CommLaws :=
  (law.pointwise E).subgroup _ (M.closedOff_isSubgroup law S)

/-- The balanced face functions satisfy the laws of a commutative group. -/
theorem balancedGroup_laws (faces : Enumeration F) (S : F → Prop) :
    (M.balancedGroup law faces S).CommLaws :=
  (law.pointwise F).subgroup _ (M.balanced_isSubgroup law faces S)

/-- The closed edge functions form a subgroup. -/
theorem closed_isSubgroup : (G.pointwise E).IsSubgroup (M.Closed G) :=
  (law.pointwise E).preimage (law.pointwise F) (M.curl_isHom law)
    (law.pointwise F).zero_isSubgroup

/-- The edge functions whose curl vanishes off `S`, modulo closed ones, satisfy the laws of a
commutative group. -/
theorem closedOffModClosed_laws (S : F → Prop) :
    ((M.closedOffGroup law S).quotient (fun c => M.Closed G c.val)).CommLaws :=
  (M.closedOffGroup_laws law S).quotient _
    ((law.pointwise E).comap_subgroup (M.closedOff_isSubgroup law S) (M.closed_isSubgroup law))

/-- The curl of an edge function that is closed off `S`, as a balanced face function. -/
def curlOnClosedOff (faces : Enumeration F) (S : F → Prop) (c : Subtype (M.ClosedOff G S)) :
    Subtype (M.Balanced G faces S) :=
  ⟨M.curl G c.val, And.intro c.property (M.classSum_curl law faces c.val)⟩

/-- The lift of a balanced face function, as an edge function that is closed off `S`. -/
def liftOfBalanced (faces : Enumeration F) (S : F → Prop) (v : Subtype (M.Balanced G faces S)) :
    Subtype (M.ClosedOff G S) :=
  ⟨M.curlLift G faces v.val, fun f outside =>
    law.trans (M.curl_curlLift law faces v.val v.property.right f) (v.property.left f outside)⟩

/-- Remove any set `S` of faces. Modulo closed edge functions, the edge functions whose curl
vanishes off `S` are classified by their curl: the curl is an isomorphism, with the lift as
inverse, onto the face functions supported on `S` that sum to zero over every linked class.
Connectedness is not assumed. -/
theorem removed_faces_classification (faces : Enumeration F) (S : F → Prop) :
    ((M.closedOffGroup law S).quotient (fun c => M.Closed G c.val)).IsIso
      (M.balancedGroup law faces S) (M.curlOnClosedOff law faces S)
      (M.liftOfBalanced law faces S) :=
  ((law.pointwise E).subgroup _ (M.closedOff_isSubgroup law S)).quotient_isIso
    ((law.pointwise F).subgroup _ (M.balanced_isSubgroup law faces S))
    (And.intro (fun _ _ => (M.curl_isHom law).congr)
      (fun a b => (M.curl_isHom law).map_add a.val b.val))
    (fun _ => Iff.intro (fun h => h) (fun h => h))
    (fun v => M.curl_curlLift law faces v.val v.property.right)

/-! ## Connected surfaces -/

/-- When all faces are linked, the sum over a class is the sum over all faces. -/
theorem classSum_of_connected (faces : Enumeration F) (conn : ∀ f g, M.Linked f g) (f : F)
    (v : F → A) : G.eqv (M.classSum G faces f v) (G.sum faces.list v) :=
  law.sumWhere_congr (q := fun _ => .true) faces.list
    (fun g => (M.linkedTest_iff f g).mpr (conn f g)) (fun g => law.refl (v g))

/-- On a connected surface the curls are the face functions of total sum zero. -/
theorem mem_range_curl_iff_sum (faces : Enumeration F) (conn : ∀ f g, M.Linked f g) (v : F → A) :
    Iff (Exists (fun c : E → A => ∀ f, G.eqv (M.curl G c f) (v f)))
      (G.eqv (G.sum faces.list v) G.zero) :=
  (M.mem_range_curl_iff law faces v).trans (Iff.intro
    (fun h =>
      have all (xs : List F) (k : Eq faces.list xs) : G.eqv (G.sum xs v) G.zero :=
        List.rec (motive := fun xs => Eq faces.list xs → G.eqv (G.sum xs v) G.zero)
          (fun _ => law.refl G.zero)
          (fun f _ _ k => Eq.subst (motive := fun xs => G.eqv (G.sum xs v) G.zero) k
            (law.trans (law.symm (M.classSum_of_connected law faces conn f v)) (h f))) xs k
      all faces.list rfl)
    (fun h f => law.trans (M.classSum_of_connected law faces conn f v) h))

omit law in
/-- The face function with the values of `w` on `S`, zero off `S`, and at `f₀` corrected so that
the total sum is zero. -/
def completed (faces : Enumeration F) (S : F → Bool) (f₀ : F) (w : F → A) (f : F) : A :=
  G.sub (G.pick (S f) (w f))
    (G.single M.test f₀ (G.sum faces.list (fun g => G.pick (S g) (w g))) f)

/-- The completed face function has total sum zero. -/
theorem sum_completed (faces : Enumeration F) (S : F → Bool) (f₀ : F) (w : F → A) :
    G.eqv (G.sum faces.list (completed M (G := G) faces S f₀ w)) G.zero :=
  law.trans (law.sum_sub _ _ _)
    ((law.sub_eq_zero_iff _ _).mpr (law.symm (law.sum_same faces M.test f₀ _)))

/-- Away from `f₀` the completed face function has the values of `w` on `S` and zero off `S`. -/
theorem completed_of_ne (faces : Enumeration F) (S : F → Bool) {f₀ f : F} (w : F → A)
    (ne : Not (Eq f₀ f)) :
    G.eqv (completed M (G := G) faces S f₀ w f) (G.pick (S f) (w f)) :=
  law.trans (law.sub_congr (law.refl _)
    (law.of_eq (congrArg (fun b => G.pick b _) (M.test.of_ne ne)))) (law.sub_zero _)

/-- The edge function that is closed off `S` and has the prescribed curls on `S` without `f₀`. -/
def removedLift (faces : Enumeration F) (conn : ∀ f g, M.Linked f g) (S : F → Bool) (f₀ : F)
    (removed : Eq (S f₀) .true) (w : F → A) : Subtype (M.ClosedOff G (fun f => Eq (S f) .true)) :=
  ⟨M.curlLift G faces (completed M (G := G) faces S f₀ w), fun f outside =>
    law.trans
      (M.curl_curlLift law faces _ (fun g => law.trans
        (M.classSum_of_connected law faces conn g _) (M.sum_completed law faces S f₀ w)) f)
      (law.trans
        (M.completed_of_ne law faces S w (fun e => outside
          (Eq.subst (motive := fun g => Eq (S g) .true) e removed)))
        (law.of_eq (congrArg (fun b => G.pick b (w f)) (Bool.eq_false_of_ne_true outside))))⟩

/-- On a connected surface choose one removed face `f₀`. Modulo closed edge functions, the edge
functions whose curl vanishes off `S` are one copy of the coefficients for each further removed
face: reading the curl on `S` without `f₀` is an isomorphism. A Boolean test decides which
faces lie in `S`, which restricts the statement to such sets. Some hypothesis on `S` is needed: for
arbitrary sets the statement would make every proposition false or not false. -/
theorem removed_faces_equiv (faces : Enumeration F) (conn : ∀ f g, M.Linked f g) (S : F → Bool)
    (f₀ : F) (removed : Eq (S f₀) .true) :
    ((M.closedOffGroup law (fun f => Eq (S f) .true)).quotient (fun c => M.Closed G c.val)).IsIso
      (G.functionsOn (fun f => And (Eq (S f) .true) (Not (Eq f f₀))))
      (fun c => M.curl G c.val) (M.removedLift law faces conn S f₀ removed) :=
  have total (c : E → A) : G.eqv (G.sum faces.list (M.curl G c)) G.zero :=
    law.trans (law.symm (M.classSum_of_connected law faces conn f₀ _))
      (M.classSum_curl law faces c f₀)
  ((law.pointwise E).subgroup _ (M.closedOff_isSubgroup law _)).quotient_isIso
    (law.functionsOn _)
    (And.intro (fun _ _ h f _ => (M.curl_isHom law).congr h f)
      (fun a b f _ => (M.curl_isHom law).map_add a.val b.val f))
    (fun c => Iff.intro (fun h f _ => h f)
      (fun h =>
        have away (f : F) (ne : Not (Eq f₀ f)) : G.eqv (M.curl G c.val f) G.zero :=
          (Bool.eq_false_or_eq_true (S f)).symm.elim
            (fun out => c.property f (fun t => Bool.ne_false_of_eq_true t out))
            (fun t => h f (And.intro t (fun e => ne e.symm)))
        have atRoot : G.eqv (M.curl G c.val f₀) G.zero :=
          law.trans (law.symm (law.sum_same faces M.test f₀ (M.curl G c.val)))
            (law.trans (law.sum_congr _ (fun f => (M.test.eq_or_ne f₀ f).elim
              (fun e => law.of_eq (congrArg (fun b => G.pick b (M.curl G c.val f))
                ((M.test.same_iff f₀ f).mpr e)))
              (fun ne => law.trans (law.pick_congr _ (away f ne))
                (law.trans (law.pick_zero _) (law.symm (away f ne))))))
              (total c.val))
        fun f => (M.test.eq_or_ne f₀ f).elim
          (fun e => Eq.subst (motive := fun f => G.eqv (M.curl G c.val f) G.zero) e atRoot)
          (away f)))
    (fun w f inside => law.trans
      (M.curl_curlLift law faces _ (fun g => law.trans
        (M.classSum_of_connected law faces conn g _) (M.sum_completed law faces S f₀ w)) f)
      (law.trans (M.completed_of_ne law faces S w (fun e => inside.right e.symm))
        (law.of_eq (congrArg (fun b => G.pick b (w f)) inside.left))))

/-- The finiteness of the set of faces need not be assumed: a connected surface with finitely many
edges and a face `f₀` has finitely many faces, and the isomorphism holds with that list. -/
theorem removed_faces_equiv_of_connected (conn : ∀ f g, M.Linked f g) (S : F → Bool) (f₀ : F)
    (removed : Eq (S f₀) .true) :
    ((M.closedOffGroup law (fun f => Eq (S f) .true)).quotient (fun c => M.Closed G c.val)).IsIso
      (G.functionsOn (fun f => And (Eq (S f) .true) (Not (Eq f f₀))))
      (fun c => M.curl G c.val)
      (M.removedLift law (M.enumerationOfConnected conn f₀) conn S f₀ removed) :=
  M.removed_faces_equiv law (M.enumerationOfConnected conn f₀) conn S f₀ removed

end Omega.Multigraph
