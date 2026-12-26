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

/-- The sum over a linked class is a homomorphism. -/
theorem classSum_isHom (faces : Enumeration F) (f : F) :
    (G.pointwise F).IsHom G (M.classSum G faces f) :=
  And.intro (fun _ _ h => law.sum_congr _ (fun g => law.pick_congr _ (h g)))
    (fun _ _ => law.trans (law.sum_congr _ (fun _ => law.pick_add _ _ _)) (law.sum_add _ _ _))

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

/-- The lift of a face function to an edge function respects the comparison. -/
theorem curlLift_congr (faces : Enumeration F) {v w : F → A} (h : ∀ f, G.eqv (v f) (w f))
    (e : E) : G.eqv (M.curlLift G faces v e) (M.curlLift G faces w e) :=
  law.sum_congr _ (fun f => M.transportAfter_congr law _ f (h f) e)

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
    (fun _ _ h => M.curlLift_congr law faces h)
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
/-- The test for the faces of `S` other than `f₀`. -/
def furtherTest (S : F → Bool) (f₀ f : F) : Bool := Bool.and (S f) (M.test.same f₀ f).not

omit law in
/-- The test succeeds exactly at the faces of `S` other than `f₀`. -/
theorem furtherTest_iff (S : F → Bool) (f₀ f : F) :
    Iff (Eq (M.furtherTest S f₀ f) .true) (And (Eq (S f) .true) (Not (Eq f f₀))) :=
  have split (a b : Bool) : Iff (Eq (Bool.and a b.not) .true) (And (Eq a .true) (Eq b .false)) :=
    Bool.rec (motive := fun a => Iff (Eq (Bool.and a b.not) .true)
        (And (Eq a .true) (Eq b .false)))
      (Iff.intro (fun h => (Bool.ne_false_of_eq_true h rfl).elim) (fun h => h.left))
      (Bool.rec (motive := fun b => Iff (Eq (Bool.and .true b.not) .true)
          (And (Eq Bool.true .true) (Eq b .false)))
        (Iff.intro (fun _ => And.intro rfl rfl) (fun _ => rfl))
        (Iff.intro (fun h => (Bool.ne_false_of_eq_true h rfl).elim) (fun h => h.right.symm)) b) a
  (split (S f) (M.test.same f₀ f)).trans (Iff.intro
    (fun h => And.intro h.left (fun e =>
      Bool.ne_false_of_eq_true ((M.test.same_iff f₀ f).mpr e.symm) h.right))
    (fun h => And.intro h.left (M.test.of_ne (fun e => h.right e.symm))))

omit law in
/-- The face function with the values of `w` on `S` without `f₀` and, at `f₀`, the value that
makes the total sum zero. -/
def completed (faces : Enumeration F) (S : F → Bool) (f₀ : F) (w : F → A) (f : F) : A :=
  G.sub (G.pick (M.furtherTest S f₀ f) (w f))
    (G.single M.test f₀ (G.sum faces.list (fun g => G.pick (M.furtherTest S f₀ g) (w g))) f)

/-- The completed face function has total sum zero. -/
theorem sum_completed (faces : Enumeration F) (S : F → Bool) (f₀ : F) (w : F → A) :
    G.eqv (G.sum faces.list (completed M (G := G) faces S f₀ w)) G.zero :=
  law.trans (law.sum_sub _ _ _)
    ((law.sub_eq_zero_iff _ _).mpr (law.symm (law.sum_same faces M.test f₀ _)))

/-- Away from `f₀` the completed face function has the values of `w` on `S` and zero off `S`. -/
theorem completed_of_ne (faces : Enumeration F) (S : F → Bool) {f₀ f : F} (w : F → A)
    (ne : Not (Eq f₀ f)) :
    G.eqv (completed M (G := G) faces S f₀ w f) (G.pick (M.furtherTest S f₀ f) (w f)) :=
  law.trans (law.sub_congr (law.refl _)
    (law.of_eq (congrArg (fun b => G.pick b _) (M.test.of_ne ne)))) (law.sub_zero _)

/-- The completed face function depends only on the values on `S` without `f₀`. -/
theorem completed_congr (faces : Enumeration F) (S : F → Bool) (f₀ : F) {v w : F → A}
    (h : ∀ f, And (Eq (S f) .true) (Not (Eq f f₀)) → G.eqv (v f) (w f)) (f : F) :
    G.eqv (completed M (G := G) faces S f₀ v f) (completed M (G := G) faces S f₀ w f) :=
  have value (g : F) : G.eqv (G.pick (M.furtherTest S f₀ g) (v g))
      (G.pick (M.furtherTest S f₀ g) (w g)) :=
    law.pick_congr_of (fun t => h g ((M.furtherTest_iff S f₀ g).mp t))
  law.sub_congr (value f) (law.pick_congr _ (law.sum_congr _ value))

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
        (law.of_eq (congrArg (fun b => G.pick b (w f)) (Bool.eq_false_of_ne_true
          (fun t => outside ((M.furtherTest_iff S f₀ f).mp t).left)))))⟩

/-- On a connected surface choose one removed face `f₀`. Modulo closed edge functions, the edge
functions whose curl vanishes off `S` are one copy of the coefficients for each further removed
face: reading the curl on `S` without `f₀` is an isomorphism. The set `S` is given by a Boolean
test, which restricts the statement to sets with decidable membership. -/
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
          (bool_cases (S f)).elim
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
    (fun _ _ h => M.curlLift_congr law faces (M.completed_congr law faces S f₀ h))
    (fun w f inside => law.trans
      (M.curl_curlLift law faces _ (fun g => law.trans
        (M.classSum_of_connected law faces conn g _) (M.sum_completed law faces S f₀ w)) f)
      (law.trans (M.completed_of_ne law faces S w (fun e => inside.right e.symm))
        (law.of_eq (congrArg (fun b => G.pick b (w f))
          ((M.furtherTest_iff S f₀ f).mpr inside)))))

end Omega.Multigraph
