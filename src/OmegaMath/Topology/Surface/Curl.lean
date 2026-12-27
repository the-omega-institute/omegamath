/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.BigOperators.CommGroup
public import OmegaMath.Algebra.Group.Constructions
public import OmegaMath.Algebra.Group.Signed
public import OmegaMath.Combinatorics.Multigraph

/-!
Omega original.

Curls of edge functions when every edge borders two faces. The vertices of the multigraph are the
faces of a surface, and an edge runs from the face on its left to the face on its right. A face
function is a curl exactly when it sums to zero over every linked class of faces.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {E : Type u} {F : Type v} (M : Multigraph E F)
variable {A : Type w} {relation : A → A → Prop} (G : GroupOps A relation)

/-- The curl of an edge function at a face: the sum over the edges with this left face minus the
sum over the edges with this right face. -/
def curl (c : E → A) (f : F) : A :=
  G.sum M.edges.list (fun e =>
    G.sub (G.pick (M.test.same (M.source e) f) (c e)) (G.pick (M.test.same (M.target e) f) (c e)))

/-- The curl with a sign on every edge: an edge enters its left face with coefficient one and its
right face with minus its sign. The bit true is the sign minus. -/
def signedCurl (sign : E → Bool) (c : E → A) (f : F) : A :=
  G.sum M.edges.list (fun e =>
    G.sub (G.pick (M.test.same (M.source e) f) (c e))
      (G.pick (M.test.same (M.target e) f) (G.signed (sign e) (c e))))

/-- The curl is the signed curl whose signs are all plus. -/
theorem signedCurl_plus (c : E → A) (f : F) :
    Eq (M.signedCurl G (fun _ => .false) c f) (M.curl G c f) := rfl

/-- The sum of a face function over the class of faces linked to `f`. -/
def classSum (faces : Enumeration F) (f : F) (v : F → A) : A :=
  G.sumWhere faces.list (M.linkedTest f) v

/-- After merging the ends of the listed edges, the edge function that moves the value `x` from
the representative of `f` to `f`. -/
def transportAfter (es : List E) : F → A → E → A :=
  List.rec (motive := fun _ => F → A → E → A) (fun _ _ _ => G.zero)
    (fun e es move f x d => G.add (move f x d)
      (G.pick (M.test.same (M.representativeAfter es (M.source e)) (M.representativeAfter es f))
        (G.add (G.single M.edges.test e x d)
          (G.sub (move (M.target e) x d) (move (M.source e) x d))))) es

/-- An edge function whose curl is `v` whenever `v` sums to zero over every linked class. -/
def curlLift (faces : Enumeration F) (v : F → A) (e : E) : A :=
  G.sum faces.list (fun f => M.transportAfter G M.edges.list f (v f) e)

variable {G} (law : G.CommLaws)
include law

/-- The signed curl is a homomorphism. -/
theorem signedCurl_isHom (sign : E → Bool) :
    (G.pointwise E).IsHom (G.pointwise F) (M.signedCurl G sign) :=
  And.intro
    (fun _ _ h _ => law.sum_congr _ (fun e => law.sub_congr (law.pick_congr _ (h e))
      (law.pick_congr _ (law.signed_congr _ (h e)))))
    (fun c d _ => law.trans
      (law.sum_congr _ (fun e => law.trans
        (law.sub_congr (law.pick_add _ (c e) (d e))
          (law.trans (law.pick_congr _ ((law.signed_isHom (sign e)).map_add (c e) (d e)))
            (law.pick_add _ _ _)))
        (law.add_sub_add _ _ _ _)))
      (law.sum_add _ _ _))

/-- The curl is a homomorphism. -/
theorem curl_isHom : (G.pointwise E).IsHom (G.pointwise F) (M.curl G) :=
  M.signedCurl_isHom law (fun _ => .false)

/-- Homomorphisms applied to the values of the signed curl and summed over the faces can be
summed edge by edge: an edge contributes the difference of the values at its two faces. -/
theorem sum_hom_signedCurl {B : Type x} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) (faces : Enumeration F) (sign : E → Bool) {a : F → A → B}
    (hom : ∀ f, G.IsHom H (a f)) (c : E → A) :
    H.eqv (H.sum faces.list (fun f => a f (M.signedCurl G sign c f)))
      (H.sum M.edges.list (fun e =>
        H.sub (a (M.source e) (c e)) (a (M.target e) (G.signed (sign e) (c e))))) :=
  law'.trans (law'.sum_congr _ (fun f => law.map_sum law' (hom f) _ _))
    (law'.trans (law'.sum_swap _ _ _)
      (law'.sum_congr _ (fun e =>
        law'.trans
          (law'.sum_congr faces.list (fun f => law'.trans ((hom f).map_sub law law' _ _)
            (law'.sub_congr (law.map_pick law' (hom f) _ _) (law.map_pick law' (hom f) _ _))))
          (law'.trans (law'.sum_sub _ _ _)
            (law'.sub_congr
              (law'.sum_same faces M.test (M.source e) (fun f => a f (c e)))
              (law'.sum_same faces M.test (M.target e)
                (fun f => a f (G.signed (sign e) (c e)))))))))

/-- Homomorphisms applied to the values of the curl and summed over the faces can be summed edge
by edge. -/
theorem sum_hom_curl {B : Type x} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) (faces : Enumeration F) {a : F → A → B}
    (hom : ∀ f, G.IsHom H (a f)) (c : E → A) :
    H.eqv (H.sum faces.list (fun f => a f (M.curl G c f)))
      (H.sum M.edges.list (fun e => H.sub (a (M.source e) (c e)) (a (M.target e) (c e)))) :=
  M.sum_hom_signedCurl law law' faces (fun _ => .false) hom c

/-- The signed curl of a value on a single edge. -/
theorem signedCurl_single (sign : E → Bool) (e : E) (x : A) (f : F) :
    G.eqv (M.signedCurl G sign (G.single M.edges.test e x) f)
      (G.sub (G.single M.test (M.source e) x f)
        (G.single M.test (M.target e) (G.signed (sign e) x) f)) :=
  law.trans
    (law.sum_congr _ (fun d => law.sub_congr (law.pick_comm _ _ x)
      (law.trans (law.pick_congr _ (law.map_pick law (law.signed_isHom (sign d)) _ x))
        (law.pick_comm _ _ _))))
    (law.trans (law.sum_sub _ _ _)
      (law.sub_congr
        (law.sum_same M.edges M.edges.test e (fun d => G.pick (M.test.same (M.source d) f) x))
        (law.sum_same M.edges M.edges.test e
          (fun d => G.pick (M.test.same (M.target d) f) (G.signed (sign d) x)))))

/-- Face functions that agree on a linked class have the same sum over it. -/
theorem classSum_congr (faces : Enumeration F) (f : F) {v w : F → A}
    (h : ∀ g, M.Linked f g → G.eqv (v g) (w g)) :
    G.eqv (M.classSum G faces f v) (M.classSum G faces f w) :=
  law.sum_congr _ (fun g => law.pick_congr_of (fun t => h g ((M.linkedTest_iff f g).mp t)))

/-- The sum over a linked class is a homomorphism. -/
theorem classSum_isHom (faces : Enumeration F) (f : F) :
    (G.pointwise F).IsHom G (M.classSum G faces f) :=
  And.intro (fun _ _ h => law.sum_congr _ (fun g => law.pick_congr _ (h g)))
    (fun _ _ => law.trans (law.sum_congr _ (fun _ => law.pick_add _ _ _)) (law.sum_add _ _ _))

/-- A homomorphism of the coefficients takes the sum over a linked class to the sum of the
images. -/
theorem map_classSum {B : Type x} {other : B → B → Prop} {H : GroupOps B other}
    (law' : H.CommLaws) {a : A → B} (hom : G.IsHom H a) (faces : Enumeration F) (f : F)
    (v : F → A) :
    H.eqv (a (M.classSum G faces f v)) (M.classSum H faces f (fun g => a (v g))) :=
  law'.trans (law.map_sum law' hom _ _)
    (law'.sum_congr _ (fun g => law.map_pick law' hom _ (v g)))

/-- Sums over a linked class kill curls. -/
theorem classSum_curl (faces : Enumeration F) (c : E → A) (f : F) :
    G.eqv (M.classSum G faces f (M.curl G c)) G.zero :=
  law.trans (M.sum_hom_curl law law faces (fun g => law.pick_isHom (M.linkedTest f g)) c)
    (law.sum_zero _ (fun e => (law.sub_eq_zero_iff _ _).mpr
      (law.of_eq (congrArg (fun b => G.pick b (c e))
        (M.linkedTest_congr f (.edge e))))))

/-- The curl of a transporting edge function is `x` at `f` and `-x` at the representative. -/
theorem curl_transportAfter (es : List E) (f : F) (x : A) (g : F) :
    G.eqv (M.curl G (M.transportAfter G es f x) g)
      (G.sub (G.single M.test f x g) (G.single M.test (M.representativeAfter es f) x g)) :=
  have hom := M.curl_isHom law
  have edges := law.pointwise E
  have faces := law.pointwise F
  let at' (f : F) : A := G.single M.test f x g
  have shift (a b l r : A) :
      G.eqv (G.add (G.sub l r) (G.sub (G.sub r b) (G.sub l a))) (G.sub a b) :=
    law.trans (law.symm (law.add_assoc _ _ _))
      (law.trans (law.add_congr (law.sub_add_sub l r b) (law.neg_sub l a))
        (law.trans (law.add_comm _ _) (law.sub_add_sub a l b)))
  List.rec
    (motive := fun es => ∀ f, G.eqv (M.curl G (M.transportAfter G es f x) g)
      (G.sub (at' f) (at' (M.representativeAfter es f))))
    (fun _ => law.trans (hom.map_zero edges faces g) (law.symm (law.sub_self _)))
    (fun e es ih f =>
      let a := M.representativeAfter es (M.source e)
      let b := M.representativeAfter es (M.target e)
      let step (d : E) : A := G.add (G.single M.edges.test e x d)
        (G.sub (M.transportAfter G es (M.target e) x d) (M.transportAfter G es (M.source e) x d))
      have stepCurl : G.eqv (M.curl G step g) (G.sub (at' a) (at' b)) :=
        law.trans (hom.map_add _ _ g)
          (law.trans (law.add_congr (M.signedCurl_single law (fun _ => .false) e x g)
              (law.trans (hom.map_sub edges faces _ _ g)
                (law.sub_congr (ih (M.target e)) (ih (M.source e)))))
            (shift (at' a) (at' b) (at' (M.source e)) (at' (M.target e))))
      law.trans (hom.map_add _ _ g)
        ((M.redirect_cases a b (M.representativeAfter es f)).elim
          (fun h =>
            have test := (M.test.same_iff a (M.representativeAfter es f)).mpr h.left
            law.trans (law.add_congr (ih f)
              (law.trans (hom.congr (fun d => law.of_eq (congrArg (fun t => G.pick t (step d))
                test)) g) stepCurl))
              (law.trans
                (law.add_congr (law.of_eq (congrArg (fun r => G.sub (at' f) (at' r))
                  h.left.symm)) (law.refl _))
                (law.trans (law.sub_add_sub (at' f) (at' a) (at' b))
                  (law.of_eq (congrArg (fun r => G.sub (at' f) (at' r)) h.right.symm)))))
          (fun h =>
            have test := M.test.of_ne h.left
            law.trans (law.add_congr (ih f)
              (law.trans (hom.congr (fun d => law.of_eq (congrArg (fun t => G.pick t (step d))
                test)) g) (hom.map_zero edges faces g)))
              (law.trans (law.add_zero _)
                (law.of_eq (congrArg (fun r => G.sub (at' f) (at' r)) h.right.symm))))))
    es f

/-- The value `x` can be moved between linked faces: some edge function has the curl that is `x`
at `f`, `-x` at `g` and zero elsewhere. -/
theorem exists_transport (x : A) {f g : F} (h : M.Linked f g) :
    Exists (fun c : E → A => ∀ k, G.eqv (M.curl G c k)
      (G.sub (G.single M.test f x k) (G.single M.test g x k))) :=
  let move (f : F) := M.transportAfter G M.edges.list f x
  Exists.intro ((G.pointwise E).sub (move f) (move g)) (fun k =>
    law.trans ((M.curl_isHom law).map_sub (law.pointwise E) (law.pointwise F) _ _ k)
      (law.trans (law.sub_congr (M.curl_transportAfter law _ f x k)
          (law.trans (M.curl_transportAfter law _ g x k)
            (law.of_eq (congrArg (fun r => G.sub (G.single M.test g x k)
              (G.single M.test r x k)) ((M.linked_iff f g).mp h).symm))))
        (law.trans (law.add_congr (law.refl _) (law.neg_sub _ _))
          (law.sub_add_sub _ _ _))))

/-- The curl of a pointwise finite sum of edge functions is the sum of the curls. -/
theorem curl_sum {I : Type x} (xs : List I) (c : I → E → A) (g : F) :
    G.eqv (M.curl G (fun e => G.sum xs (fun i => c i e)) g)
      (G.sum xs (fun i => M.curl G (c i) g)) :=
  have hom := M.curl_isHom law
  List.rec
    (motive := fun xs => G.eqv (M.curl G (fun e => G.sum xs (fun i => c i e)) g)
      (G.sum xs (fun i => M.curl G (c i) g)))
    (hom.map_zero (law.pointwise E) (law.pointwise F) g)
    (fun i xs ih => law.trans (hom.map_add (c i) (fun e => G.sum xs (fun i => c i e)) g)
      (law.add_congr (law.refl _) ih)) xs

/-- Moving every value to the representative of its class puts the class sums at the
representatives and zero elsewhere. -/
theorem sum_at_representatives (faces : Enumeration F) (v : F → A) (g : F) :
    G.eqv (G.sum faces.list (fun f => G.pick (M.test.same (M.representative f) g) (v f)))
      (G.pick (M.test.same (M.representative g) g) (M.classSum G faces g v)) :=
  (M.test.eq_or_ne (M.representative g) g).elim
    (fun e => law.trans (law.sumWhere_congr faces.list
        (fun f => (M.test.comm (M.representative f) g).trans
          (congrArg (fun r => M.test.same r (M.representative f)) e.symm))
        (fun f => law.refl (v f)))
      (law.of_eq (congrArg (fun t => G.pick t (M.classSum G faces g v))
        ((M.test.same_iff _ g).mpr e)).symm))
    (fun ne => law.trans
      (law.sum_zero faces.list (fun f => law.of_eq
        (congrArg (fun t => G.pick t (v f)) (M.test.of_ne (fun e => ne
          (Eq.subst (motive := fun r => Eq (M.representative r) r) e
            (M.representative_idem f)))))))
      (law.of_eq (congrArg (fun t => G.pick t (M.classSum G faces g v))
        (M.test.of_ne ne)).symm))

/-- A face function that sums to zero over every linked class is the curl of its lift. -/
theorem curl_curlLift (faces : Enumeration F) (v : F → A)
    (h : ∀ f, G.eqv (M.classSum G faces f v) G.zero) (g : F) :
    G.eqv (M.curl G (M.curlLift G faces v) g) (v g) :=
  have rest := law.trans (M.sum_at_representatives law faces v g)
    (law.trans (law.pick_congr _ (h g)) (law.pick_zero _))
  law.trans (M.curl_sum law faces.list (fun f => M.transportAfter G M.edges.list f (v f)) g)
    (law.trans (law.sum_congr _ (fun f => M.curl_transportAfter law M.edges.list f (v f) g))
      (law.trans (law.sum_sub _ _ _)
        (law.trans (law.sub_congr (law.sum_same' faces M.test g v) rest) (law.sub_zero (v g)))))

/-- A face function is the curl of an edge function exactly when it sums to zero over every linked
class of faces. -/
theorem mem_range_curl_iff (faces : Enumeration F) (v : F → A) :
    Iff (Exists (fun c : E → A => ∀ f, G.eqv (M.curl G c f) (v f)))
      (∀ f, G.eqv (M.classSum G faces f v) G.zero) :=
  Iff.intro
    (fun h f => h.elim (fun c e => law.trans
      (law.sum_congr _ (fun g => law.pick_congr _ (law.symm (e g))))
      (M.classSum_curl law faces c f)))
    (fun h => Exists.intro (M.curlLift G faces v) (M.curl_curlLift law faces v h))

end Omega.Multigraph
