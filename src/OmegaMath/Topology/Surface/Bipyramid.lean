/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Data.Cycle
public import OmegaMath.Topology.Surface.FaceRemoval
public import OmegaMath.Topology.Surface.Gradient

/-!
Omega original.

The bipyramid over a finite cycle: two poles, one rim vertex, three edges and two triangles for
each element of the cycle. Its gradients and curls form an exact sequence for every commutative
coefficient group, and removing faces leaves one free coefficient for each further removed face.
The octahedron is the bipyramid over the cycle with four elements.
-/

noncomputable section

@[expose] public section

namespace Omega.Multigraph

variable {I : Type u} (C : Cycle I)

/-- The edges of the bipyramid and their faces. Edge `inl i` joins the rim vertex `i` to the next
one, and edge `inr (b, i)` joins the pole `b` to the rim vertex `i`. Face `(b, i)` is spanned by
the pole `b` and the rim edge `i`. The source is the left face and the target the right face. -/
def bipyramid : Multigraph (Sum I (Prod Bool I)) (Prod Bool I) where
  edges := C.enum.sum (.prod .bool C.enum)
  test := .prod .bool C.enum.test
  source := fun e => Sum.rec (motive := fun _ => Prod Bool I) (fun i => ⟨.false, i⟩)
    (fun s => ⟨s.fst, Bool.rec (motive := fun _ => I) s.snd (C.prev s.snd) s.fst⟩) e
  target := fun e => Sum.rec (motive := fun _ => Prod Bool I) (fun i => ⟨.true, i⟩)
    (fun s => ⟨s.fst, Bool.rec (motive := fun _ => I) (C.prev s.snd) s.snd s.fst⟩) e

/-- The edges of the bipyramid and their end vertices. Vertex `inl b` is a pole and vertex
`inr i` lies on the rim. -/
def bipyramidEdges : Multigraph (Sum I (Prod Bool I)) (Sum Bool I) where
  edges := C.enum.sum (.prod .bool C.enum)
  test := .sum .bool C.enum.test
  source := fun e => Sum.rec (motive := fun _ => Sum Bool I) Sum.inr (fun s => .inl s.fst) e
  target := fun e => Sum.rec (motive := fun _ => Sum Bool I) (fun i => .inr (C.next i))
    (fun s => .inr s.snd) e

/-- The finite type of the faces of the bipyramid. -/
def bipyramidFaces : Enumeration (Prod Bool I) := .prod .bool C.enum

/-- Any two faces of the bipyramid are linked. -/
theorem bipyramid_linked (f g : Prod Bool I) : (bipyramid C).Linked f g :=
  have around (i : I) : (bipyramid C).Linked ⟨.false, C.base⟩ ⟨.false, i⟩ :=
    C.induct (fun i => (bipyramid C).Linked ⟨.false, C.base⟩ ⟨.false, i⟩) (.refl _)
      (fun i ih => ih.trans (Eq.subst
        (motive := fun j => (bipyramid C).Linked ⟨.false, j⟩ ⟨.false, C.next i⟩) (C.prev_next i)
        (Linked.edge (M := bipyramid C) (.inr ⟨.false, C.next i⟩)).symm)) i
  have all (f : Prod Bool I) : (bipyramid C).Linked ⟨.false, C.base⟩ f :=
    Bool.rec (motive := fun b => (bipyramid C).Linked ⟨.false, C.base⟩ ⟨b, f.snd⟩)
      (around f.snd)
      ((around f.snd).trans (Linked.edge (M := bipyramid C) (.inl f.snd))) f.fst
  (all f).symm.trans (all g)

variable {A : Type w} {relation : A → A → Prop} {G : GroupOps A relation} (law : G.CommLaws)
include law

private theorem sum_prev (i : I) (x : I → A) :
    G.eqv (G.sum C.enum.list (fun j => G.pick (C.enum.test.same (C.prev j) i) (x j)))
      (x (C.next i)) :=
  law.trans (law.sumWhere_congr C.enum.list (fun j => BinaryCochain.eq_of_true_iff _ _
      ((C.enum.test.same_iff _ _).trans ((C.prev_eq_iff i j).trans
        (C.enum.test.same_iff j (C.next i)).symm)))
      (fun j => law.refl (x j)))
    (law.sum_same' C.enum C.enum.test (C.next i) x)

omit C in
private theorem sum_pairs (T : Enumeration I) (v : Prod Bool I → A) :
    G.eqv (G.sum (Enumeration.prod .bool T).list v)
      (G.add (G.sum T.list (fun i => v ⟨.false, i⟩)) (G.sum T.list (fun i => v ⟨.true, i⟩))) :=
  law.trans (law.sum_imagesThen (Prod.mk Bool.false) T.list
      (imagesThen (Prod.mk Bool.true) T.list .nil) v)
    (law.add_congr (law.refl _) (law.trans
      (law.sum_imagesThen (Prod.mk Bool.true) T.list .nil v) (law.add_zero _)))

private theorem curl_parts (c : Sum I (Prod Bool I) → A) (f : Prod Bool I) :
    G.eqv ((bipyramid C).curl G c f)
      (let term (e : Sum I (Prod Bool I)) : A :=
        G.sub (G.pick ((bipyramid C).test.same ((bipyramid C).source e) f) (c e))
          (G.pick ((bipyramid C).test.same ((bipyramid C).target e) f) (c e))
      G.add (G.sum C.enum.list (fun i => term (.inl i)))
        (G.add (G.sum C.enum.list (fun i => term (.inr ⟨.false, i⟩)))
          (G.sum C.enum.list (fun i => term (.inr ⟨.true, i⟩))))) :=
  law.trans (law.sum_imagesThen Sum.inl C.enum.list _ _) (law.add_congr (law.refl _)
    (law.trans (law.sum_imagesThen Sum.inr _ _ _) (law.trans (law.add_zero _)
      (sum_pairs law C.enum _))))

/-- The curl at a face of the first pole: the rim edge plus the edge to its first end minus the
edge to its second end. -/
theorem bipyramid_curl_false (c : Sum I (Prod Bool I) → A) (i : I) :
    G.eqv ((bipyramid C).curl G c ⟨.false, i⟩)
      (G.sub (G.add (c (.inl i)) (c (.inr ⟨.false, i⟩))) (c (.inr ⟨.false, C.next i⟩))) :=
  law.trans (curl_parts C law c ⟨.false, i⟩) (law.trans
    (law.add_congr
      (law.trans (law.sum_congr _ (fun _ => law.sub_zero _))
        (law.sum_same' C.enum C.enum.test i (fun j => c (.inl j))))
      (law.trans
        (law.add_congr
          (law.trans (law.sum_sub _ _ _) (law.sub_congr
            (law.sum_same' C.enum C.enum.test i (fun j => c (.inr ⟨.false, j⟩)))
            (sum_prev C law i (fun j => c (.inr ⟨.false, j⟩)))))
          (law.sum_zero _ (fun _ => law.sub_self G.zero)))
        (law.add_zero _)))
    (law.symm (law.add_assoc _ _ _)))

/-- The curl at a face of the second pole: the edge to the second end of the rim edge minus the
rim edge minus the edge to its first end. -/
theorem bipyramid_curl_true (c : Sum I (Prod Bool I) → A) (i : I) :
    G.eqv ((bipyramid C).curl G c ⟨.true, i⟩)
      (G.sub (G.sub (c (.inr ⟨.true, C.next i⟩)) (c (.inl i))) (c (.inr ⟨.true, i⟩))) :=
  law.trans (curl_parts C law c ⟨.true, i⟩) (law.trans
    (law.add_congr
      (law.trans (law.sum_congr _ (fun _ => law.zero_sub _)) (law.trans (law.sum_neg _ _)
        (law.neg_congr (law.sum_same' C.enum C.enum.test i (fun j => c (.inl j))))))
      (law.trans
        (law.add_congr (law.sum_zero _ (fun _ => law.sub_self G.zero))
          (law.trans (law.sum_sub _ _ _) (law.sub_congr
            (sum_prev C law i (fun j => c (.inr ⟨.true, j⟩)))
            (law.sum_same' C.enum C.enum.test i (fun j => c (.inr ⟨.true, j⟩))))))
        (law.zero_add _)))
    (law.trans (law.symm (law.add_assoc _ _ _)) (law.add_congr (law.add_comm _ _) (law.refl _))))

/-- The potential of a closed edge function: zero at the first pole, and at the rim the values of
the edges from that pole. The value at the second pole is read at one rim vertex. -/
def bipyramidPotential (_law : G.CommLaws) (c : Sum I (Prod Bool I) → A) (v : Sum Bool I) : A :=
  Sum.rec (motive := fun _ => A)
    (fun b => Bool.rec (motive := fun _ => A) G.zero
      (G.sub (c (.inr ⟨.false, C.base⟩)) (c (.inr ⟨.true, C.base⟩))) b)
    (fun i => c (.inr ⟨.false, i⟩)) v

/-- An edge function of the bipyramid is closed exactly when it is a gradient. -/
theorem bipyramid_closed_iff (c : Sum I (Prod Bool I) → A) :
    Iff ((bipyramid C).Closed G c) ((bipyramidEdges C).IsGradient G c) :=
  Iff.intro
    (fun closed =>
      have lower (i : I) : G.eqv (G.add (c (.inl i)) (c (.inr ⟨.false, i⟩)))
          (c (.inr ⟨.false, C.next i⟩)) :=
        (law.sub_eq_zero_iff _ _).mp
          (law.trans (law.symm (bipyramid_curl_false C law c i)) (closed ⟨.false, i⟩))
      have upper (i : I) : G.eqv (G.sub (c (.inr ⟨.true, C.next i⟩)) (c (.inl i)))
          (c (.inr ⟨.true, i⟩)) :=
        (law.sub_eq_zero_iff _ _).mp
          (law.trans (law.symm (bipyramid_curl_true C law c i)) (closed ⟨.true, i⟩))
      have pole (i : I) : G.eqv (G.sub (c (.inr ⟨.false, i⟩)) (c (.inr ⟨.true, i⟩)))
          (G.sub (c (.inr ⟨.false, C.base⟩)) (c (.inr ⟨.true, C.base⟩))) :=
        C.induct (fun i => G.eqv (G.sub (c (.inr ⟨.false, i⟩)) (c (.inr ⟨.true, i⟩)))
            (G.sub (c (.inr ⟨.false, C.base⟩)) (c (.inr ⟨.true, C.base⟩)))) (law.refl _)
          (fun i ih => law.trans (law.symm (law.trans
            (law.sub_congr (law.refl _) (law.symm (upper i)))
            (law.trans (law.add_congr (law.refl _) (law.neg_sub _ _))
              (law.trans (law.symm (law.add_assoc _ _ _)) (law.sub_congr
                (law.trans (law.add_comm _ _) (lower i)) (law.refl _)))))) ih) i
      Exists.intro (bipyramidPotential C law c) (fun e => Sum.rec
        (motive := fun e => G.eqv (c e)
          ((bipyramidEdges C).gradient G (bipyramidPotential C law c) e))
        (fun i => law.symm (law.trans (law.sub_congr (law.symm (lower i)) (law.refl _))
          (law.add_sub_cancel _ _)))
        (fun s => Bool.rec (motive := fun b => G.eqv (c (.inr ⟨b, s.snd⟩))
            ((bipyramidEdges C).gradient G (bipyramidPotential C law c) (.inr ⟨b, s.snd⟩)))
          (law.symm (law.sub_zero _))
          (law.symm (law.trans (law.sub_congr (law.refl _) (law.symm (pole s.snd)))
            (law.sub_sub_self _ _))) s.fst) e))
    (fun gradient => gradient.elim (fun _ e f =>
      Bool.rec (motive := fun b => G.eqv ((bipyramid C).curl G c ⟨b, f.snd⟩) G.zero)
        (law.trans (bipyramid_curl_false C law c f.snd) ((law.sub_eq_zero_iff _ _).mpr
          (law.trans (law.add_congr (e (.inl f.snd)) (e (.inr ⟨.false, f.snd⟩)))
            (law.trans (law.sub_add_sub _ _ _)
              (law.symm (e (.inr ⟨.false, C.next f.snd⟩)))))))
        (law.trans (bipyramid_curl_true C law c f.snd) ((law.sub_eq_zero_iff _ _).mpr
          (law.trans (law.sub_congr (e (.inr ⟨.true, C.next f.snd⟩)) (e (.inl f.snd)))
            (law.trans (law.add_congr (law.refl _) (law.neg_sub _ _))
              (law.trans (law.add_comm _ _) (law.trans (law.sub_add_sub _ _ _)
                (law.symm (e (.inr ⟨.true, f.snd⟩)))))))))
        f.fst))

/-- The bipyramid over a finite cycle has the cohomology of a sphere for every commutative
coefficient group: a gradient vanishes only for constant vertex functions, the closed edge
functions are the gradients, and the curls are the face functions of total sum zero. The cycle
`Cycle.fin n` gives the bipyramid with `n + 1` rim vertices. -/
theorem bipyramid_exact :
    And (∀ g : Sum Bool I → A, Iff (∀ e, G.eqv ((bipyramidEdges C).gradient G g e) G.zero)
        (Exists (fun a => ∀ v, G.eqv (g v) a)))
      (And (∀ c : Sum I (Prod Bool I) → A,
          Iff ((bipyramid C).Closed G c) ((bipyramidEdges C).IsGradient G c))
        (∀ v : Prod Bool I → A,
          Iff (Exists (fun c : Sum I (Prod Bool I) → A =>
              ∀ f, G.eqv ((bipyramid C).curl G c f) (v f)))
            (G.eqv (G.sum (bipyramidFaces C).list v) G.zero))) :=
  And.intro
    (fun g => Iff.intro
      (fun h =>
        have pole (b : Bool) (i : I) : G.eqv (g (.inr i)) (g (.inl b)) :=
          (law.sub_eq_zero_iff _ _).mp (h (.inr ⟨b, i⟩))
        Exists.intro (g (.inr C.base)) (fun v => Sum.rec
          (motive := fun v => G.eqv (g v) (g (.inr C.base)))
          (fun b => law.symm (pole b C.base))
          (fun i => law.trans (pole .true i) (law.symm (pole .true C.base))) v))
      (fun h _ => h.elim (fun _ e' => (law.sub_eq_zero_iff _ _).mpr
        (law.trans (e' _) (law.symm (e' _))))))
    (And.intro (bipyramid_closed_iff C law)
      (mem_range_curl_iff_sum (bipyramid C) law (bipyramidFaces C) (bipyramid_linked C)))

/-- On the bipyramid, the edge functions whose curl vanishes off `S`, modulo gradients, satisfy the
laws of a commutative group. -/
theorem bipyramid_closedOffModGradients_laws (S : Prod Bool I → Prop) :
    (((bipyramid C).closedOffGroup law S).quotient
      (fun c => (bipyramidEdges C).IsGradient G c.val)).CommLaws :=
  ((bipyramid C).closedOffGroup_laws law S).quotient _
    ((law.pointwise _).comap_subgroup ((bipyramid C).closedOff_isSubgroup law S)
      ((bipyramidEdges C).isGradient_isSubgroup law))

/-- Remove a set `S` of faces from the bipyramid, and let `f₀` be one of them. First cohomology
is one copy of the coefficients for each further removed face, read off by the curl, for every
commutative coefficient group. A Boolean test decides which faces lie in `S`, which
restricts the statement to such sets. Some hypothesis on `S` is needed: for arbitrary sets the
statement would make every proposition false or not false. -/
theorem bipyramid_removed_faces (S : Prod Bool I → Bool) (f₀ : Prod Bool I)
    (removed : Eq (S f₀) .true) :
    (((bipyramid C).closedOffGroup law (fun f => Eq (S f) .true)).quotient
        (fun c => (bipyramidEdges C).IsGradient G c.val)).IsIso
      (G.functionsOn (fun f => And (Eq (S f) .true) (Not (Eq f f₀))))
      (fun c => (bipyramid C).curl G c.val)
      ((bipyramid C).removedLift law (bipyramidFaces C) (bipyramid_linked C) S f₀ removed) :=
  GroupOps.IsIso.of_quotient_iff
    (N := fun c : Subtype ((bipyramid C).ClosedOff G (fun f => Eq (S f) .true)) =>
      (bipyramid C).Closed G c.val)
    (fun c => bipyramid_closed_iff C law c.val)
    ((bipyramid C).removed_faces_equiv law (bipyramidFaces C) (bipyramid_linked C) S f₀ removed)

end Omega.Multigraph
