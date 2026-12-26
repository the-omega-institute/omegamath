/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Algebra.Heap.Instances
public import OmegaMath.Combinatorics.Cochain.Annulus
public import OmegaMath.Topology.Surface.Bipyramid

/-!
Omega original.

The octahedron with coefficients in the two-element group is the bipyramid over the cycle with
four elements: the curl, the gradient and the face-removal condition of binary edge labellings are
those of the bipyramid. The general theorems then give the range of the binary curl.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The two-element group with its operations compared by equality. -/
def bits : GroupOps Bool (@Eq Bool) := bitGroup.toGroupOps

/-- The two-element group satisfies the laws of a commutative group. -/
theorem bits_laws : bits.CommLaws :=
  And.intro (AddGroup.toGroupOps_laws bitGroup_laws) xor_comm

/-- The equator of the octahedron. Element `(s, false)` is the vertex `s` of the first class and
`(s, true)` is the vertex `s` of the second class; each is followed by the vertex `s` of the second
class or the vertex opposite to `s` in the first. -/
def equator : Cycle (Prod Bool Bool) where
  enum := .prod .bool .bool
  base := ⟨.false, .false⟩
  next := fun i => ⟨xor i.fst i.snd, i.snd.not⟩
  prev := fun i => ⟨xor i.fst i.snd.not, i.snd.not⟩
  next_prev := fun ⟨s, k⟩ => Bool.rec (Bool.rec rfl rfl k) (Bool.rec rfl rfl k) s
  prev_next := fun ⟨s, k⟩ => Bool.rec (Bool.rec rfl rfl k) (Bool.rec rfl rfl k) s
  induct := fun P start step ⟨s, k⟩ =>
    have first : P ⟨.false, .true⟩ := step _ start
    have second : P ⟨.true, .false⟩ := step _ first
    have third : P ⟨.true, .true⟩ := step _ second
    Bool.rec (motive := fun s => P ⟨s, k⟩)
      (Bool.rec (motive := fun k => P ⟨.false, k⟩) start first k)
      (Bool.rec (motive := fun k => P ⟨.true, k⟩) second third k) s

/-- A binary edge labelling of the octahedron as an edge function of the bipyramid. The third
class consists of the two poles. -/
def Edge.onBipyramid (f : Edge Bool Bool Bool)
    (e : Sum (Prod Bool Bool) (Prod Bool (Prod Bool Bool))) : Bool :=
  Sum.rec (motive := fun _ => Bool)
    (fun i => Bool.rec (motive := fun _ => Bool) (f.ab i.fst i.fst) (f.ab i.fst.not i.fst) i.snd)
    (fun p => Bool.rec (motive := fun _ => Bool) (f.ac p.snd.fst p.fst) (f.bc p.snd.fst p.fst)
      p.snd.snd) e

/-- An edge function of the bipyramid as a binary edge labelling of the octahedron. -/
def Edge.ofBipyramid (c : Sum (Prod Bool Bool) (Prod Bool (Prod Bool Bool)) → Bool) :
    Edge Bool Bool Bool :=
  ⟨fun a b => c (.inl ⟨b, xor a b⟩), fun a z => c (.inr ⟨z, ⟨a, .false⟩⟩),
    fun b z => c (.inr ⟨z, ⟨b, .true⟩⟩)⟩

/-- A binary vertex labelling of the octahedron as a vertex function of the bipyramid. -/
def Potential.onBipyramid (g : Potential Bool Bool Bool) (v : Sum Bool (Prod Bool Bool)) : Bool :=
  Sum.rec (motive := fun _ => Bool) g.c
    (fun i => Bool.rec (motive := fun _ => Bool) (g.a i.fst) (g.b i.fst) i.snd) v

/-- The face of the bipyramid that is the face `(a, b, c)` of the octahedron. -/
def octahedronFace (a b c : Bool) : Prod Bool (Prod Bool Bool) := ⟨c, ⟨b, xor a b⟩⟩

/-- Both ways of writing an edge function carry the same values. -/
theorem onBipyramid_ofBipyramid (c : Sum (Prod Bool Bool) (Prod Bool (Prod Bool Bool)) → Bool)
    (e : Sum (Prod Bool Bool) (Prod Bool (Prod Bool Bool))) :
    Eq ((Edge.ofBipyramid c).onBipyramid e) (c e) :=
  Sum.rec (motive := fun e => Eq ((Edge.ofBipyramid c).onBipyramid e) (c e))
    (fun ⟨s, k⟩ => Bool.rec (motive := fun s =>
        Eq ((Edge.ofBipyramid c).onBipyramid (.inl ⟨s, k⟩)) (c (.inl ⟨s, k⟩)))
      (Bool.rec rfl rfl k) (Bool.rec rfl rfl k) s)
    (fun ⟨_, ⟨_, k⟩⟩ => Bool.rec rfl rfl k) e

/-- The curl of the bipyramid over the equator is the curl of binary edge labellings. -/
theorem curl_onBipyramid (f : Edge Bool Bool Bool) (a b c : Bool) :
    Eq ((Multigraph.bipyramid equator).curl bits f.onBipyramid (octahedronFace a b c))
      (d1 f a b c) :=
  let value (s k c : Bool) : Bool :=
    (Multigraph.bipyramid equator).curl bits f.onBipyramid ⟨c, ⟨s, k⟩⟩
  have swap (p q r : Bool) : Eq (xor (xor p q) r) (xor (xor p r) q) :=
    identity3 (fun p q r => xor (xor p q) r) (fun p q r => xor (xor p r) q) rfl p q r
  have turn (p q r : Bool) : Eq (xor (xor p q) r) (xor (xor q r) p) :=
    identity3 (fun p q r => xor (xor p q) r) (fun p q r => xor (xor q r) p) rfl p q r
  have direct (s : Bool) : Eq (value s .false c) (d1 f s s c) :=
    Bool.rec (motive := fun c => Eq (value s .false c) (d1 f s s c))
      ((Multigraph.bipyramid_curl_false equator bits_laws f.onBipyramid ⟨s, .false⟩).trans
        (Bool.rec (motive := fun s => Eq (xor (xor (f.ab s s) (f.ac s .false))
          (f.bc (xor s .false) .false)) (d1 f s s .false)) rfl rfl s))
      ((Multigraph.bipyramid_curl_true equator bits_laws f.onBipyramid ⟨s, .false⟩).trans
        ((turn _ _ _).trans (Bool.rec (motive := fun s => Eq (xor (xor (f.ab s s) (f.ac s .true))
          (f.bc (xor s .false) .true)) (d1 f s s .true)) rfl rfl s))) c
  have crossed (s : Bool) : Eq (value s .true c) (d1 f s.not s c) :=
    Bool.rec (motive := fun c => Eq (value s .true c) (d1 f s.not s c))
      ((Multigraph.bipyramid_curl_false equator bits_laws f.onBipyramid ⟨s, .true⟩).trans
        ((swap _ _ _).trans (Bool.rec (motive := fun s => Eq (xor (xor (f.ab s.not s)
          (f.ac (xor s .true) .false)) (f.bc s .false)) (d1 f s.not s .false)) rfl rfl s)))
      ((Multigraph.bipyramid_curl_true equator bits_laws f.onBipyramid ⟨s, .true⟩).trans
        ((congrArg (fun x => xor x (f.bc s .true)) (xor_comm _ _)).trans
          (Bool.rec (motive := fun s => Eq (xor (xor (f.ab s.not s)
          (f.ac (xor s .true) .true)) (f.bc s .true)) (d1 f s.not s .true)) rfl rfl s))) c
  Bool.rec (motive := fun a => Eq (value b (xor a b) c) (d1 f a b c))
    (Bool.rec (motive := fun b => Eq (value b (xor .false b) c) (d1 f .false b c))
      (direct .false) (crossed .true) b)
    (Bool.rec (motive := fun b => Eq (value b (xor .true b) c) (d1 f .true b c))
      (crossed .false) (direct .true) b) a

/-- Every face of the bipyramid over the equator is a face of the octahedron. -/
theorem octahedronFace_cover (P : Prod Bool (Prod Bool Bool) → Prop)
    (h : ∀ a b c, P (octahedronFace a b c)) (f : Prod Bool (Prod Bool Bool)) : P f :=
  let Q (c s k : Bool) : Prop := P ⟨c, ⟨s, k⟩⟩
  Bool.rec (motive := fun k => Q f.fst f.snd.fst k)
    (Bool.rec (motive := fun s => Q f.fst s .false) (h .false .false f.fst)
      (h .true .true f.fst) f.snd.fst)
    (Bool.rec (motive := fun s => Q f.fst s .true) (h .true .false f.fst)
      (h .false .true f.fst) f.snd.fst) f.snd.snd

/-- A binary edge labelling has zero curl exactly when it is closed on the bipyramid. -/
theorem closed_onBipyramid_iff (f : Edge Bool Bool Bool) :
    Iff ((Multigraph.bipyramid equator).Closed bits f.onBipyramid)
      (∀ a b c, Eq (d1 f a b c) .false) :=
  Iff.intro (fun h a b c => (curl_onBipyramid f a b c).symm.trans (h (octahedronFace a b c)))
    (fun h => octahedronFace_cover _ (fun a b c => (curl_onBipyramid f a b c).trans (h a b c)))

/-- A binary edge labelling is the gradient of a binary vertex labelling exactly when this holds
on the bipyramid. -/
theorem gradient_onBipyramid_iff (f : Edge Bool Bool Bool) (g : Potential Bool Bool Bool) :
    Iff (∀ e, Eq (f.onBipyramid e)
        ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid e))
      (Edge.Same f (d0 g)) :=
  Iff.intro
    (fun h => And.intro
      (fun a b => Bool.rec (motive := fun a => Eq (f.ab a b) (xor (g.a a) (g.b b)))
        (Bool.rec (motive := fun b => Eq (f.ab .false b) (xor (g.a .false) (g.b b)))
          ((h (.inl ⟨.false, .false⟩)).trans (xor_comm _ _)) (h (.inl ⟨.true, .true⟩)) b)
        (Bool.rec (motive := fun b => Eq (f.ab .true b) (xor (g.a .true) (g.b b)))
          (h (.inl ⟨.false, .true⟩)) ((h (.inl ⟨.true, .false⟩)).trans (xor_comm _ _)) b) a)
      (And.intro (fun a c => h (.inr ⟨c, ⟨a, .false⟩⟩)) (fun b c => h (.inr ⟨c, ⟨b, .true⟩⟩))))
    (fun h e => Sum.rec (motive := fun e => Eq (f.onBipyramid e)
        ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid e))
      (fun i => Bool.rec (motive := fun k => Eq (f.onBipyramid (.inl ⟨i.fst, k⟩))
          ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid (.inl ⟨i.fst, k⟩)))
        (Bool.rec (motive := fun s => Eq (f.onBipyramid (.inl ⟨s, .false⟩))
            ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid (.inl ⟨s, .false⟩)))
          ((h.left .false .false).trans (xor_comm _ _))
          ((h.left .true .true).trans (xor_comm _ _)) i.fst)
        (Bool.rec (motive := fun s => Eq (f.onBipyramid (.inl ⟨s, .true⟩))
            ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid (.inl ⟨s, .true⟩)))
          (h.left .true .false) (h.left .false .true) i.fst) i.snd)
      (fun p => Bool.rec (motive := fun k => Eq (f.onBipyramid (.inr ⟨p.fst, ⟨p.snd.fst, k⟩⟩))
          ((Multigraph.bipyramidEdges equator).gradient bits g.onBipyramid
            (.inr ⟨p.fst, ⟨p.snd.fst, k⟩⟩)))
        (h.right.left p.snd.fst p.fst) (h.right.right p.snd.fst p.fst) p.snd.snd) e)

/-- The curl of a binary edge labelling vanishes off an antipodal pair of faces exactly when the
edge function on the bipyramid is closed off these two faces. -/
theorem closedOff_onBipyramid_iff (x y z : Bool) (f : Edge Bool Bool Bool) :
    Iff ((Multigraph.bipyramid equator).ClosedOff bits (fun k => Exists (fun a => Exists (fun b =>
        Exists (fun c => And (Antipodal x y z a b c) (Eq k (octahedronFace a b c))))))
          f.onBipyramid) (ClosedOff x y z f) :=
  have inj {a b c a' b' c' : Bool} (h : Eq (octahedronFace a b c) (octahedronFace a' b' c')) :
      And (Eq a a') (And (Eq b b') (Eq c c')) :=
    have second : Eq b b' := congrArg (fun k => k.snd.fst) h
    And.intro
      ((xor_twice a b).symm.trans ((xor_congr (congrArg (fun k => k.snd.snd) h) second).trans
        (xor_twice a' b')))
      (And.intro second (congrArg Prod.fst h))
  Iff.intro
    (fun h a b c off => (curl_onBipyramid f a b c).symm.trans
      (h (octahedronFace a b c) (fun found => found.elim (fun a' found =>
        found.elim (fun b' found => found.elim (fun _ both =>
          have same := inj both.right
          off (Eq.subst (motive := fun a => Antipodal x y z a b c) same.left.symm
            (Eq.subst (motive := fun b => Antipodal x y z a' b c) same.right.left.symm
              (Eq.subst (motive := fun c => Antipodal x y z a' b' c) same.right.right.symm
                both.left)))))))))
    (fun h => octahedronFace_cover _ (fun a b c off => (curl_onBipyramid f a b c).trans
      (h a b c (fun pair => off (Exists.intro a (Exists.intro b (Exists.intro c
        (And.intro pair rfl))))))))

private theorem sum_faces (v : Prod Bool (Prod Bool Bool) → Bool) :
    Eq (bits.sum (Multigraph.bipyramidFaces equator).list v)
      (parity3 (fun a b c => v (octahedronFace a b c))) :=
  have four (p q r s y : Bool) : Eq (xor p (xor q (xor r (xor s y))))
      (xor (xor (xor p s) (xor q r)) y) :=
    identity6 (fun p q r s y _ => xor p (xor q (xor r (xor s y))))
      (fun p q r s y _ => xor (xor (xor p s) (xor q r)) y) rfl p q r s y .false
  have half (c y : Bool) : Eq
      (xor (v ⟨c, ⟨.false, .false⟩⟩) (xor (v ⟨c, ⟨.false, .true⟩⟩)
        (xor (v ⟨c, ⟨.true, .false⟩⟩) (xor (v ⟨c, ⟨.true, .true⟩⟩) y))))
      (xor (parity2 (fun a b => v (octahedronFace a b c))) y) := four _ _ _ _ y
  (half .false _).trans ((congrArg (xor _) ((half .true .false).trans
      (identity1 (fun p => xor p .false) (fun p => p) rfl _))).trans
    (parity2_xor (fun a b => v (octahedronFace a b .false))
      (fun a b => v (octahedronFace a b .true))).symm)

/-- A binary face labelling of the octahedron is the curl of an edge labelling exactly when its
eight values have even parity. -/
theorem exists_curl_iff_parity (F : Bool → Bool → Bool → Bool) :
    Iff (Exists (fun f : Edge Bool Bool Bool => ∀ a b c, Eq (d1 f a b c) (F a b c)))
      (Eq (parity3 F) .false) :=
  let v (k : Prod Bool (Prod Bool Bool)) : Bool := F (xor k.snd.snd k.snd.fst) k.snd.fst k.fst
  have value (a b c : Bool) : Eq (v (octahedronFace a b c)) (F a b c) :=
    congrArg (fun a => F a b c) (xor_twice a b)
  have total := (sum_faces v).trans (parity3_congr value)
  have range := (Multigraph.bipyramid_exact equator bits_laws).right.right v
  Iff.intro
    (fun h => h.elim (fun f e => total.symm.trans (range.mp (Exists.intro f.onBipyramid
      (octahedronFace_cover _ (fun a b c =>
        (curl_onBipyramid f a b c).trans ((e a b c).trans (value a b c).symm)))))))
    (fun h => (range.mpr (total.trans h)).elim (fun c e =>
      Exists.intro (Edge.ofBipyramid c) (fun x y z =>
        (curl_onBipyramid (Edge.ofBipyramid c) x y z).symm.trans
          ((((Multigraph.bipyramid equator).curl_isHom bits_laws).congr
            (onBipyramid_ofBipyramid c) (octahedronFace x y z)).trans
            ((e (octahedronFace x y z)).trans (value x y z))))))

/-- The Boolean test in the statement about removed faces cannot be dropped. Already on the
octahedron, if for every set `S` of faces and every face in it arbitrary curls could be prescribed
at the other faces of `S` by an edge function that is closed off `S`, then every proposition would
be false or not false. -/
theorem prescribed_curls_need_test
    (h : ∀ (S : Prod Bool (Prod Bool Bool) → Prop) (f₀ : Prod Bool (Prod Bool Bool)), S f₀ →
      ∀ w : Prod Bool (Prod Bool Bool) → Bool, Exists (fun c =>
        And ((Multigraph.bipyramid equator).ClosedOff bits S c)
          (∀ f, S f → Not (Eq f f₀) →
            Eq ((Multigraph.bipyramid equator).curl bits c f) (w f)))) (p : Prop) :
    Or (Not p) (Not (Not p)) :=
  let first := octahedronFace .false .false .false
  let second := octahedronFace .false .false .true
  have apart : Not (Eq second first) := fun e =>
    Bool.ne_false_of_eq_true rfl (congrArg Prod.fst e)
  (h (fun f => Or (Eq f first) p) first (Or.inl rfl) (fun _ => .true)).elim (fun c e =>
    (bool_cases ((Multigraph.bipyramid equator).curl bits c second)).elim
      (fun zero => Or.inl (fun hp =>
        Bool.ne_false_of_eq_true (e.right second (Or.inr hp) apart) zero))
      (fun one => Or.inr (fun hn => Bool.ne_false_of_eq_true one
        (e.left second (fun hs => hs.elim apart hn)))))

/-- The Boolean test in the statement about second cohomology cannot be dropped either. Already on
the sphere with two faces, if every face function were a curl off `S` as soon as it is impossible
that no face lies in `S`, then every proposition would be false or not false. -/
theorem curl_off_needs_test
    (h : ∀ S : Prod Bool (Fin Nat.zero.succ) → Prop, Not (∀ f, Not (S f)) →
      ∀ v : Prod Bool (Fin Nat.zero.succ) → Bool, Exists (fun c => ∀ f, Not (S f) →
        Eq ((Multigraph.bipyramid (Cycle.fin Nat.zero)).curl bits c f) (v f))) (p : Prop) :
    Or (Not p) (Not (Not p)) :=
  let only : Fin Nat.zero.succ := (Cycle.fin Nat.zero).base
  let S (f : Prod Bool (Fin Nat.zero.succ)) : Prop :=
    Bool.rec (motive := fun _ => Prop) p (Not p) f.fst
  (h S (fun none => none ⟨.true, only⟩ (none ⟨.false, only⟩)) (fun f => f.fst)).elim (fun c e =>
    let x (b : Bool) : Bool := (Multigraph.bipyramid (Cycle.fin Nat.zero)).curl bits c ⟨b, only⟩
    have total : Eq (xor (x .false) (x .true)) .false :=
      (congrArg (xor (x .false)) (identity1 (fun b => b) (fun b => xor b .false) rfl _)).trans
        (((Multigraph.bipyramid_exact (Cycle.fin Nat.zero) bits_laws).right.right _).mp
          (Exists.intro c (fun _ => rfl)))
    (bool_cases (x .false)).elim
      (fun zero => Or.inl (fun hp => Bool.ne_false_of_eq_true
        (e ⟨.true, only⟩ (fun hn => hn hp))
        (((xor_eq_false_iff _ _).mp total).symm.trans zero)))
      (fun one => Or.inr (fun hn => Bool.ne_false_of_eq_true one (e ⟨.false, only⟩ hn))))

end Omega.BinaryCochain
