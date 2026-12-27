/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Topology.SimplicialCoboundary
public import OmegaMath.Data.Finite.Functions

/-!
Omega original.

Repairing a function on ordered triangles by a function on edges. The triangles that an edge
function read off at a vertex fails to reproduce are the tetrahedra at that vertex on which the
coboundary is nonzero. Counting them bounds the repair on both sides.
-/

noncomputable section

@[expose] public section

namespace Omega.SimplicialCoboundary

open Omega.FiniteCount

variable {V : Type u} {A : Type v}

/-- The ordered triangle `(i, j, k)` is an error of `edge` when
`F(i, j, k)` differs from `edge(j, k) + edge(i, j) - edge(i, k)`. -/
def FaceError (G : AddCommGroup A) (F : C2 V A) (edge : C1 V A) (t : Prod V (Prod V V)) : Prop :=
  Not (Eq (F t.fst t.snd.fst t.snd.snd) (d1 G edge t.fst t.snd.fst t.snd.snd))

/-- The ordered quadruple `(r, i, j, k)` is a defect when the coboundary
`(F(i, j, k) + F(r, i, k)) - (F(r, j, k) + F(r, i, j))` is nonzero. -/
def TetraDefect (G : AddCommGroup A) (F : C2 V A) (t : Prod V (Prod V (Prod V V))) : Prop :=
  Not (Eq (d2 G F t.fst t.snd.fst t.snd.snd.fst t.snd.snd.snd) G.zero)

variable {G : AddCommGroup A}

/-- The triangle value of an edge function, written with alternating signs. -/
theorem d1_eq_alternating (laws : G.Laws) (edge : C1 V A) (i j k : V) :
    Eq (d1 G edge i j k) (G.add (G.sub (edge j k) (edge i k)) (edge i j)) :=
  ((laws.add_comm _ (edge i j)).trans ((G.add_sub_assoc laws _ _ _).trans
    (congrArg (fun a => G.sub a (edge i k)) (laws.add_comm _ _)))).symm

/-- The coboundary, written with alternating signs. -/
theorem d2_eq_alternating (laws : G.Laws) (F : C2 V A) (r i j k : V) :
    Eq (d2 G F r i j k)
      (G.sub (G.add (G.sub (F i j k) (F r j k)) (F r i k)) (F r i j)) :=
  have total (a b c d : A) :
      Eq (G.add (G.sub (G.add (G.sub a b) c) d) (G.add b d)) (G.add a c) :=
    (congrArg (G.add _) (laws.add_comm b d)).trans ((laws.add_assoc _ d b).symm.trans
      ((congrArg (fun x => G.add x b) ((G.sub_add_cancel laws _ d).trans
          ((laws.add_comm _ c).trans (G.add_sub_assoc laws c a b)))).trans
        ((G.sub_add_cancel laws _ b).trans (laws.add_comm c a))))
  (congrArg (fun x => G.sub x _) (total _ (F r j k) _ (F r i j))).symm.trans
    (G.add_sub_cancel_right laws _ _)

/-- The coboundary at `(r, i, j, k)` vanishes exactly when the edge function read off at `r`
reproduces the triangle `(i, j, k)`. -/
theorem d2_eq_zero_iff_face (laws : G.Laws) (F : C2 V A) (r i j k : V) :
    Iff (Eq (d2 G F r i j k) G.zero) (Eq (F i j k) (d1 G (H2 r F) i j k)) :=
  have cone : Eq (G.add (d1 G (H2 r F) i j k) (d2 G F r i j k)) (F i j k) :=
    d1_H2_add_H3_d2 G laws r F i j k
  ⟨fun h => cone.symm.trans ((congrArg (G.add _) h).trans (G.add_zero laws _)),
    fun h =>
      have same := (laws.add_comm _ _).trans (cone.trans h)
      (G.add_sub_cancel_right laws (d2 G F r i j k) (d1 G (H2 r F) i j k)).symm.trans
        ((congrArg (fun a => G.sub a _) same).trans (G.sub_self laws _))⟩

/-- The coboundary vanishes where the four faces are reproduced by one edge function. -/
private theorem d2_eq_zero_of_faces (laws : G.Laws) (F : C2 V A) (edge : C1 V A) {r i j k : V}
    (ijk : Eq (F i j k) (d1 G edge i j k)) (rjk : Eq (F r j k) (d1 G edge r j k))
    (rik : Eq (F r i k) (d1 G edge r i k)) (rij : Eq (F r i j) (d1 G edge r i j)) :
    Eq (d2 G F r i j k) G.zero :=
  have faces : Eq (G.sub (G.add (F i j k) (F r i k)) (G.add (F r j k) (F r i j)))
      (G.sub (G.add (d1 G edge i j k) (d1 G edge r i k))
        (G.add (d1 G edge r j k) (d1 G edge r i j))) :=
    congr (congrArg G.sub (congr (congrArg G.add ijk) rik)) (congr (congrArg G.add rjk) rij)
  faces.trans (d2_d1 G laws edge r i j k)

private theorem pair_eq {B : Type w} {n : Nat} {P : Prod V B → Prop}
    (h : HasCount (Both (Eq (α := V)) (Eq (α := B))) P n) : HasCount Eq P n :=
  HasCount.image eqEquivalence h (fun p => p) (fun _ p => p)
    (fun p q _ _ e => (congrArg (fun a => Prod.mk a p.snd) e.left).trans
      (congrArg (Prod.mk q.fst) e.right))
    (fun _ _ _ _ e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩) (fun p h => ⟨p, h, rfl⟩)

/-- Adding a free vertex to the errors of an edge function multiplies their number by `n`. -/
private theorem count_faces {n e : Nat} (hV : HasCard (Eq (α := V)) n)
    {P : Prod V (Prod V V) → Prop} (h : HasCount Eq P e)
    (put : Prod V (Prod V (Prod V V)) → Prod V (Prod V (Prod V V)))
    (take : Prod V (Prod V (Prod V V)) → Prod V (Prod V (Prod V V)))
    (put_take : ∀ t, Eq (put (take t)) t) (take_put : ∀ t, Eq (take (put t)) t) :
    HasAtMost Eq (fun t => P (take t).snd) (Nat.mul n e) :=
  HasCount.atMost (HasCount.image eqEquivalence
    (pair_eq (HasCount.prod eqEquivalence eqEquivalence hV h (fun _ _ _ _ => True.intro)))
    put (fun t p => Eq.subst (motive := fun t => P t.snd) (take_put t).symm p.right)
    (fun _ _ _ _ e => congrArg put e)
    (fun s t _ _ e => (take_put s).symm.trans ((congrArg take e).trans (take_put t)))
    (fun t p => ⟨take t, ⟨True.intro, p⟩, (put_take t).symm⟩))

/-- **Tetrahedral defects count the errors of the edge functions read off at the vertices.** Let
`V` have `n ≥ 1` elements, let `F` be any function on ordered triples with values in an abelian
group, let the edge function `F(r, ·, ·)` fail to reproduce `F` on `e r` triangles, and let the
coboundary of `F` be nonzero on `d` quadruples. Then `d` is the sum of all `e r`; some vertex has
`n * e r ≤ d`; every edge function with `m` errors satisfies `d ≤ 4 * n * m`; and the coboundary
vanishes everywhere exactly when some edge function has no error. No equality test on the vertices
and no zero test on the values is assumed. -/
theorem tetra_defects_incidence_repair_and_exactness (laws : G.Laws) {n : Nat}
    (hV : HasCard (Eq (α := V)) n) (inhabited : Exists fun _ : V => True) (F : C2 V A)
    {e : V → Nat} (he : ∀ r, HasCount Eq (FaceError G F (H2 r F)) (e r)) {d : Nat}
    (hd : HasCount Eq (TetraDefect G F) d) :
    And (HasSum Eq (fun _ => True) e d)
      (And (Exists fun r => Nat.le (Nat.mul n (e r)) d)
        (And (∀ (edge : C1 V A) (m : Nat), HasCount Eq (FaceError G F edge) m →
            Nat.le d (Nat.mul (Nat.mul 4 n) m))
          (Iff (∀ r i j k, Eq (d2 G F r i j k) G.zero)
            (Exists fun edge : C1 V A => ∀ i j k, Eq (F i j k) (d1 G edge i j k))))) :=
  let ⟨_, hs⟩ := HasCount.exists_sum hV e
  have pairs := HasSum.count_pairs eqEquivalence eqEquivalence hs (fun _ _ _ _ => True.intro)
    (Q := fun r t => TetraDefect G F ⟨r, t⟩)
    (fun _ _ t e f => Eq.subst (motive := fun r => TetraDefect G F ⟨r, t⟩) e f)
    (fun r _ => HasCount.congr (he r)
      (fun t => not_congr (d2_eq_zero_iff_face laws F r t.fst t.snd.fst t.snd.snd).symm))
  have total := HasCount.unique eqEquivalence (HasCount.congr (pair_eq pairs)
    (fun _ => ⟨fun h => h.right, fun h => ⟨True.intro, h⟩⟩)) hd
  have sum : HasSum Eq (fun _ => True) e d := Eq.subst (motive := HasSum _ _ e) total hs
  let ⟨r, _, average⟩ := HasSum.exists_le_average eqEquivalence sum hV inhabited
  ⟨sum, ⟨r, average⟩, fun edge m hm =>
    have decided (t) := HasCount.or_not eqEquivalence hm
      (pair_eq (HasCount.congr (HasCard.prod eqEquivalence eqEquivalence hV
        (pair_eq (HasCard.prod eqEquivalence eqEquivalence hV hV)))
        (fun _ => Iff.rfl)))
      (fun _ _ e f => Eq.subst (motive := FaceError G F edge) e f) t
    have bound := le_of_atMost eqEquivalence hd (HasAtMost.mono
      (HasAtMost.union
        (HasAtMost.union
          (count_faces hV hm (fun t => t) (fun t => t) (fun _ => rfl) (fun _ => rfl))
          (count_faces hV hm (fun t => ⟨t.snd.fst, t.fst, t.snd.snd⟩)
            (fun t => ⟨t.snd.fst, t.fst, t.snd.snd⟩) (fun _ => rfl) (fun _ => rfl)))
        (HasAtMost.union
          (count_faces hV hm (fun t => ⟨t.snd.fst, t.snd.snd.fst, t.fst, t.snd.snd.snd⟩)
            (fun t => ⟨t.snd.snd.fst, t.fst, t.snd.fst, t.snd.snd.snd⟩)
            (fun _ => rfl) (fun _ => rfl))
          (count_faces hV hm (fun t => ⟨t.snd.fst, t.snd.snd.fst, t.snd.snd.snd, t.fst⟩)
            (fun t => ⟨t.snd.snd.snd, t.fst, t.snd.fst, t.snd.snd.fst⟩)
            (fun _ => rfl) (fun _ => rfl))))
      (fun ⟨r, i, j, k⟩ defect =>
        match decided ⟨i, j, k⟩, decided ⟨r, j, k⟩, decided ⟨r, i, k⟩, decided ⟨r, i, j⟩ with
        | .inl h, _, _, _ => .inl (.inl h)
        | _, .inl h, _, _ => .inl (.inr h)
        | _, _, .inl h, _ => .inr (.inl h)
        | _, _, _, .inl h => .inr (.inr h)
        | .inr h₀, .inr h₁, .inr h₂, .inr h₃ => False.elim (h₀ (fun ijk => h₁ (fun rjk =>
            h₂ (fun rik => h₃ (fun rij =>
              defect (d2_eq_zero_of_faces laws F edge ijk rjk rik rij))))))))
    have four (x : Nat) : Eq (Nat.add (Nat.add x x) (Nat.add x x)) (Nat.mul 4 x) :=
      (Nat.two_mul _).symm.trans ((congrArg (Nat.mul 2) (Nat.two_mul x).symm).trans
        (Nat.mul_assoc 2 2 x).symm)
    Eq.subst (motive := Nat.le d) ((four _).trans (Nat.mul_assoc 4 n m).symm) bound,
  ⟨fun zero => let ⟨r, _⟩ := inhabited
      ⟨H2 r F, fun i j k => (d2_eq_zero_iff_face laws F r i j k).mp (zero r i j k)⟩,
    fun ⟨edge, exact⟩ _ _ _ _ => d2_eq_zero_of_faces laws F edge (exact _ _ _) (exact _ _ _)
      (exact _ _ _) (exact _ _ _)⟩⟩

/-- The numbers in the preceding theorem exist when the vertices can be numbered, that is, are
finite with a Boolean equality test, and every value is zero or not. -/
theorem exists_repair_counts (laws : G.Laws) {n : Nat} (hV : HasNumbering (Eq (α := V)) n)
    (test : ∀ a : A, Or (Eq a G.zero) (Not (Eq a G.zero))) (F : C2 V A) :
    And (Exists fun e : V → Nat => ∀ r, HasCount Eq (FaceError G F (H2 r F)) (e r))
      (And (∀ edge : C1 V A, Exists (HasCount Eq (FaceError G F edge)))
        (Exists (HasCount Eq (TetraDefect G F)))) :=
  have card := hV.hasCard eqEquivalence
  have triples := pair_eq (HasCard.prod eqEquivalence eqEquivalence card
    (pair_eq (HasCard.prod eqEquivalence eqEquivalence card card)))
  have negated {P : Prop} : Or P (Not P) → Or (Not P) (Not (Not P)) := fun h =>
    h.elim (fun p => .inr (fun no => no p)) .inl
  have equal (a b : A) : Or (Eq a b) (Not (Eq a b)) :=
    (test (G.sub a b)).elim
      (fun h => .inl ((G.sub_add_cancel laws a b).symm.trans
        ((congrArg (fun x => G.add x b) h).trans (laws.zero_add b))))
      (fun h => .inr (fun e => h ((congrArg (fun x => G.sub x b) e).trans (G.sub_self laws b))))
  have errors (edge : C1 V A) : Exists (HasCount Eq (FaceError G F edge)) :=
    let ⟨m, _, h⟩ := HasCard.count eqEquivalence triples
      (fun _ _ e f => Eq.subst (motive := FaceError G F edge) e f) (fun _ => negated (equal _ _))
    ⟨m, h⟩
  let ⟨enter, back, _, be, _⟩ := hV
  ⟨AxisChoice.of_retract (FiniteIndex.axisChoice Nat n) enter back be
      (fun r m => HasCount Eq (FaceError G F (H2 r F)) m) (fun r => errors (H2 r F)), errors,
    let ⟨d, _, h⟩ := HasCard.count eqEquivalence
      (pair_eq (HasCard.prod eqEquivalence eqEquivalence card triples))
      (fun _ _ e f => Eq.subst (motive := TetraDefect G F) e f) (fun _ => negated (test _))
    ⟨d, h⟩⟩

end Omega.SimplicialCoboundary
