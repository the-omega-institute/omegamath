/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.Tripartite

/-!
Omega original.

Binary cochains on complete four-partite complexes of any size, one dimension
above the tripartite case. A triangle joins three vertex classes and a
tetrahedron takes one vertex from each class. When every class has a vertex, a
triangle labelling has zero sum on every tetrahedron exactly when it is the curl
of an edge labelling, obtained by slicing at each vertex of the last class.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

universe u v w s

/-- A bit on every edge of the complete four-partite complex. -/
structure Edge4 (A : Type u) (B : Type v) (C : Type w) (D : Type s) where
  ab : A → B → Bool
  ac : A → C → Bool
  ad : A → D → Bool
  bc : B → C → Bool
  bd : B → D → Bool
  cd : C → D → Bool

/-- A bit on every triangle of the complete four-partite complex. -/
structure Face4 (A : Type u) (B : Type v) (C : Type w) (D : Type s) where
  abc : A → B → C → Bool
  abd : A → B → D → Bool
  acd : A → C → D → Bool
  bcd : B → C → D → Bool

variable {A : Type u} {B : Type v} {C : Type w} {D : Type s}

namespace Face4

/-- Two triangle labellings have the same value on every triangle. -/
def Same (F H : Face4 A B C D) : Prop :=
  And (∀ a b c, Eq (F.abc a b c) (H.abc a b c))
    (And (∀ a b d, Eq (F.abd a b d) (H.abd a b d))
      (And (∀ a c d, Eq (F.acd a c d) (H.acd a c d))
        (∀ b c d, Eq (F.bcd b c d) (H.bcd b c d))))

/-- Add two triangle labellings on every triangle. -/
def add (F H : Face4 A B C D) : Face4 A B C D :=
  ⟨fun a b c => xor (F.abc a b c) (H.abc a b c), fun a b d => xor (F.abd a b d) (H.abd a b d),
    fun a c d => xor (F.acd a c d) (H.acd a c d), fun b c d => xor (F.bcd b c d) (H.bcd b c d)⟩

/-- The triangles through one vertex of the last class, read as edges of the other three. -/
def slice (F : Face4 A B C D) (d : D) : Edge A B C :=
  ⟨fun a b => F.abd a b d, fun a c => F.acd a c d, fun b c => F.bcd b c d⟩

end Face4

/-- The curl of an edge labelling adds the three edge values around each triangle. -/
def curl4 (e : Edge4 A B C D) : Face4 A B C D :=
  ⟨fun a b c => xor (xor (e.ab a b) (e.ac a c)) (e.bc b c),
    fun a b d => xor (xor (e.ab a b) (e.ad a d)) (e.bd b d),
    fun a c d => xor (xor (e.ac a c) (e.ad a d)) (e.cd c d),
    fun b c d => xor (xor (e.bc b c) (e.bd b d)) (e.cd c d)⟩

/-- The sum of a triangle labelling over the four faces of each tetrahedron. -/
def d2 (F : Face4 A B C D) (a : A) (b : B) (c : C) (d : D) : Bool :=
  xor (xor (xor (F.abc a b c) (F.abd a b d)) (F.acd a c d)) (F.bcd b c d)

/-- A curl has zero sum on every tetrahedron. -/
theorem d2_curl4 (e : Edge4 A B C D) (a : A) (b : B) (c : C) (d : D) :
    Eq (d2 (curl4 e) a b c d) .false :=
  identity6 (fun ab ac ad bc bd cd => xor (xor (xor (xor (xor ab ac) bc)
      (xor (xor ab ad) bd)) (xor (xor ac ad) cd)) (xor (xor bc bd) cd))
    (fun _ _ _ _ _ _ => .false) rfl
    (e.ab a b) (e.ac a c) (e.ad a d) (e.bc b c) (e.bd b d) (e.cd c d)

/-- The tetrahedron sum is additive. -/
theorem d2_add (F H : Face4 A B C D) (a : A) (b : B) (c : C) (d : D) :
    Eq (d2 (F.add H) a b c d) (xor (d2 F a b c d) (d2 H a b c d)) :=
  (congrArg (fun x => xor (xor x (xor (F.acd a c d) (H.acd a c d)))
      (xor (F.bcd b c d) (H.bcd b c d)))
    (xor_interchange (F.abc a b c) (H.abc a b c) (F.abd a b d) (H.abd a b d))).trans
    ((congrArg (fun x => xor x (xor (F.bcd b c d) (H.bcd b c d)))
      (xor_interchange _ _ (F.acd a c d) (H.acd a c d))).trans
      (xor_interchange _ _ (F.bcd b c d) (H.bcd b c d)))

/-- Triangle labellings that agree on every triangle have the same tetrahedron sums. -/
theorem d2_congr {F H : Face4 A B C D} (same : Face4.Same F H) (a : A) (b : B) (c : C)
    (d : D) : Eq (d2 F a b c d) (d2 H a b c d) :=
  xor_congr (xor_congr (xor_congr (same.left a b c) (same.right.left a b d))
    (same.right.right.left a c d)) (same.right.right.right b c d)

/-- Adding a curl leaves the tetrahedron sums unchanged. -/
theorem d2_add_curl4 (F : Face4 A B C D) (e : Edge4 A B C D) (a : A) (b : B) (c : C)
    (d : D) : Eq (d2 (F.add (curl4 e)) a b c d) (d2 F a b c d) :=
  (d2_add F (curl4 e) a b c d).trans (congrArg (xor (d2 F a b c d)) (d2_curl4 e a b c d))

/-- The tetrahedron sum is the value on the first three classes plus the curl of the slice
at the fourth vertex. -/
theorem d2_eq_slice (F : Face4 A B C D) (a : A) (b : B) (c : C) (d : D) :
    Eq (d2 F a b c d) (xor (F.abc a b c) (d1 (F.slice d) a b c)) :=
  identity4 (fun p q r s => xor (xor (xor p q) r) s)
    (fun p q r s => xor p (xor (xor q r) s)) rfl
    (F.abc a b c) (F.abd a b d) (F.acd a c d) (F.bcd b c d)

/-- The edge labelling read from the slice at `d₀` and, for each vertex `d`, from the
anchored vertex labelling of the difference between the slices at `d` and `d₀`. -/
def anchored4 (a₀ : A) (b₀ : B) (d₀ : D) (F : Face4 A B C D) : Edge4 A B C D :=
  ⟨(F.slice d₀).ab, (F.slice d₀).ac,
    fun a d => (anchored a₀ b₀ ((F.slice d).add (F.slice d₀))).a a, (F.slice d₀).bc,
    fun b d => (anchored a₀ b₀ ((F.slice d).add (F.slice d₀))).b b,
    fun c d => (anchored a₀ b₀ ((F.slice d).add (F.slice d₀))).c c⟩

/-- A triangle labelling with zero sum on every tetrahedron is the curl of its anchored edge
labelling. -/
theorem same_curl4_anchored4 (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D) {F : Face4 A B C D}
    (closed : ∀ a b c d, Eq (d2 F a b c d) .false) :
    Face4.Same F (curl4 (anchored4 a₀ b₀ d₀ F)) :=
  have side : ∀ a b c d, Eq (F.abc a b c) (d1 (F.slice d) a b c) := fun a b c d =>
    (xor_eq_false_iff _ _).mp ((d2_eq_slice F a b c d).symm.trans (closed a b c d))
  have gradient := fun d => same_d0_anchored a₀ b₀ c₀
    (f := (F.slice d).add (F.slice d₀)) (fun a b c =>
      (d1_add (F.slice d) (F.slice d₀) a b c).trans
        ((xor_eq_false_iff _ _).mpr ((side a b c d).symm.trans (side a b c d₀))))
  have recover : ∀ {x y p q : Bool}, Eq (xor x y) (xor p q) → Eq x (xor (xor y p) q) :=
    fun {x y p q} h =>
      (identity2 (fun x _ => x) (fun x y => xor y (xor x y)) rfl x y).trans
        ((congrArg (xor y) h).trans (xor_assoc y p q).symm)
  And.intro (fun a b c => side a b c d₀)
    (And.intro (fun a b d => recover ((gradient d).left a b))
      (And.intro (fun a c d => recover ((gradient d).right.left a c))
        (fun b c d => recover ((gradient d).right.right b c))))

/-- On a complete four-partite complex with a vertex in every class, a triangle labelling has
zero sum on every tetrahedron exactly when it is a curl. -/
theorem closed4_iff_curl (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D) (F : Face4 A B C D) :
    Iff (∀ a b c d, Eq (d2 F a b c d) .false)
      (Exists (fun e => Face4.Same F (curl4 e))) :=
  Iff.intro (fun closed => Exists.intro _ (same_curl4_anchored4 a₀ b₀ c₀ d₀ closed))
    (fun found => found.elim (fun e same a b c d =>
      (d2_congr same a b c d).trans (d2_curl4 e a b c d)))

/-- Two triangle labellings have the same tetrahedron sums exactly when they differ by a
curl. -/
theorem same_d2_iff (a₀ : A) (b₀ : B) (c₀ : C) (d₀ : D) (F H : Face4 A B C D) :
    Iff (∀ a b c d, Eq (d2 F a b c d) (d2 H a b c d))
      (Exists (fun e => Face4.Same (F.add (curl4 e)) H)) :=
  Iff.intro
    (fun equal => ((closed4_iff_curl a₀ b₀ c₀ d₀ (F.add H)).mp (fun a b c d =>
      (d2_add F H a b c d).trans ((xor_eq_false_iff _ _).mpr (equal a b c d)))).elim
      (fun e same =>
        have cancel : ∀ {x y z}, Eq (xor x y) z → Eq (xor x z) y := fun {x y _} h =>
          (congrArg (xor x) h).symm.trans
            (identity2 (fun x y => xor x (xor x y)) (fun _ y => y) rfl x y)
        Exists.intro e (And.intro (fun a b c => cancel (same.left a b c))
          (And.intro (fun a b d => cancel (same.right.left a b d))
            (And.intro (fun a c d => cancel (same.right.right.left a c d))
              (fun b c d => cancel (same.right.right.right b c d)))))))
    (fun found => found.elim (fun e same a b c d =>
      (d2_add_curl4 F e a b c d).symm.trans (d2_congr same a b c d)))

end Omega.BinaryCochain
