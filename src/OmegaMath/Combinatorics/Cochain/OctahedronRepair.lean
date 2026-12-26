/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.Octahedron

/-!
Omega original.

The cheapest linear bound for repairing defects on the octahedron. A set of faces
of even size is the curl of an edge labelling built by moving the lighter of two
opposite hemispheres across the great circle between them and closing up the rest
on the other hemisphere. Its weight is at most three halves of the number of
faces, and antipodal faces show that no smaller ratio works.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The total of the two hemispheres of a face table at each vertex pair of the equator. -/
def collapse (D : Bool → Bool → Bool → Bool) (b c : Bool) : Bool :=
  xor (D .false b c) (D .true b c)

/-- The choice between the two complementary ways of closing up an even table. -/
def turn (E : Bool → Bool → Bool) : Bool := Bool.and (E .false .false) (E .true .false)

/-- The part of the closing that depends on the second class. -/
def closeB (E : Bool → Bool → Bool) (b : Bool) : Bool := xor (E b .false) (turn E)

/-- The part of the closing that depends on the third class. -/
def closeC (E : Bool → Bool → Bool) (c : Bool) : Bool :=
  xor (xor (E .false c) (E .false .false)) (turn E)

/-- Move the hemisphere at `a` across the equator, then close up on the other hemisphere. -/
def fill (a : Bool) (D : Bool → Bool → Bool → Bool) : Edge Bool Bool Bool :=
  ⟨fun a' b => Bool.and (xor a' a) (closeB (collapse D) b),
    fun a' c => Bool.and (xor a' a) (closeC (collapse D) c), D a⟩

private theorem square (E : Bool → Bool → Bool) (even : Eq (parity2 E) .false) (b c : Bool) :
    Eq (xor (closeB E b) (closeC E c)) (E b c) :=
  have shared : ∀ x y k, Eq (xor (xor x k) (xor y k)) (xor x y) :=
    identity3 (fun x y k => xor (xor x k) (xor y k)) (fun x y _ => xor x y) rfl
  have reduced : Eq (xor (E .true .false) (xor (E .false .true) (E .false .false)))
      (E .true .true) :=
    (identity4 (fun p q r _ => xor r (xor q p))
      (fun p q r s => xor (xor (xor p q) (xor r s)) s) rfl
      (E .false .false) (E .false .true) (E .true .false) (E .true .true)).trans
      ((congrArg (fun x => xor x (E .true .true)) even).trans (xor_false_left _))
  have cancel : ∀ x y, Eq (xor x (xor y y)) x :=
    identity2 (fun x y => xor x (xor y y)) (fun x _ => x) rfl
  have swap : ∀ x y, Eq (xor x (xor y x)) y :=
    identity2 (fun x y => xor x (xor y x)) (fun _ y => y) rfl
  (shared (E b .false) (xor (E .false c) (E .false .false)) (turn E)).trans
    (Bool.rec
      (motive := fun b => Eq (xor (E b .false) (xor (E .false c) (E .false .false))) (E b c))
      (Bool.rec (cancel _ _) (swap _ _) c) (Bool.rec (cancel _ _) reduced c) b)

/-- Every even set of faces is the curl of its filling. -/
theorem d1_fill (a : Bool) (D : Bool → Bool → Bool → Bool) (even : Eq (parity3 D) .false)
    (a' b c : Bool) : Eq (d1 (fill a D) a' b c) (D a' b c) :=
  have closing := square (collapse D)
    ((parity2_xor (D .false) (D .true)).trans even) b c
  have same : ∀ x, Eq (xor (xor .false .false) (D x b c)) (D x b c) :=
    fun x => xor_false_left (D x b c)
  have moved : ∀ x, Eq (xor (xor (closeB (collapse D) b) (closeC (collapse D) c)) (D x b c))
      (D x.not b c) :=
    fun x => (congrArg (fun t => xor t (D x b c)) closing).trans
      (other_layer (fun a => D a b c) x)
  Bool.rec (motive := fun a => Eq (d1 (fill a D) a' b c) (D a' b c))
    (Bool.rec (motive := fun a' => Eq (d1 (fill .false D) a' b c) (D a' b c))
      (same .false) (moved .false) a')
    (Bool.rec (motive := fun a' => Eq (d1 (fill .true D) a' b c) (D a' b c))
      (moved .true) (same .true) a') a

private theorem closing_cost (E : Bool → Bool → Bool) (even : Eq (parity2 E) .false) :
    Nat.le (Nat.add (count1 (closeB E)) (count1 (closeC E))) (count2 E) :=
  have checked := identity4
    (fun p q r s => Bool.or (xor (xor p q) (xor r s))
      (Nat.ble (Nat.add
        (Nat.add (bit (xor p (Bool.and p r))) (bit (xor r (Bool.and p r))))
        (Nat.add (bit (xor (xor p p) (Bool.and p r))) (bit (xor (xor q p) (Bool.and p r)))))
        (Nat.add (Nat.add (bit p) (bit q)) (Nat.add (bit r) (bit s)))))
    (fun _ _ _ _ => .true) rfl
    (E .false .false) (E .false .true) (E .true .false) (E .true .true)
  Nat.le_of_ble_eq_true (Eq.subst
    (motive := fun x => Eq (Bool.or x
      (Nat.ble (Nat.add (count1 (closeB E)) (count1 (closeC E))) (count2 E))) .true)
    even checked)

/-- The closing edges on the far hemisphere are at most as many as the faces. -/
private theorem side_cost (a : Bool) (D : Bool → Bool → Bool → Bool)
    (even : Eq (parity3 D) .false) :
    Nat.le (Nat.add (count2 (fill a D).ab) (count2 (fill a D).ac)) (count3 D) :=
  have evenSum : Eq (parity2 (collapse D)) .false :=
    (parity2_xor (D .false) (D .true)).trans even
  Eq.subst (motive := fun n => Nat.le n (count3 D))
    ((congrArg (fun n => Nat.add n _) (count2_layer a (closeB (collapse D)))).trans
      (congrArg (Nat.add _) (count2_layer a (closeC (collapse D))))).symm
    (Nat.le_trans (closing_cost (collapse D) evenSum) (count2_xor_le (D .false) (D .true)))

private theorem combine {x y d : Nat} (hx : Nat.le x d) (hy : Nat.le (Nat.add y y) d) :
    Nat.le (Nat.mul Nat.zero.succ.succ (Nat.add x y)) (Nat.mul Nat.zero.succ.succ.succ d) :=
  Eq.subst (motive := fun n => Nat.le n (Nat.mul Nat.zero.succ.succ.succ d))
    ((Nat.two_mul (Nat.add x y)).trans (Nat.add_add_add_comm x y x y)).symm
    (Eq.subst (motive := Nat.le (Nat.add (Nat.add x x) (Nat.add y y)))
      ((Nat.succ_mul Nat.zero.succ.succ d).trans
        (congrArg (fun n => Nat.add n d) (Nat.two_mul d))).symm
      (Nat.add_le_add (Nat.add_le_add hx hx) hy))

/-- Every even set of faces is the curl of an edge labelling whose weight is at most three
halves of the number of faces. -/
theorem exists_light_filling (D : Bool → Bool → Bool → Bool) (even : Eq (parity3 D) .false) :
    Exists (fun h => And (∀ a b c, Eq (d1 h a b c) (D a b c))
      (Nat.le (Nat.mul Nat.zero.succ.succ (weight h))
        (Nat.mul Nat.zero.succ.succ.succ (count3 D)))) :=
  (lighter_layer (fun a => count2 (D a))).elim (fun a light =>
    Exists.intro (fill a D) (And.intro (d1_fill a D even)
      (combine (side_cost a D even) light)))

/-- A table of faces of the octahedron is the curl of an edge labelling exactly when its
values sum to zero. -/
theorem curl_iff_parity (D : Bool → Bool → Bool → Bool) :
    Iff (Exists (fun f => ∀ a b c, Eq (d1 f a b c) (D a b c))) (Eq (parity3 D) .false) :=
  Iff.intro
    (fun found => found.elim (fun f equal =>
      (parity3_congr equal).symm.trans (parity_curl f)))
    (fun even => Exists.intro (fill .false D) (d1_fill .false D even))

/-- A set of faces of the octahedron is the curl of an edge labelling exactly when its number
of faces is twice a natural number. -/
theorem curl_iff_even (D : Bool → Bool → Bool → Bool) :
    Iff (Exists (fun f => ∀ a b c, Eq (d1 f a b c) (D a b c)))
      (Exists (fun k => Eq (count3 D) (Nat.add k k))) :=
  (curl_iff_parity D).trans (parity3_eq_false_iff D)

/-- On the whole octahedron there are maps `h₁` and `h₂` with `d₀ (h₁ e) + h₂ (d₁ e) = e` on
every edge for every edge labelling `e`. -/
theorem octahedron_contraction :
    Exists (fun h₁ : Edge Bool Bool Bool → Potential Bool Bool Bool =>
      Exists (fun h₂ : (Bool → Bool → Bool → Bool) → Edge Bool Bool Bool =>
        ∀ e, Edge.Same ((d0 (h₁ e)).add (h₂ (d1 e))) e)) :=
  Exists.intro (fun e => anchored .false .false (e.add (fill .false (d1 e))))
    (Exists.intro (fill .false) (fun e =>
      have same := same_d0_anchored Bool.false Bool.false Bool.false
        (f := e.add (fill .false (d1 e))) (fun a b c => (d1_add e _ a b c).trans
          ((xor_eq_false_iff _ _).mpr (d1_fill .false (d1 e) (parity_curl e) a b c).symm))
      And.intro
        (fun a b => (congrArg (fun x => xor x _) (same.left a b)).symm.trans (xor_twice _ _))
        (And.intro
          (fun a c => (congrArg (fun x => xor x _) (same.right.left a c)).symm.trans
            (xor_twice _ _))
          (fun b c => (congrArg (fun x => xor x _) (same.right.right b c)).symm.trans
            (xor_twice _ _)))))

/-- Some gradient brings the weight of an edge labelling to at most three halves of its
number of defects. -/
theorem exists_light_repair (f : Edge Bool Bool Bool) :
    Exists (fun g => Nat.le (Nat.mul Nat.zero.succ.succ (weight (f.add (d0 g))))
      (Nat.mul Nat.zero.succ.succ.succ (defects f))) :=
  (exists_light_filling (d1 f) (parity_curl f)).elim (fun h filling =>
    ((same_curl_iff .false .false .false f h).mp
      (fun a b c => (filling.left a b c).symm)).elim (fun g same =>
        Exists.intro g (Eq.subst
          (motive := fun n => Nat.le (Nat.mul Nat.zero.succ.succ n)
            (Nat.mul Nat.zero.succ.succ.succ (defects f)))
          (weight_congr same).symm filling.right)))

/-- For natural numbers `p` and `q`, every edge labelling of the octahedron has a gradient
bringing `q` times its weight to at most `p` times its number of defects if and only if
`3 * q ≤ 2 * p`. -/
theorem repair_ratio_iff (p q : Nat) :
    Iff (∀ f, Exists (fun g => Nat.le (Nat.mul q (weight (f.add (d0 g))))
        (Nat.mul p (defects f))))
      (Nat.le (Nat.mul Nat.zero.succ.succ.succ q) (Nat.mul Nat.zero.succ.succ p)) :=
  Iff.intro
    (fun all => (all (crossing .true .true .true)).elim (fun g bound =>
      have odd := circles_crossing .true .true .true
      have low := three_le_of_odd_circles (crossing .true .true .true)
        odd.left odd.right.left odd.right.right g
      Eq.subst (motive := fun n => Nat.le n (Nat.mul Nat.zero.succ.succ p))
        (Nat.mul_comm q Nat.zero.succ.succ.succ)
        (Eq.subst (motive := Nat.le (Nat.mul q Nat.zero.succ.succ.succ))
          (Nat.mul_comm p Nat.zero.succ.succ)
          (Nat.le_trans (Nat.mul_le_mul_left q low) bound))))
    (fun ratio f => (exists_light_repair f).elim (fun g bound =>
      Exists.intro g (Nat.le_of_mul_le_mul_left
        (Eq.subst (motive := fun n => Nat.le n
            (Nat.mul Nat.zero.succ.succ (Nat.mul p (defects f))))
          (Nat.mul_left_comm q Nat.zero.succ.succ (weight (f.add (d0 g))))
          (Nat.le_trans (Nat.mul_le_mul_left q bound)
            (Eq.subst (motive := fun n => Nat.le n
                (Nat.mul Nat.zero.succ.succ (Nat.mul p (defects f))))
              ((congrArg (fun n => Nat.mul n (defects f))
                (Nat.mul_comm Nat.zero.succ.succ.succ q)).trans
                (Nat.mul_assoc q Nat.zero.succ.succ.succ (defects f)))
              (Eq.subst (motive := Nat.le
                  (Nat.mul (Nat.mul Nat.zero.succ.succ.succ q) (defects f)))
                (Nat.mul_assoc Nat.zero.succ.succ p (defects f))
                (Nat.mul_le_mul_right (defects f) ratio)))))
        Nat.zero_lt_two)))

end Omega.BinaryCochain
