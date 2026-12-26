/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Combinatorics.Cochain.CrossPolytope
public import OmegaMath.Combinatorics.Cochain.OctahedronRepair

/-!
Omega original.

The sharp linear repair bound for triangle labellings of the boundary of the
four-dimensional cross-polytope. An even set of tetrahedra is filled by moving the
lighter half across the octahedron between the two halves and closing up the rest
with a light filling on that octahedron. The weight is at most twice the number of
tetrahedra, and antipodal tetrahedra show that no smaller ratio works.
-/

noncomputable section

@[expose] public section

namespace Omega.BinaryCochain

/-- The total of the two halves of a table of tetrahedra at each triangle between them. -/
def collapse4 (D : Bool → Bool → Bool → Bool → Bool) (b c d : Bool) : Bool :=
  xor (D .false b c d) (D .true b c d)

/-- Move the half at `a` across the middle octahedron and place an edge labelling of that
octahedron on the other half. -/
def fill4 (a : Bool) (D : Bool → Bool → Bool → Bool → Bool) (h : Edge Bool Bool Bool) :
    Face4 Bool Bool Bool Bool :=
  ⟨fun a' b c => Bool.and (xor a' a) (h.ab b c), fun a' b d => Bool.and (xor a' a) (h.ac b d),
    fun a' c d => Bool.and (xor a' a) (h.bc c d), D a⟩

/-- If the curl of the edge labelling is the total of the two halves, the filling has the
given set of tetrahedra as its defects. -/
theorem d2_fill4 (a : Bool) (D : Bool → Bool → Bool → Bool → Bool)
    (h : Edge Bool Bool Bool) (closes : ∀ b c d, Eq (d1 h b c d) (collapse4 D b c d))
    (a' b c d : Bool) : Eq (d2 (fill4 a D h) a' b c d) (D a' b c d) :=
  have same : ∀ x, Eq (xor (xor (xor .false .false) .false) (D x b c d)) (D x b c d) :=
    fun x => xor_false_left (D x b c d)
  have moved : ∀ x, Eq (xor (d1 h b c d) (D x b c d)) (D x.not b c d) := fun x =>
    (congrArg (fun t => xor t (D x b c d)) (closes b c d)).trans
      (other_layer (fun a => D a b c d) x)
  Bool.rec (motive := fun a => Eq (d2 (fill4 a D h) a' b c d) (D a' b c d))
    (Bool.rec (motive := fun a' => Eq (d2 (fill4 .false D h) a' b c d) (D a' b c d))
      (same .false) (moved .false) a')
    (Bool.rec (motive := fun a' => Eq (d2 (fill4 .true D h) a' b c d) (D a' b c d))
      (moved .true) (same .true) a') a

/-- The weight of a filling is that of the edge labelling plus the size of the moved half. -/
theorem weight4_fill4 (a : Bool) (D : Bool → Bool → Bool → Bool → Bool)
    (h : Edge Bool Bool Bool) :
    Eq (weight4 (fill4 a D h)) (Nat.add (weight h) (count3 (D a))) :=
  congrArg (fun n => Nat.add n (count3 (D a)))
    ((congrArg (fun n => Nat.add (Nat.add n _) _) (count3_layer a h.ab)).trans
      ((congrArg (fun n => Nat.add (Nat.add _ n) _) (count3_layer a h.ac)).trans
        (congrArg (Nat.add _) (count3_layer a h.bc))))

private theorem combine {x y e d : Nat}
    (hx : Nat.le (Nat.mul Nat.zero.succ.succ x) (Nat.mul Nat.zero.succ.succ.succ e))
    (he : Nat.le e d) (hy : Nat.le (Nat.add y y) d) :
    Nat.le (Nat.add x y) (Nat.mul Nat.zero.succ.succ d) :=
  have four : Eq (Nat.add (Nat.mul Nat.zero.succ.succ.succ d) d)
      (Nat.mul Nat.zero.succ.succ (Nat.mul Nat.zero.succ.succ d)) :=
    (Nat.succ_mul Nat.zero.succ.succ.succ d).symm.trans
      (Nat.mul_assoc Nat.zero.succ.succ Nat.zero.succ.succ d)
  Nat.le_of_mul_le_mul_left
    (Eq.subst (motive := fun n => Nat.le n
        (Nat.mul Nat.zero.succ.succ (Nat.mul Nat.zero.succ.succ d)))
      ((congrArg (Nat.add (Nat.mul Nat.zero.succ.succ x)) (Nat.two_mul y).symm).trans
        (Nat.mul_add Nat.zero.succ.succ x y).symm)
      (Eq.subst (motive := Nat.le (Nat.add (Nat.mul Nat.zero.succ.succ x) (Nat.add y y))) four
        (Nat.add_le_add
          (Nat.le_trans hx (Nat.mul_le_mul_left Nat.zero.succ.succ.succ he)) hy)))
    Nat.zero_lt_two

/-- Every even set of tetrahedra is the set of defects of a triangle labelling whose weight
is at most twice its size. -/
theorem exists_light_filling4 (D : Bool → Bool → Bool → Bool → Bool)
    (even : Eq (parity4 D) .false) :
    Exists (fun H => And (∀ a b c d, Eq (d2 H a b c d) (D a b c d))
      (Nat.le (weight4 H) (Nat.mul Nat.zero.succ.succ (count4 D)))) :=
  (lighter_layer (fun a => count3 (D a))).elim (fun a light =>
    (exists_light_filling (collapse4 D)
      ((parity3_xor (D .false) (D .true)).trans even)).elim (fun h filling =>
        Exists.intro (fill4 a D h) (And.intro (d2_fill4 a D h filling.left)
          (Eq.subst (motive := fun n => Nat.le n (Nat.mul Nat.zero.succ.succ (count4 D)))
            (weight4_fill4 a D h).symm
            (combine filling.right (count3_xor_le (D .false) (D .true)) light)))))

/-- A table of tetrahedra is the table of defects of a triangle labelling exactly when its
values sum to zero. -/
theorem d2_iff_parity (D : Bool → Bool → Bool → Bool → Bool) :
    Iff (Exists (fun F => ∀ a b c d, Eq (d2 F a b c d) (D a b c d)))
      (Eq (parity4 D) .false) :=
  Iff.intro
    (fun found => found.elim (fun F equal => (parity4_congr equal).symm.trans (parity_d2 F)))
    (fun even => (exists_light_filling4 D even).elim (fun H filling =>
      Exists.intro H filling.left))

/-- A set of tetrahedra is the set of defects of a triangle labelling exactly when its number
of tetrahedra is twice a natural number. -/
theorem d2_iff_even (D : Bool → Bool → Bool → Bool → Bool) :
    Iff (Exists (fun F => ∀ a b c d, Eq (d2 F a b c d) (D a b c d)))
      (Exists (fun k => Eq (count4 D) (Nat.add k k))) :=
  (d2_iff_parity D).trans (parity4_eq_false_iff D)

/-- Some curl brings the weight of a triangle labelling to at most twice its number of
defects. -/
theorem exists_light_repair4 (F : Face4 Bool Bool Bool Bool) :
    Exists (fun e => Nat.le (weight4 (F.add (curl4 e)))
      (Nat.mul Nat.zero.succ.succ (defects4 F))) :=
  (exists_light_filling4 (d2 F) (parity_d2 F)).elim (fun H filling =>
    ((same_d2_iff .false .false .false .false F H).mp
      (fun a b c d => (filling.left a b c d).symm)).elim (fun e same =>
        Exists.intro e (Eq.subst
          (motive := fun n => Nat.le n (Nat.mul Nat.zero.succ.succ (defects4 F)))
          (weight4_congr same).symm filling.right)))

/-- For natural numbers `p` and `q`, every triangle labelling has a curl bringing `q` times
its weight to at most `p` times its number of defects if and only if `2 * q ≤ p`. -/
theorem repair_ratio4_iff (p q : Nat) :
    Iff (∀ F, Exists (fun e => Nat.le (Nat.mul q (weight4 (F.add (curl4 e))))
        (Nat.mul p (defects4 F))))
      (Nat.le (Nat.mul Nat.zero.succ.succ q) p) :=
  Iff.intro
    (fun all => (all (crossing4 .true .true .true .true)).elim (fun e bound =>
      have low := (antipodal_minimum4 .true .true .true .true _
        (d2_crossing4 .true .true .true .true)).right e
      have doubled : Nat.le (Nat.mul (Nat.mul q Nat.zero.succ.succ) Nat.zero.succ.succ)
          (Nat.mul p Nat.zero.succ.succ) :=
        Eq.subst (motive := fun n => Nat.le n (Nat.mul p Nat.zero.succ.succ))
          (Nat.mul_assoc q Nat.zero.succ.succ Nat.zero.succ.succ).symm
          (Nat.le_trans (Nat.mul_le_mul_left q low) bound)
      Eq.subst (motive := fun n => Nat.le n p) (Nat.mul_comm q Nat.zero.succ.succ)
        (Nat.le_of_mul_le_mul_right doubled Nat.zero_lt_two)))
    (fun ratio F => (exists_light_repair4 F).elim (fun e bound =>
      Exists.intro e (Nat.le_trans (Nat.mul_le_mul_left q bound)
        (Eq.subst (motive := fun n => Nat.le n (Nat.mul p (defects4 F)))
          ((congrArg (fun n => Nat.mul n (defects4 F))
            (Nat.mul_comm Nat.zero.succ.succ q)).trans
            (Nat.mul_assoc q Nat.zero.succ.succ (defects4 F)))
          (Nat.mul_le_mul_right (defects4 F) ratio)))))

end Omega.BinaryCochain
