/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.Lcm

/-!
Omega original.

Systems of congruences. A list of moduli and one prescribed residue at every position have a
common solution exactly when the residues agree modulo the greatest common divisor of any two
moduli. The solution is computed by recursion on the list, and all solutions form one
congruence class modulo the least common multiple.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-! ### Two moduli -/

/-- A common solution of `x ≡ a (mod m)` and `x ≡ b (mod n)`, computed from the coefficients
of Bézout's identity for `m` and `n`. -/
def gluePair (m n : Nat) (a b : Int) : Int :=
  (((Int.ofNat (reducedNumerator m n)).mul (extendedGcd m n).leftCoeff).mul (b.sub a)).add a

/-- Residues that agree modulo the greatest common divisor are glued to a common solution. -/
theorem gluePair_spec {m n : Nat} {a b : Int} (h : IntCong (Int.ofNat (gcd m n)) a b) :
    And (IntCong (Int.ofNat m) (gluePair m n a b) a)
      (IntCong (Int.ofNat n) (gluePair m n a b) b) :=
  (intCong_symm h).elim (fun k hk =>
    let M := Int.ofNat m
    let N := Int.ofNat n
    let G := Int.ofNat (gcd m n)
    let P := Int.ofNat (reducedNumerator m n)
    let u := (extendedGcd m n).leftCoeff
    let v := (extendedGcd m n).rightCoeff
    let t := (P.mul u).mul (b.sub a)
    have factor : Eq (P.mul G) M := congrArg Int.ofNat
      ((Nat.mul_comm (reducedNumerator m n) (gcd m n)).trans (gcd_mul_reducedNumerator m n))
    have shift : Eq t (M.mul (u.mul k)) :=
      (congrArg (P.mul u).mul hk).trans ((Int.mul_mul_mul_comm P u G k).trans
        (congrArg (fun z : Int => z.mul (u.mul k)) factor))
    have gap : Eq (b.sub a) ((M.mul (u.mul k)).add (N.mul (v.mul k))) :=
      hk.trans ((congrArg (fun z : Int => z.mul k) (bezout_coefficients m n).symm).trans
        ((Int.add_mul (M.mul u) (N.mul v) k).trans
          (Eq.map₂ Int.add (Int.mul_assoc M u k) (Int.mul_assoc N v k))))
    have rest : Eq (b.sub (t.add a)) (N.mul (v.mul k)) :=
      (congrArg b.sub (Int.add_comm t a)).trans ((Int.sub_sub b a t).symm.trans
        ((Eq.map₂ Int.sub (gap.trans (Int.add_comm _ _)) shift).trans
          (Int.add_sub_cancel (N.mul (v.mul k)) (M.mul (u.mul k)))))
    And.intro (Exists.intro (u.mul k) ((Int.add_sub_cancel t a).trans shift))
      (intCong_symm (Exists.intro (v.mul k) rest)))

/-- The two congruences `x ≡ a (mod m)` and `x ≡ b (mod n)` have a common solution exactly
when `a` and `b` agree modulo the greatest common divisor of `m` and `n`. -/
theorem intCong_pair_solvable_iff (m n : Nat) (a b : Int) :
    Iff (Exists (fun x : Int => And (IntCong (Int.ofNat m) x a) (IntCong (Int.ofNat n) x b)))
      (IntCong (Int.ofNat (gcd m n)) a b) :=
  Iff.intro
    (fun h => h.elim (fun _ hx =>
      intCong_trans (intCong_symm (intCong_of_dvd (gcd_dvd_left m n) hx.left))
        (intCong_of_dvd (gcd_dvd_right m n) hx.right)))
    (fun h => Exists.intro (gluePair m n a b) (gluePair_spec h))

namespace NatList

/-! ### Positions in a list -/

/-- The number of entries of a list. -/
def length (s : NatList) : Nat := NatList.rec Nat.zero (fun _ _ n => n.succ) s

/-- The entry of the list at position `i`, counted from zero, is `m`. -/
def At (s : NatList) (i m : Nat) : Prop :=
  NatList.rec (motive := fun _ => Nat → Nat → Prop) (fun _ _ => False)
    (fun head _ tailAt i m => Nat.rec (motive := fun _ => Prop) (Eq m head)
      (fun j _ => tailAt j m) i) s i m

/-- A property holds at every position exactly when it holds at the first position and at
every later one. -/
theorem forall_at_cons (head : Nat) (tail : NatList) (P : Nat → Nat → Prop) :
    Iff (∀ i m, At (NatList.cons head tail) i m → P i m)
      (And (P Nat.zero head) (∀ i m, At tail i m → P i.succ m)) :=
  Iff.intro (fun h => And.intro (h Nat.zero head rfl) (fun i m hm => h i.succ m hm))
    (fun h i m => Nat.rec (motive := fun i => At (NatList.cons head tail) i m → P i m)
      (fun e => Eq.subst (motive := P Nat.zero) e.symm h.left) (fun i _ hm => h.right i m hm) i)

/-- The entries of a list are the numbers at its positions. -/
theorem mem_iff_at (m : Nat) (s : NatList) : Iff (Mem m s) (Exists (fun i => At s i m)) :=
  NatList.rec (motive := fun s => Iff (Mem m s) (Exists (fun i => At s i m)))
    (Iff.intro (fun h => False.elim h) (fun h => h.elim (fun _ hi => hi)))
    (fun head tail ih => Iff.intro
      (fun h => h.elim (fun e => Exists.intro Nat.zero e)
        (fun t => (ih.mp t).elim (fun i hi => Exists.intro i.succ hi)))
      (fun h => h.elim (fun i => Nat.rec
        (motive := fun i => At (NatList.cons head tail) i m → Mem m (NatList.cons head tail))
        (fun e => Or.inl e) (fun i _ hi => Or.inr (ih.mpr (Exists.intro i hi))) i))) s

/-- Every position holds at most one number. -/
theorem at_unique {s : NatList} {i m n : Nat} (hm : At s i m) (hn : At s i n) : Eq m n :=
  NatList.rec (motive := fun s => ∀ i, At s i m → At s i n → Eq m n)
    (fun _ h _ => False.elim h)
    (fun head tail ih i => Nat.rec (motive := fun i => At (NatList.cons head tail) i m →
        At (NatList.cons head tail) i n → Eq m n)
      (fun h g => h.trans g.symm) (fun i _ => ih i) i) s i hm hn

/-- A list is pairwise coprime exactly when the numbers at any two different positions are
coprime. -/
theorem pairwiseCoprime_iff (s : NatList) : Iff (PairwiseCoprime s)
    (∀ i j m n, At s i m → At s j n → Not (Eq i j) → Eq (gcd m n) Nat.one) :=
  NatList.rec (motive := fun s => Iff (PairwiseCoprime s)
      (∀ i j m n, At s i m → At s j n → Not (Eq i j) → Eq (gcd m n) Nat.one))
    (Iff.intro (fun _ _ _ _ _ h => False.elim h) (fun _ => True.intro))
    (fun head tail ih => Iff.intro
      (fun h i j m n => Nat.rec (motive := fun i => ∀ j, At (NatList.cons head tail) i m →
          At (NatList.cons head tail) j n → Not (Eq i j) → Eq (gcd m n) Nat.one)
        (fun j => Nat.rec (motive := fun j => At (NatList.cons head tail) Nat.zero m →
            At (NatList.cons head tail) j n → Not (Eq Nat.zero j) → Eq (gcd m n) Nat.one)
          (fun _ _ ne => False.elim (ne rfl))
          (fun j _ hm hn _ => Eq.subst (motive := fun x => Eq (gcd x n) Nat.one) hm.symm
            (h.left n ((mem_iff_at n tail).mpr (Exists.intro j hn)))) j)
        (fun i _ j => Nat.rec (motive := fun j => At (NatList.cons head tail) i.succ m →
            At (NatList.cons head tail) j n → Not (Eq i.succ j) → Eq (gcd m n) Nat.one)
          (fun hm hn _ => Eq.subst (motive := fun x => Eq (gcd m x) Nat.one) hn.symm
            ((gcd_comm m head).trans
              (h.left m ((mem_iff_at m tail).mpr (Exists.intro i hm)))))
          (fun j _ hm hn ne => ih.mp h.right i j m n hm hn
            (fun e => ne (congrArg Nat.succ e))) j) i j)
      (fun h => And.intro
        (fun m hm => ((mem_iff_at m tail).mp hm).elim (fun j hj =>
          h Nat.zero j.succ head m rfl hj (fun e => Nat.succ_ne_zero j e.symm)))
        (ih.mpr (fun i j m n hm hn ne => h i.succ j.succ m n hm hn
          (fun e => ne (Nat.succ.inj e)))))) s

/-! ### Systems of congruences -/

/-- The integer `x` solves the system: it is congruent to `a i` for the modulus at each
position `i`. -/
def Solves (s : NatList) (a : Nat → Int) (x : Int) : Prop :=
  ∀ i m, At s i m → IntCong (Int.ofNat m) x (a i)

/-- The prescribed residues agree modulo the greatest common divisor of any two moduli. -/
def Compatible (s : NatList) (a : Nat → Int) : Prop :=
  ∀ i j m n, At s i m → At s j n → IntCong (Int.ofNat (gcd m n)) (a i) (a j)

/-- The computed solution: solve the congruences after the first, then glue the first one
to the result modulo the least common multiple of the others. -/
def crtSolve (s : NatList) (a : Nat → Int) : Int :=
  NatList.rec (motive := fun _ => (Nat → Int) → Int) (fun _ => Int.zero)
    (fun head tail solveTail a =>
      gluePair head tail.lcm (a Nat.zero) (solveTail (fun i => a i.succ))) s a

/-- Compatible residues are met by the computed solution. -/
theorem crtSolve_spec {s : NatList} {a : Nat → Int} (h : Compatible s a) :
    Solves s a (crtSolve s a) :=
  NatList.rec (motive := fun s => ∀ a, Compatible s a → Solves s a (crtSolve s a))
    (fun _ _ _ _ h => False.elim h)
    (fun head tail ih a h =>
      let b := fun i : Nat => a i.succ
      let x := crtSolve tail b
      have prior : Solves tail b x := ih b (fun i j => h i.succ j.succ)
      have overlap : IntCong (Int.ofNat (gcd head tail.lcm)) (a Nat.zero) x :=
        Eq.subst (motive := fun g => IntCong (Int.ofNat g) (a Nat.zero) x)
          (gcd_comm tail.lcm head)
          (intCong_symm ((intCong_gcd_lcm_iff tail head x (a Nat.zero)).mpr (fun m hm =>
            ((mem_iff_at m tail).mp hm).elim (fun i hi =>
              intCong_trans (intCong_of_dvd (gcd_dvd_left m head) (prior i m hi))
                (h i.succ Nat.zero m head hi rfl)))))
      have glued := gluePair_spec overlap
      (forall_at_cons head tail (fun i m =>
          IntCong (Int.ofNat m) (gluePair head tail.lcm (a Nat.zero) x) (a i))).mpr
        (And.intro glued.left (fun i m hi => intCong_trans
          ((intCong_lcm_iff tail _ x).mp glued.right m
            ((mem_iff_at m tail).mpr (Exists.intro i hi)))
          (prior i m hi)))) s a h

/-- The solutions of a system with one known solution are the integers congruent to it modulo
the least common multiple of the moduli. -/
theorem solves_iff_of_solves {s : NatList} {a : Nat → Int} {x : Int} (hx : Solves s a x)
    (y : Int) : Iff (Solves s a y) (IntCong (Int.ofNat s.lcm) y x) :=
  Iff.intro
    (fun hy => (intCong_lcm_iff s y x).mpr (fun m hm => ((mem_iff_at m s).mp hm).elim
      (fun i hi => intCong_trans (hy i m hi) (intCong_symm (hx i m hi)))))
    (fun h i m hi => intCong_trans
      ((intCong_lcm_iff s y x).mp h m ((mem_iff_at m s).mpr (Exists.intro i hi))) (hx i m hi))

/-- The residues of a solvable system are compatible. -/
theorem compatible_of_solves {s : NatList} {a : Nat → Int} {x : Int} (hx : Solves s a x) :
    Compatible s a :=
  fun i j m n hm hn => intCong_trans
    (intCong_symm (intCong_of_dvd (gcd_dvd_left m n) (hx i m hm)))
    (intCong_of_dvd (gcd_dvd_right m n) (hx j n hn))

/-- A system of congruences has a solution exactly when its residues are compatible. -/
theorem solvable_iff_compatible (s : NatList) (a : Nat → Int) :
    Iff (Exists (fun x : Int => Solves s a x)) (Compatible s a) :=
  Iff.intro (fun h => h.elim (fun _ hx => compatible_of_solves hx))
    (fun h => Exists.intro (crtSolve s a) (crtSolve_spec h))

/-- For pairwise coprime moduli all prescribed residues are compatible. -/
theorem compatible_of_pairwiseCoprime {s : NatList} (hs : PairwiseCoprime s) (a : Nat → Int) :
    Compatible s a :=
  fun i j m n hm hn => natEq_cases i j
    (fun _ => IntCong (Int.ofNat (gcd m n)) (a i) (a j))
    (fun e => intCong_of_eq _ (congrArg a e))
    (fun ne => Eq.subst (motive := fun g => IntCong (Int.ofNat g) (a i) (a j))
      ((pairwiseCoprime_iff s).mp hs i j m n hm hn ne).symm (intCong_one (a i) (a j)))

/-- The residues that are one at position `i` and zero at every other position. -/
def unitResidue (i j : Nat) : Int := Bool.rec Int.zero Int.one (natEq j i)

/-- The unit residues are one at their own position. -/
theorem unitResidue_self (i : Nat) : Eq (unitResidue i i) Int.one :=
  natEq_cases i i
    (fun t => Eq (Bool.rec (motive := fun _ => Int) Int.zero Int.one t) Int.one)
    (fun _ => rfl)
    (fun ne => False.elim (ne rfl))

/-- The unit residues are zero at every other position. -/
theorem unitResidue_ne {i j : Nat} (h : Not (Eq j i)) : Eq (unitResidue i j) Int.zero :=
  natEq_cases j i (fun t => Eq (Bool.rec (motive := fun _ => Int) Int.zero Int.one t) Int.zero)
    (fun e => False.elim (h e)) (fun _ => rfl)

/-- Every choice of residues has a solution exactly when the moduli are pairwise coprime. -/
theorem pairwiseCoprime_iff_all_solvable (s : NatList) : Iff (PairwiseCoprime s)
    (∀ a : Nat → Int, Exists (fun x : Int => Solves s a x)) :=
  Iff.intro (fun h a => (solvable_iff_compatible s a).mpr (compatible_of_pairwiseCoprime h a))
    (fun h => (pairwiseCoprime_iff s).mpr (fun i j m n hm hn ne =>
      have near := (solvable_iff_compatible s (unitResidue i)).mp (h (unitResidue i)) i j m n hm hn
      have unit : IntCong (Int.ofNat (gcd m n)) Int.one Int.zero :=
        intCong_trans (intCong_of_eq _ (unitResidue_self i).symm)
          (intCong_trans near (intCong_of_eq _ (unitResidue_ne (fun e => ne e.symm))))
      dvd_one ((intDvd_ofNat_ofNat_iff (gcd m n) Nat.one).mp
        ((intCong_zero_right_iff _ _).mp unit))))

/-- No finite family of congruences pins down a single integer exactly when all moduli are
nonzero: then every integer shares its residues with a different integer. -/
theorem not_pinned_iff (s : NatList) :
    Iff (∀ m, Mem m s → Not (Eq m Nat.zero))
      (∀ x : Int, Exists (fun y : Int => And (Not (Eq y x))
        (∀ m, Mem m s → IntCong (Int.ofNat m) y x))) :=
  let L := Int.ofNat s.lcm
  Iff.intro
    (fun h x =>
      have positive : Nat.lt Nat.zero s.lcm :=
        (lcm_pos_iff s).mpr (fun m hm => pos_of_ne_zero (h m hm))
      have gap : Eq ((L.add x).sub x) L := Int.add_sub_cancel L x
      Exists.intro (L.add x) (And.intro
        (fun e => ne_of_lt positive (Int.ofNat_inj.mp
          (gap.symm.trans ((congrArg (fun z : Int => z.sub x) e).trans (Int.sub_self x)))).symm)
        ((intCong_lcm_iff s (L.add x) x).mp
          (Exists.intro Int.one (gap.trans (Int.mul_one L).symm)))))
    (fun h m hm e => (h Int.zero).elim (fun y hy => hy.left
      ((intCong_zero_iff y Int.zero).mp
        (Eq.subst (motive := fun k => IntCong (Int.ofNat k) y Int.zero) e (hy.right m hm)))))

/-- **Gluing of finitely many congruences.** For pairwise coprime moduli all prescribed residues
are met by exactly one congruence class modulo the product. In general the residues are
compatible exactly when the solutions form one congruence class modulo the least common
multiple. The moduli are all nonzero exactly when no integer is determined by its residues. -/
theorem finite_crt_gluing (s : NatList) (a : Nat → Int) :
    And (PairwiseCoprime s → Exists (fun x : Int => ∀ y : Int,
        Iff (Solves s a y) (IntCong (Int.ofNat s.prod) y x)))
      (And (Iff (Compatible s a) (Exists (fun x : Int => ∀ y : Int,
          Iff (Solves s a y) (IntCong (Int.ofNat s.lcm) y x))))
        (Iff (∀ m, Mem m s → Not (Eq m Nat.zero))
          (∀ x : Int, Exists (fun y : Int => And (Not (Eq y x))
            (∀ m, Mem m s → IntCong (Int.ofNat m) y x))))) :=
  And.intro
    (fun h => Exists.intro (crtSolve s a)
      (Eq.subst (motive := fun p => ∀ y : Int, Iff (Solves s a y)
          (IntCong (Int.ofNat p) y (crtSolve s a))) (lcm_eq_prod h)
        (solves_iff_of_solves (crtSolve_spec (compatible_of_pairwiseCoprime h a)))))
    (And.intro
      (Iff.intro
        (fun h => Exists.intro (crtSolve s a) (solves_iff_of_solves (crtSolve_spec h)))
        (fun h => h.elim (fun x hx => compatible_of_solves ((hx x).mpr (intCong_refl _ x)))))
      (not_pinned_iff s))

/-- For positive moduli, compatible residues are met by exactly one natural number below the
least common multiple. -/
theorem crt_unique_below_lcm {s : NatList} (positive : Nat.lt Nat.zero s.lcm) {a : Nat → Int}
    (h : Compatible s a) :
    Exists (fun x : Nat => And (Nat.lt x s.lcm) (And (Solves s a (Int.ofNat x))
      (∀ y : Nat, Nat.lt y s.lcm → Solves s a (Int.ofNat y) → Eq y x))) :=
  let z := crtSolve s a
  let x := intResidue z s.lcm
  have class_ := solves_iff_of_solves (crtSolve_spec h)
  have near : IntCong (Int.ofNat s.lcm) z (Int.ofNat x) := intCong_intResidue z positive
  Exists.intro x (And.intro (intResidue_lt z positive) (And.intro
    ((class_ (Int.ofNat x)).mpr (intCong_symm near))
    (fun y hy solved => eq_of_intCong_of_lt hy (intResidue_lt z positive)
      (intCong_trans ((class_ (Int.ofNat y)).mp solved) near))))

/-- For pairwise coprime moduli with positive product, all prescribed residues are met by
exactly one natural number below the product. -/
theorem crt_unique_below_prod {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) (a : Nat → Int) :
    Exists (fun x : Nat => And (Nat.lt x s.prod) (And (Solves s a (Int.ofNat x))
      (∀ y : Nat, Nat.lt y s.prod → Solves s a (Int.ofNat y) → Eq y x))) :=
  have same := lcm_eq_prod hs
  Eq.subst (motive := fun p => Exists (fun x : Nat => And (Nat.lt x p)
      (And (Solves s a (Int.ofNat x))
        (∀ y : Nat, Nat.lt y p → Solves s a (Int.ofNat y) → Eq y x)))) same
    (crt_unique_below_lcm (Eq.subst (motive := Nat.lt Nat.zero) same.symm positive)
      (compatible_of_pairwiseCoprime hs a))

end NatList

end Omega.Arithmetic
