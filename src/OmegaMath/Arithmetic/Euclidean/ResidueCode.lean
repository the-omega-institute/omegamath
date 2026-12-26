/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.Euclidean.ResidueWindow

/-!
Omega original.

Remainders as an error check. The word of a number is its list of remainders for pairwise
coprime moduli. When all numbers below the product are used, every word of remainders belongs
to one of them, so an error can never be noticed; a check becomes possible only when fewer
numbers are used.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

namespace NatList

/-! ### Selected channels -/

/-- Put a number in front of a list when the Boolean is true. -/
def keepIf (b : Bool) (head : Nat) (rest : NatList) : NatList :=
  Bool.rec (motive := fun _ => NatList) rest (NatList.cons head rest) b

/-- The entries at the positions selected by `A`. -/
def select (A : Nat → Bool) (s : NatList) : NatList :=
  NatList.rec (motive := fun _ => (Nat → Bool) → NatList) (fun _ => NatList.nil)
    (fun head _ selectTail A => keepIf (A Nat.zero) head (selectTail (fun i => A i.succ))) s A

/-- The selection that takes the value `b` at position zero and continues with `A`. -/
def consMask (b : Bool) (A : Nat → Bool) : Nat → Bool := fun i => Nat.rec b (fun j _ => A j) i

/-- Every selected entry is an entry of the list. -/
theorem mem_of_mem_select {s : NatList} {A : Nat → Bool} {m : Nat} (h : Mem m (select A s)) :
    Mem m s :=
  NatList.rec (motive := fun s => ∀ A, Mem m (select A s) → Mem m s) (fun _ h => h)
    (fun head tail ih A => Bool.rec
      (motive := fun t => Mem m (keepIf t head (select (fun i => A i.succ) tail)) →
        Mem m (NatList.cons head tail))
      (fun h => Or.inr (ih _ h)) (fun h => h.elim Or.inl (fun t => Or.inr (ih _ t)))
      (A Nat.zero)) s A h

/-- Selected entries of a pairwise coprime list are pairwise coprime. -/
theorem pairwiseCoprime_select {s : NatList} (h : PairwiseCoprime s) (A : Nat → Bool) :
    PairwiseCoprime (select A s) :=
  NatList.rec (motive := fun s => ∀ A, PairwiseCoprime s → PairwiseCoprime (select A s))
    (fun _ h => h)
    (fun head tail ih A h => Bool.rec
      (motive := fun t => PairwiseCoprime (keepIf t head (select (fun i => A i.succ) tail)))
      (ih _ h.right)
      (And.intro (fun m hm => h.left m (mem_of_mem_select hm)) (ih _ h.right))
      (A Nat.zero)) s A h

/-- The product of the selected entries divides the product of all entries. -/
theorem prod_select_dvd (s : NatList) (A : Nat → Bool) : Dvd (select A s).prod s.prod :=
  NatList.rec (motive := fun s => ∀ A, Dvd (select A s).prod s.prod) (fun _ => dvd_refl Nat.one)
    (fun head tail ih A => Bool.rec
      (motive := fun t => Dvd (prod (keepIf t head (select (fun i => A i.succ) tail)))
        (head.mul tail.prod))
      (dvd_trans (ih _) (dvd_mul_left tail.prod head)) (mul_dvd_mul (dvd_refl head) (ih _))
      (A Nat.zero)) s A

/-- A selection takes the whole list or fewer entries than the list has. -/
theorem select_eq_or_length_lt (s : NatList) (A : Nat → Bool) :
    Or (Eq (select A s) s) (Nat.lt (length (select A s)) (length s)) :=
  NatList.rec (motive := fun s => ∀ A,
      Or (Eq (select A s) s) (Nat.lt (length (select A s)) (length s))) (fun _ => Or.inl rfl)
    (fun head tail ih A =>
      let rest := select (fun i => A i.succ) tail
      Bool.rec (motive := fun t =>
          Or (Eq (keepIf t head rest) (NatList.cons head tail))
            (Nat.lt (length (keepIf t head rest)) (length tail).succ))
        (Or.inr ((ih _).elim
          (fun e => Eq.subst (motive := fun r => Nat.lt (length r) (length tail).succ) e.symm
            (Nat.le_refl (length tail).succ))
          (fun h => Nat.le.step h)))
        ((ih _).elim (fun e => Or.inl (congrArg (NatList.cons head) e))
          (fun h => Or.inr (Nat.succ_le_succ h)))
        (A Nat.zero)) s A

/-- When all entries are greater than one, a selection has a smaller product exactly when it
leaves out at least one entry. -/
theorem prod_select_lt_iff {s : NatList} (large : ∀ m, Mem m s → Nat.lt Nat.one m)
    (A : Nat → Bool) : Iff (Nat.lt (select A s).prod s.prod)
      (Nat.lt (length (select A s)) (length s)) :=
  have cases_ : Or (Eq (select A s) s) (And (Nat.lt (select A s).prod s.prod)
      (Nat.lt (length (select A s)) (length s))) :=
    NatList.rec (motive := fun s => ∀ A, (∀ m, Mem m s → Nat.lt Nat.one m) →
        Or (Eq (select A s) s) (And (Nat.lt (select A s).prod s.prod)
          (Nat.lt (length (select A s)) (length s)))) (fun _ _ => Or.inl rfl)
      (fun head tail ih A large =>
        let rest := select (fun i => A i.succ) tail
        have tailPos : Nat.lt Nat.zero tail.prod :=
          prod_pos (fun m hm => le_of_lt (large m (Or.inr hm)))
        have headLarge : Nat.lt Nat.one head := large head (Or.inl rfl)
        have grow : Nat.lt tail.prod (head.mul tail.prod) :=
          Eq.subst (motive := fun x => Nat.lt x (head.mul tail.prod)) (Nat.one_mul tail.prod)
            (Nat.mul_lt_mul_of_pos_right headLarge tailPos)
        have prior := ih (fun i => A i.succ) (fun m hm => large m (Or.inr hm))
        Bool.rec (motive := fun t =>
            Or (Eq (keepIf t head rest) (NatList.cons head tail))
              (And (Nat.lt (prod (keepIf t head rest)) (head.mul tail.prod))
                (Nat.lt (length (keepIf t head rest)) (length tail).succ)))
          (Or.inr (And.intro
            (lt_of_le_of_lt (le_of_dvd_of_pos (prod_select_dvd tail _) tailPos) grow)
            ((select_eq_or_length_lt tail _).elim
              (fun e => Eq.subst (motive := fun r => Nat.lt (length r) (length tail).succ) e.symm
                (Nat.le_refl (length tail).succ))
              (fun h => Nat.le.step h))))
          (prior.elim (fun e => Or.inl (congrArg (NatList.cons head) e))
            (fun h => Or.inr (And.intro
              (Nat.mul_lt_mul_of_pos_left h.left (le_of_lt headLarge))
              (Nat.succ_le_succ h.right))))
          (A Nat.zero)) s A large
  cases_.elim
    (fun e => Iff.intro
      (fun h => False.elim (ne_of_lt h (congrArg prod e)))
      (fun h => False.elim (ne_of_lt h (congrArg length e))))
    (fun h => Iff.intro (fun _ => h.right) (fun _ => h.left))

private theorem select_all (s : NatList) : Eq (select (fun _ => Bool.true) s) s :=
  NatList.rec (motive := fun s => Eq (select (fun _ => Bool.true) s) s) rfl
    (fun head _ ih => congrArg (NatList.cons head) ih) s

/-- When the product is greater than one, some selection leaves out exactly one entry and has
a smaller product. -/
theorem exists_select_all_but_one {s : NatList} (large : Nat.lt Nat.one s.prod) :
    Exists (fun A => And (Nat.lt (select A s).prod s.prod)
      (Eq (length (select A s)).succ (length s))) :=
  NatList.rec (motive := fun s => Nat.lt Nat.one s.prod →
      Exists (fun A => And (Nat.lt (select A s).prod s.prod)
        (Eq (length (select A s)).succ (length s))))
    (fun h => False.elim (lt_irrefl Nat.one h))
    (fun head tail ih large =>
      have whole : Nat.lt Nat.zero (head.mul tail.prod) := le_of_lt large
      have headPos : Nat.lt Nat.zero head :=
        pos_of_dvd_of_pos (dvd_mul_right head tail.prod) whole
      have tailPos : Nat.lt Nat.zero tail.prod :=
        pos_of_dvd_of_pos (dvd_mul_left tail.prod head) whole
      (le_or_lt head Nat.one).elim
        (fun small =>
          have unit : Eq (head.mul tail.prod) tail.prod :=
            (congrArg (fun h : Nat => h.mul tail.prod) (Nat.le_antisymm small headPos)).trans
              (Nat.one_mul tail.prod)
          (ih (Eq.subst (motive := Nat.lt Nat.one) unit large)).elim (fun A hA =>
            Exists.intro (consMask Bool.true A) (And.intro
              (Nat.mul_lt_mul_of_pos_left hA.left headPos) (congrArg Nat.succ hA.right))))
        (fun big => Exists.intro (consMask Bool.false (fun _ => Bool.true)) (And.intro
          (Eq.subst (motive := fun r => Nat.lt (prod r) (head.mul tail.prod))
            (select_all tail).symm
            (Eq.subst (motive := fun x => Nat.lt x (head.mul tail.prod)) (Nat.one_mul tail.prod)
              (Nat.mul_lt_mul_of_pos_right big tailPos)))
          (congrArg (fun r => (length r).succ) (select_all tail))))) s large

/-- For pairwise coprime moduli with positive product, a selection fails to tell all numbers
below the full product apart exactly when its own product is smaller. -/
theorem not_separates_select_iff {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) (A : Nat → Bool) :
    Iff (Not (Separates (select A s) s.prod)) (Nat.lt (select A s).prod s.prod) :=
  have window := separates_iff_le_prod (pairwiseCoprime_select hs A)
    (fun _ hm => pos_of_dvd_of_pos (dvd_prod_of_mem (mem_of_mem_select hm)) positive) s.prod
  Iff.intro
    (fun h => (le_or_lt s.prod (select A s).prod).elim
      (fun le => False.elim (h (window.mpr le))) (fun lt => lt))
    (fun h separated => lt_irrefl _ (lt_of_lt_of_le h (window.mp separated)))

/-! ### Distance of two words -/

/-- The number of moduli in the list for which two numbers have different remainders. -/
def distance (s : NatList) (x y : Nat) : Nat :=
  NatList.rec Nat.zero (fun m _ d =>
    Bool.rec d.succ d (natEq (divMod x m).remainder (divMod y m).remainder)) s

/-- The distance is zero exactly when all remainders agree. -/
theorem distance_eq_zero_iff (s : NatList) (x y : Nat) :
    Iff (Eq (distance s x y) Nat.zero) (SameResidues s x y) :=
  NatList.rec (motive := fun s => Iff (Eq (distance s x y) Nat.zero) (SameResidues s x y))
    (Iff.intro (fun _ _ h => False.elim h) (fun _ => rfl))
    (fun m tail ih =>
      natEq_cases (divMod x m).remainder (divMod y m).remainder
        (fun t => Iff (Eq (Bool.rec (motive := fun _ => Nat) (distance tail x y).succ
          (distance tail x y) t) Nat.zero) (SameResidues (NatList.cons m tail) x y))
        (fun same => Iff.intro
          (fun h k hk => hk.elim
            (fun e => Eq.subst (motive := fun k => Eq (divMod x k).remainder
              (divMod y k).remainder) e.symm same)
            (ih.mp h k))
          (fun h => ih.mpr (fun k hk => h k (Or.inr hk))))
        (fun different => Iff.intro (fun h => False.elim (Nat.succ_ne_zero _ h))
          (fun h => False.elim (different (h m (Or.inl rfl)))))) s

/-- If two numbers agree on the selected entries, the distance and the number of selected
entries together are at most the length of the list. -/
theorem distance_add_length_le {s : NatList} {A : Nat → Bool} {x y : Nat}
    (h : SameResidues (select A s) x y) :
    Nat.le ((distance s x y).add (length (select A s))) (length s) :=
  NatList.rec (motive := fun s => ∀ A, SameResidues (select A s) x y →
      Nat.le ((distance s x y).add (length (select A s))) (length s))
    (fun _ _ => Nat.le_refl Nat.zero)
    (fun m tail ih A =>
      let rest := select (fun i => A i.succ) tail
      let d := distance tail x y
      let word := fun t : Bool => Bool.rec (motive := fun _ => Nat) d.succ d t
      Bool.rec (motive := fun t => SameResidues (keepIf t m rest) x y →
          Nat.le ((distance (NatList.cons m tail) x y).add
            (length (keepIf t m rest))) (length tail).succ)
        (fun h =>
          have prior : Nat.le (d.add (length rest)) (length tail) := ih _ h
          natEq_cases (divMod x m).remainder (divMod y m).remainder
            (fun t => Nat.le ((word t).add (length rest)) (length tail).succ)
            (fun _ => Nat.le.step prior)
            (fun _ => Eq.subst (motive := fun n => Nat.le n (length tail).succ)
              (Nat.succ_add d (length rest)).symm (Nat.succ_le_succ prior)))
        (fun h => natEq_cases (divMod x m).remainder (divMod y m).remainder
            (fun t => Nat.le ((word t).add (length rest).succ) (length tail).succ)
            (fun _ => Nat.succ_le_succ (ih _ (fun k hk => h k (Or.inr hk))))
            (fun different => False.elim (different (h m (Or.inl rfl)))))
        (A Nat.zero)) s A h

/-- The distance is the number of entries left out by some selection on which the two numbers
agree. -/
theorem exists_select_distance (s : NatList) (x y : Nat) :
    Exists (fun A => And (SameResidues (select A s) x y)
      (Eq ((distance s x y).add (length (select A s))) (length s))) :=
  NatList.rec (motive := fun s => Exists (fun A => And (SameResidues (select A s) x y)
      (Eq ((distance s x y).add (length (select A s))) (length s))))
    (Exists.intro (fun _ => Bool.true) (And.intro (fun _ h => False.elim h) rfl))
    (fun m tail ih => ih.elim (fun A hA =>
      let d := distance tail x y
      let rest := select A tail
      let word := fun t : Bool => Bool.rec (motive := fun _ => Nat) d.succ d t
      natEq_cases (divMod x m).remainder (divMod y m).remainder
        (fun t => Exists (fun A => And (SameResidues (select A (NatList.cons m tail)) x y)
          (Eq ((word t).add (length (select A (NatList.cons m tail)))) (length tail).succ)))
        (fun same => Exists.intro (consMask Bool.true A) (And.intro
          (fun k hk => hk.elim
            (fun e => Eq.subst (motive := fun k => Eq (divMod x k).remainder
              (divMod y k).remainder) e.symm same) (hA.left k))
          (congrArg Nat.succ hA.right)))
        (fun _ => Exists.intro (consMask Bool.false A) (And.intro hA.left
          ((Nat.succ_add d (length rest)).trans (congrArg Nat.succ hA.right)))))) s

/-- Two different numbers below the product of pairwise coprime moduli have distance at least
one, and some pair has distance exactly one, when the product is greater than one. -/
theorem minimum_distance_eq_one {s : NatList} (hs : PairwiseCoprime s)
    (large : Nat.lt Nat.one s.prod) :
    And (∀ x y, Nat.lt x y → Nat.lt y s.prod → Nat.le Nat.one (distance s x y))
      (Exists (fun x => Exists (fun y => And (Nat.lt x y) (And (Nat.lt y s.prod)
        (Eq (distance s x y) Nat.one))))) :=
  have positive : Nat.lt Nat.zero s.prod := le_of_lt large
  have separated : Separates s s.prod := (separates_prod_iff
    (fun _ hm => pos_of_dvd_of_pos (dvd_prod_of_mem hm) positive)).mpr hs
  have lower : ∀ x y, Nat.lt x y → Nat.lt y s.prod → Nat.le Nat.one (distance s x y) :=
    fun x y hxy hy => pos_of_ne_zero (fun h => ne_of_lt hxy
      (separated x y (lt_of_lt_of_le hxy (le_of_lt hy)) hy ((distance_eq_zero_iff s x y).mp h)))
  And.intro lower ((exists_select_all_but_one large).elim (fun A hA =>
    let P := (select A s).prod
    have hP : Nat.lt Nat.zero P := pos_of_dvd_of_pos (prod_select_dvd s A) positive
    have agree : SameResidues (select A s) Nat.zero P := fun m hm =>
      (intCong_ofNat_iff_remainder_eq Nat.zero P m).mp (intCong_symm
        ((intCong_zero_right_iff _ _).mpr ((intDvd_ofNat_ofNat_iff m P).mpr
          (dvd_prod_of_mem hm))))
    have bound : Nat.le (distance s Nat.zero P) Nat.one :=
      Nat.le_of_add_le_add_right (b := length (select A s))
        (Eq.subst (motive := Nat.le ((distance s Nat.zero P).add (length (select A s))))
          (hA.right.symm.trans ((Nat.succ_add Nat.zero (length (select A s))).trans
            (congrArg Nat.succ (Nat.zero_add (length (select A s))))).symm)
          (distance_add_length_le agree))
    Exists.intro Nat.zero (Exists.intro P (And.intro hP (And.intro hA.left
      (Nat.le_antisymm bound (lower Nat.zero P hP hA.left)))))))

/-- **Blind channels and distance of the full residue code.** Let pairwise coprime moduli have
product `M` greater than one. The largest selections of moduli with product below `M`, that is
the largest selections that do not tell the numbers below `M` apart, leave out exactly one
modulus; the smallest distance of two different numbers below `M` is one; all moduli together
tell these numbers apart; and some two of them differ in exactly one remainder. The moduli need
neither be ordered nor exceed one individually. -/
theorem full_crt_blind_count_distance_and_detection_limit {s : NatList}
    (hs : PairwiseCoprime s) (large : Nat.lt Nat.one s.prod) :
    And (And
        (Exists (fun A => And (Nat.lt (select A s).prod s.prod)
          (Eq (length (select A s)).succ (length s))))
        (∀ A, Nat.lt (select A s).prod s.prod → Nat.lt (length (select A s)) (length s)))
      (And (∀ x y, Nat.lt x y → Nat.lt y s.prod → Nat.le Nat.one (distance s x y))
        (And (Separates s s.prod)
          (Exists (fun x => Exists (fun y => And (Nat.lt x y) (And (Nat.lt y s.prod)
            (Eq (distance s x y) Nat.one))))))) :=
  have minimum := minimum_distance_eq_one hs large
  And.intro
    (And.intro (exists_select_all_but_one large)
      (fun A h => (select_eq_or_length_lt s A).elim
        (fun e => False.elim (ne_of_lt h (congrArg prod e))) (fun lt => lt)))
    (And.intro minimum.left (And.intro
      ((separates_prod_iff (fun _ hm =>
        pos_of_dvd_of_pos (dvd_prod_of_mem hm) (le_of_lt large))).mpr hs)
      minimum.right))

/-- A nonempty list of numbers greater than one has a product greater than one. -/
theorem one_lt_prod {s : NatList} (nonempty : Nat.lt Nat.zero (length s))
    (large : ∀ m, Mem m s → Nat.lt Nat.one m) : Nat.lt Nat.one s.prod :=
  NatList.rec (motive := fun s => Nat.lt Nat.zero (length s) →
      (∀ m, Mem m s → Nat.lt Nat.one m) → Nat.lt Nat.one s.prod)
    (fun h _ => False.elim (lt_irrefl Nat.zero h))
    (fun head tail _ _ large => lt_of_lt_of_le (large head (Or.inl rfl))
      (le_of_dvd_of_pos (dvd_mul_right head tail.prod)
        (prod_pos (s := NatList.cons head tail) (fun m hm => le_of_lt (large m hm)))))
    s nonempty large

/-! ### What the check misses -/

/-- The entry at position `i`, zero beyond the end of the list. -/
def entry (s : NatList) (i : Nat) : Nat :=
  NatList.rec (motive := fun _ => Nat → Nat) (fun _ => Nat.zero)
    (fun head _ tailEntry i => Nat.rec head (fun j _ => tailEntry j) i) s i

/-- The number at a position of the list is the entry there. -/
theorem entry_eq_of_at {s : NatList} {i m : Nat} (h : At s i m) : Eq (entry s i) m :=
  NatList.rec (motive := fun s => ∀ i, At s i m → Eq (entry s i) m)
    (fun _ h => False.elim h)
    (fun head tail ih i => Nat.rec (motive := fun i => At (NatList.cons head tail) i m →
      Eq (entry (NatList.cons head tail) i) m) Eq.symm (fun i _ => ih i) i) s i h

/-- A word of remainders: at every position a number below the modulus there. -/
def IsWord (s : NatList) (r : Nat → Nat) : Prop := ∀ i m, At s i m → Nat.lt (r i) m

/-- The word `r` consists of the remainders of the number `x`. -/
def Reads (s : NatList) (x : Nat) (r : Nat → Nat) : Prop :=
  ∀ i m, At s i m → Eq (divMod x m).remainder (r i)

/-- The word passes the check for the window `0, …, N - 1`: some number in the window has
these remainders. -/
def PassesCheck (s : NatList) (N : Nat) (r : Nat → Nat) : Prop :=
  Exists (fun x => And (Nat.lt x N) (Reads s x r))

/-- The number below the least common multiple computed from a word of remainders. -/
def decode (s : NatList) (r : Nat → Nat) : Nat :=
  intResidue (crtSolve s (fun i => Int.ofNat (r i))) s.lcm

/-- Reading the remainders of a word is solving the system of congruences it prescribes. -/
theorem reads_iff_solves {s : NatList} {r : Nat → Nat} (word : IsWord s r) (x : Nat) :
    Iff (Reads s x r) (Solves s (fun i => Int.ofNat (r i)) (Int.ofNat x)) :=
  Iff.intro
    (fun h i m hm => (intCong_ofNat_iff_remainder_eq x (r i) m).mpr
      ((h i m hm).trans (divMod_remainder_of_lt (word i m hm)).symm))
    (fun h i m hm => ((intCong_ofNat_iff_remainder_eq x (r i) m).mp (h i m hm)).trans
      (divMod_remainder_of_lt (word i m hm)))

/-- For pairwise coprime moduli with positive product, a number has the remainders of a word
exactly when it is congruent to the decoded number modulo the product; the decoded number is
below the product. -/
theorem decode_spec {s : NatList} (hs : PairwiseCoprime s) (positive : Nat.lt Nat.zero s.prod)
    {r : Nat → Nat} (word : IsWord s r) :
    And (Nat.lt (decode s r) s.prod) (∀ x, Iff (Reads s x r)
      (Eq (divMod x s.prod).remainder (decode s r))) :=
  let a := fun i => Int.ofNat (r i)
  let z := crtSolve s a
  have same := lcm_eq_prod hs
  have lcmPos : Nat.lt Nat.zero s.lcm := Eq.subst (motive := Nat.lt Nat.zero) same.symm positive
  have below : Nat.lt (decode s r) s.lcm := intResidue_lt z lcmPos
  have near : IntCong (Int.ofNat s.lcm) z (Int.ofNat (decode s r)) :=
    intCong_intResidue z lcmPos
  have solved := solves_iff_of_solves (crtSolve_spec (compatible_of_pairwiseCoprime hs a))
  Eq.subst (motive := fun p => And (Nat.lt (decode s r) p) (∀ x, Iff (Reads s x r)
      (Eq (divMod x p).remainder (decode s r)))) same
    (And.intro below (fun x => Iff.intro
      (fun h => ((intCong_ofNat_iff_remainder_eq x (decode s r) s.lcm).mp
        (intCong_trans ((solved (Int.ofNat x)).mp ((reads_iff_solves word x).mp h)) near)).trans
          (divMod_remainder_of_lt below))
      (fun h => (reads_iff_solves word x).mpr ((solved (Int.ofNat x)).mpr
        (intCong_trans ((intCong_ofNat_iff_remainder_eq x (decode s r) s.lcm).mpr
          (h.trans (divMod_remainder_of_lt below).symm)) (intCong_symm near))))))

private theorem remainder_le (x m : Nat) (hm : Nat.lt Nat.zero m) :
    Nat.le (divMod x m).remainder x :=
  Eq.subst (motive := Nat.le (divMod x m).remainder) (divMod_spec x m hm).left.symm
    (Nat.le_add_left (divMod x m).remainder (m.mul (divMod x m).quotient))

/-- **What the check sees.** A word passes the check for the window `0, …, N - 1` exactly when
its decoded number lies in the window. -/
theorem passesCheck_iff {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) {r : Nat → Nat} (word : IsWord s r) (N : Nat) :
    Iff (PassesCheck s N r) (Nat.lt (decode s r) N) :=
  have spec := decode_spec hs positive word
  Iff.intro
    (fun h => h.elim (fun x hx => lt_of_le_of_lt
      (Eq.subst (motive := fun d => Nat.le d x) ((spec.right x).mp hx.right)
        (remainder_le x s.prod positive)) hx.left))
    (fun h => Exists.intro (decode s r) (And.intro h
      ((spec.right (decode s r)).mpr (divMod_remainder_of_lt spec.left))))

/-- **Exact set of undetected errors.** A number `x` from a window of at most the full product
is sent and the word `r` is received. The word is wrong and still passes the check exactly
when its decoded number is a different number in the window. -/
theorem undetected_error_iff {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) {N x : Nat} (window : Nat.le N s.prod)
    (sent : Nat.lt x N) {r : Nat → Nat} (word : IsWord s r) :
    Iff (And (Not (Reads s x r)) (PassesCheck s N r))
      (And (Not (Eq (decode s r) x)) (Nat.lt (decode s r) N)) :=
  have spec := decode_spec hs positive word
  have check := passesCheck_iff hs positive word N
  have small : Eq (divMod x s.prod).remainder x :=
    divMod_remainder_of_lt (lt_of_lt_of_le sent window)
  Iff.intro
    (fun h => And.intro
      (fun e => h.left ((spec.right x).mpr (small.trans e.symm))) (check.mp h.right))
    (fun h => And.intro
      (fun reads => h.left (((spec.right x).mp reads).symm.trans small)) (check.mpr h.right))

/-- **No redundancy, no detection.** Every word of remainders passes the check exactly when the
window contains all numbers below the product. -/
theorem every_word_passes_iff {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) (N : Nat) :
    Iff (∀ r, IsWord s r → PassesCheck s N r) (Nat.le s.prod N) :=
  Iff.intro
    (fun h => (le_or_lt s.prod N).elim (fun le => le) (fun lt =>
      let r := fun i => (divMod N (entry s i)).remainder
      have read : Reads s N r := fun _ _ hm => congrArg (fun k => (divMod N k).remainder)
        (entry_eq_of_at hm).symm
      have word : IsWord s r := fun i m hm => Eq.subst (motive := fun v => Nat.lt v m)
        (read i m hm) (divMod_spec N m (pos_of_dvd_of_pos
          (dvd_prod_of_mem ((mem_iff_at m s).mpr (Exists.intro i hm))) positive)).right
      have value : Eq N (decode s r) := (divMod_remainder_of_lt lt).symm.trans
        (((decode_spec hs positive word).right N).mp read)
      False.elim (ne_of_lt ((passesCheck_iff hs positive word N).mp (h r word)) value.symm)))
    (fun h _ word => (passesCheck_iff hs positive word N).mpr
      (lt_of_lt_of_le (decode_spec hs positive word).left h))

/-- When all numbers below the product are in use, every wrong word is the word of a different
number in use, so no error is detected. -/
theorem every_error_undetected {s : NatList} (hs : PairwiseCoprime s) {x : Nat}
    (sent : Nat.lt x s.prod) {r : Nat → Nat} (word : IsWord s r) (wrong : Not (Reads s x r)) :
    Exists (fun y => And (Nat.lt y s.prod) (And (Not (Eq y x)) (Reads s y r))) :=
  have positive := lt_of_le_of_lt (Nat.zero_le x) sent
  have spec := decode_spec hs positive word
  have read : Reads s (decode s r) r :=
    (spec.right (decode s r)).mpr (divMod_remainder_of_lt spec.left)
  Exists.intro (decode s r) (And.intro spec.left (And.intro
    (fun e => wrong (Eq.subst (motive := fun y => Reads s y r) e read)) read))

/-- Numbers with equal remainders at all positions but one have distance at most one. -/
theorem distance_le_one_of_at {s : NatList} {i x y : Nat}
    (agree : ∀ j m, At s j m → Not (Eq j i) →
      Eq (divMod x m).remainder (divMod y m).remainder) :
    Nat.le (distance s x y) Nat.one :=
  NatList.rec (motive := fun s => ∀ i, (∀ j m, At s j m → Not (Eq j i) →
      Eq (divMod x m).remainder (divMod y m).remainder) → Nat.le (distance s x y) Nat.one)
    (fun _ _ => Nat.zero_le Nat.one)
    (fun m tail ih i =>
      let d := distance tail x y
      let word := fun t : Bool => Bool.rec (motive := fun _ => Nat) d.succ d t
      Nat.rec (motive := fun i => (∀ j k, At (NatList.cons m tail) j k → Not (Eq j i) →
          Eq (divMod x k).remainder (divMod y k).remainder) →
            Nat.le (distance (NatList.cons m tail) x y) Nat.one)
        (fun agree =>
          have rest : Eq d Nat.zero := (distance_eq_zero_iff tail x y).mpr (fun k hk =>
            ((mem_iff_at k tail).mp hk).elim (fun j hj =>
              agree j.succ k hj (Nat.succ_ne_zero j)))
          natEq_cases (divMod x m).remainder (divMod y m).remainder
            (fun t => Nat.le (word t) Nat.one)
            (fun _ => Eq.subst (motive := fun n => Nat.le n Nat.one) rest.symm
              (Nat.zero_le Nat.one))
            (fun _ => Eq.subst (motive := fun n => Nat.le n.succ Nat.one) rest.symm
              (Nat.le_refl Nat.one)))
        (fun i _ agree => natEq_cases (divMod x m).remainder (divMod y m).remainder
          (fun t => Nat.le (word t) Nat.one)
          (fun _ => ih i (fun j k hk ne =>
            agree j.succ k hk (fun e => ne (Nat.succ.inj e))))
          (fun different => False.elim (different (agree Nat.zero m rfl
            (fun e => Nat.succ_ne_zero i e.symm)))))
        i) s i agree

/-- Changing the remainder of a number at one position to any other remainder there gives the
word of another number below the product, at distance exactly one. -/
theorem single_error_undetected {s : NatList} (hs : PairwiseCoprime s) {x : Nat}
    (positive : Nat.lt Nat.zero s.prod) {i m t : Nat} (hm : At s i m) (ht : Nat.lt t m)
    (changed : Not (Eq t (divMod x m).remainder)) :
    Exists (fun y => And (Nat.lt y s.prod) (And (Eq (divMod y m).remainder t)
      (And (∀ j n, At s j n → Not (Eq j i) →
          Eq (divMod x n).remainder (divMod y n).remainder)
        (Eq (distance s x y) Nat.one)))) :=
  let a := fun j => Bool.rec (motive := fun _ => Int) (Int.ofNat x) (Int.ofNat t) (natEq j i)
  have here : Eq (a i) (Int.ofNat t) := natEq_cases i i
    (fun b => Eq (Bool.rec (motive := fun _ => Int) (Int.ofNat x) (Int.ofNat t) b) (Int.ofNat t))
    (fun _ => rfl) (fun ne => False.elim (ne rfl))
  have there : ∀ j, Not (Eq j i) → Eq (a j) (Int.ofNat x) := fun j ne => natEq_cases j i
    (fun b => Eq (Bool.rec (motive := fun _ => Int) (Int.ofNat x) (Int.ofNat t) b) (Int.ofNat x))
    (fun e => False.elim (ne e)) (fun _ => rfl)
  (crt_unique_below_prod hs positive a).elim (fun y hy =>
    have value : Eq (divMod y m).remainder t :=
      ((intCong_ofNat_iff_remainder_eq y t m).mp (Eq.subst
        (motive := fun z => IntCong (Int.ofNat m) (Int.ofNat y) z) here
        (hy.right.left i m hm))).trans (divMod_remainder_of_lt ht)
    have agree : ∀ j n, At s j n → Not (Eq j i) →
        Eq (divMod x n).remainder (divMod y n).remainder := fun j n hn ne =>
      ((intCong_ofNat_iff_remainder_eq y x n).mp (Eq.subst
        (motive := fun z => IntCong (Int.ofNat n) (Int.ofNat y) z) (there j ne)
        (hy.right.left j n hn))).symm
    Exists.intro y (And.intro hy.left (And.intro value (And.intro agree (Nat.le_antisymm
      (distance_le_one_of_at agree)
      (pos_of_ne_zero (fun h => changed (value.symm.trans
        ((distance_eq_zero_iff s x y).mp h m
          ((mem_iff_at m s).mpr (Exists.intro i hm))).symm))))))))

/-- An example for the moduli 2 and 3: the numbers 0 and 3 are both below 6 and differ only in
the remainder modulo 2, so this single error goes unnoticed. With only the numbers 0 and 1 in
use, the received word `(1, 0)` belongs to none of them and the same error is detected. -/
theorem two_three_example :
    let two := Nat.one.succ
    let three := two.succ
    let s := NatList.cons two (NatList.cons three NatList.nil)
    let r := fun i => (divMod three (entry s i)).remainder
    And (And (Nat.lt three s.prod) (And (Reads s three r) (Eq (distance s Nat.zero three) Nat.one)))
      (Not (PassesCheck s two r)) :=
  let two := Nat.one.succ
  let three := two.succ
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  And.intro
    (And.intro (Nat.succ_le_succ (Nat.succ_le_succ (Nat.succ_le_succ (pos _))))
      (And.intro (fun _ _ hm => congrArg (fun k => (divMod three k).remainder)
        (entry_eq_of_at hm).symm) rfl))
    (fun h => h.elim (fun x hx =>
      have mod2 : Eq (divMod x two).remainder Nat.one := hx.right Nat.zero two rfl
      have mod3 : Eq (divMod x three).remainder Nat.zero := hx.right Nat.one three rfl
      have small2 := divMod_remainder_of_lt hx.left
      have small3 := divMod_remainder_of_lt (lt_of_lt_of_le hx.left (Nat.le.step (Nat.le_refl two)))
      Nat.succ_ne_zero Nat.zero (mod2.symm.trans (small2.trans (small3.symm.trans mod3)))))

/-! ### Overflow -/

/-- **Reading an overflow.** Remainders of two addends below `M` decide whether the sum reaches
`M` exactly when they tell all numbers below `M` apart. -/
theorem overflow_readable_iff (s : NatList) (M : Nat) :
    Iff (∀ x x' y y', Nat.lt x M → Nat.lt x' M → Nat.lt y M → Nat.lt y' M →
        SameResidues s x x' → SameResidues s y y' →
        Iff (Nat.le M (x.add y)) (Nat.le M (x'.add y')))
      (Separates s M) :=
  Iff.intro
    (fun h =>
      have apart : ∀ x z, Nat.lt x z → Nat.lt z M → Not (SameResidues s x z) :=
        fun x z hxz hz same => (Nat.le.dest (le_of_lt hz)).elim (fun d hd =>
          have dBelow : Nat.lt d M := Eq.subst (motive := Nat.lt d) hd
            (Eq.subst (motive := fun n => Nat.lt n (z.add d)) (Nat.zero_add d)
              (add_lt_add_right (lt_of_le_of_lt (Nat.zero_le x) hxz) d))
          have reach : Nat.le M (z.add d) :=
            Eq.subst (motive := fun n => Nat.le n (z.add d)) hd (Nat.le_refl (z.add d))
          have low : Nat.lt (x.add d) M :=
            Eq.subst (motive := Nat.lt (x.add d)) hd (add_lt_add_right hxz d)
          lt_irrefl _ (lt_of_lt_of_le low ((h x z d d (lt_of_lt_of_le hxz (le_of_lt hz)) hz
            dBelow dBelow same (fun _ _ => rfl)).mpr reach)))
      fun x y hx hy same => (le_or_lt x y).elim
        (fun le => (le_or_lt y x).elim (Nat.le_antisymm le)
          (fun lt => False.elim (apart x y lt hy same)))
        (fun lt => False.elim (apart y x lt hx (fun m hm => (same m hm).symm))))
    (fun h x x' y y' hx hx' hy hy' sx sy =>
      have total : Eq (x.add y) (x'.add y') :=
        Eq.map₂ Nat.add (h x x' hx hx' sx) (h y y' hy hy' sy)
      Eq.subst (motive := fun n => Iff (Nat.le M (x.add y)) (Nat.le M n)) total
        (Iff.intro (fun h => h) (fun h => h)))

/-- For pairwise coprime moduli, the remainders of two addends in the selected channels decide
whether the sum reaches the full product exactly when the selected product is not smaller. -/
theorem overflow_readable_select_iff {s : NatList} (hs : PairwiseCoprime s)
    (positive : Nat.lt Nat.zero s.prod) (A : Nat → Bool) :
    Iff (∀ x x' y y', Nat.lt x s.prod → Nat.lt x' s.prod → Nat.lt y s.prod → Nat.lt y' s.prod →
        SameResidues (select A s) x x' → SameResidues (select A s) y y' →
        Iff (Nat.le s.prod (x.add y)) (Nat.le s.prod (x'.add y')))
      (Nat.le s.prod (select A s).prod) :=
  have read := overflow_readable_iff (select A s) s.prod
  have window := separates_iff_le_prod (pairwiseCoprime_select hs A)
    (fun _ hm => pos_of_dvd_of_pos (dvd_prod_of_mem (mem_of_mem_select hm)) positive) s.prod
  Iff.intro (fun h => window.mp (read.mp h)) (fun h => read.mpr (window.mpr h))

/-- If the selected moduli have product `P` smaller than the full product `M`, the numbers `0`
and `P` agree on them, while adding `M - P` stays below `M` for `0` and reaches `M` for `P`. -/
theorem partial_channels_miss_overflow (s : NatList) (A : Nat → Bool)
    (small : Nat.lt (select A s).prod s.prod) :
    let P := (select A s).prod
    let M := s.prod
    And (SameResidues (select A s) Nat.zero P)
      (And (Nat.lt (Nat.zero.add (Nat.sub M P)) M) (Eq (P.add (Nat.sub M P)) M)) :=
  let P := (select A s).prod
  let M := s.prod
  let d := Nat.sub M P
  have hP : Nat.lt Nat.zero P := pos_of_dvd_of_pos (prod_select_dvd s A)
    (lt_of_le_of_lt (Nat.zero_le P) small)
  have total : Eq (P.add d) M := Nat.add_sub_of_le (le_of_lt small)
  And.intro
    (fun m hm => (intCong_ofNat_iff_remainder_eq Nat.zero P m).mp (intCong_symm
      ((intCong_zero_right_iff _ _).mpr ((intDvd_ofNat_ofNat_iff m P).mpr (dvd_prod_of_mem hm)))))
    (And.intro (Eq.subst (motive := Nat.lt (Nat.zero.add d)) total (add_lt_add_right hP d)) total)

end NatList

end Omega.Arithmetic
