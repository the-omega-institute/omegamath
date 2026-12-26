/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Algebra.QuadraticExt.Ring
public import OmegaMath.Arithmetic.Euclidean.ChineseRemainder

/-!
Omega original.

The ring of integers modulo a product of pairwise coprime moduli is the product of the rings
modulo the single moduli. Both rings are given by operations and their congruence. The
residues that are one in a single channel and zero in the others are idempotent, orthogonal
and add up to one, and they compute the inverse map.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- Integer addition and multiplication, with congruence modulo `m` as equality. -/
def residueRing (m : Nat) : CommRingOps Int (IntCong (Int.ofNat m)) where
  constant := intRing.constant
  add := Int.add
  mul := Int.mul
  neg := Int.neg

/-- The integers modulo `m` form a commutative ring, for every natural number `m`. -/
theorem residueRingLaws (m : Nat) : (residueRing m).Laws :=
  have lift {x y : Int} (h : Eq x y) : IntCong (Int.ofNat m) x y := intCong_of_eq _ h
  CommRingOps.Laws.intro (r := residueRing m) (intCong_refl _) intCong_symm intCong_trans
    intCong_add intCong_mul intCong_neg (fun x y => lift (Int.add_comm x y))
    (fun x y z => lift (Int.add_assoc x y z)) (fun x => lift (Int.add_zero x))
    (fun x => lift (Int.add_right_neg x)) (fun x y => lift (Int.mul_comm x y))
    (fun x y z => lift (Int.mul_assoc x y z)) (fun x => lift (Int.mul_one x))
    (fun x => lift (Int.mul_zero x)) (fun x y z => lift (Int.mul_add x y z))

namespace NatList

/-- Two families of integers agree in every channel: at each position they are congruent for
the modulus there. -/
def ChannelCong (s : NatList) (a b : Nat → Int) : Prop :=
  ∀ i m, At s i m → IntCong (Int.ofNat m) (a i) (b i)

/-- The product of the residue rings of a list: operations channel by channel. -/
def channelRing (s : NatList) : CommRingOps (Nat → Int) (ChannelCong s) where
  constant := fun k _ => intRing.constant k
  add := fun a b i => (a i).add (b i)
  mul := fun a b i => (a i).mul (b i)
  neg := fun a i => (a i).neg

/-- The product of the residue rings of a list is a commutative ring. -/
theorem channelRingLaws (s : NatList) : (channelRing s).Laws :=
  CommRingOps.Laws.intro (r := channelRing s)
    (fun a i _ _ => intCong_refl _ (a i))
    (fun h i m hm => intCong_symm (h i m hm))
    (fun h g i m hm => intCong_trans (h i m hm) (g i m hm))
    (fun h g i m hm => intCong_add (h i m hm) (g i m hm))
    (fun h g i m hm => intCong_mul (h i m hm) (g i m hm))
    (fun h i m hm => intCong_neg (h i m hm))
    (fun a b i m _ => (residueRingLaws m).add_comm (a i) (b i))
    (fun a b c i m _ => (residueRingLaws m).add_assoc (a i) (b i) (c i))
    (fun a i m _ => (residueRingLaws m).add_zero (a i))
    (fun a i m _ => (residueRingLaws m).add_neg (a i))
    (fun a b i m _ => (residueRingLaws m).mul_comm (a i) (b i))
    (fun a b c i m _ => (residueRingLaws m).mul_assoc (a i) (b i) (c i))
    (fun a i m _ => (residueRingLaws m).mul_one (a i))
    (fun a i m _ => (residueRingLaws m).mul_zero (a i))
    (fun a b c i m _ => (residueRingLaws m).mul_add (a i) (b i) (c i))

/-- The channel map sends an integer to its residues for all moduli. -/
def channels (x : Int) : Nat → Int := fun _ => x

/-- **The channel map is a ring isomorphism.** For pairwise coprime moduli it is well defined
and injective modulo the product, reaches every family of residues, and preserves zero, one,
sums, products and negatives. -/
theorem crt_ring_isomorphism {s : NatList} (hs : PairwiseCoprime s) :
    And (∀ x y : Int, Iff ((residueRing s.prod).eqv x y)
        ((channelRing s).eqv (channels x) (channels y)))
      (And (∀ a, Exists (fun x : Int => (channelRing s).eqv (channels x) a))
        (And (∀ k, (channelRing s).eqv (channels ((residueRing s.prod).constant k))
            ((channelRing s).constant k))
          (And (∀ x y, (channelRing s).eqv (channels ((residueRing s.prod).add x y))
              ((channelRing s).add (channels x) (channels y)))
            (And (∀ x y, (channelRing s).eqv (channels ((residueRing s.prod).mul x y))
                ((channelRing s).mul (channels x) (channels y)))
              (∀ x, (channelRing s).eqv (channels ((residueRing s.prod).neg x))
                ((channelRing s).neg (channels x))))))) :=
  have law := channelRingLaws s
  And.intro
    (fun x y =>
      have whole := intCong_prod_iff hs x y
      Iff.intro
        (fun h i m hm => whole.mp h m ((mem_iff_at m s).mpr (Exists.intro i hm)))
        (fun h => whole.mpr (fun m hm => ((mem_iff_at m s).mp hm).elim (fun i hi => h i m hi))))
    (And.intro (fun a => (pairwiseCoprime_iff_all_solvable s).mp hs a)
      (And.intro (fun k => law.refl ((channelRing s).constant k))
        (And.intro (fun x y => law.refl ((channelRing s).add (channels x) (channels y)))
          (And.intro (fun x y => law.refl ((channelRing s).mul (channels x) (channels y)))
            (fun x => law.refl ((channelRing s).neg (channels x)))))))

/-! ### Channel switches -/

/-- The integers `e i` are switches: `e i` is one in channel `i` and zero in every other. -/
def Switches (s : NatList) (e : Nat → Int) : Prop :=
  ∀ i m, At s i m → Solves s (unitResidue i) (e i)

/-- For pairwise coprime moduli the computed solutions for the unit residues are switches. -/
theorem crtSolve_switches {s : NatList} (hs : PairwiseCoprime s) :
    Switches s (fun i => crtSolve s (unitResidue i)) :=
  fun i _ _ => crtSolve_spec (compatible_of_pairwiseCoprime hs (unitResidue i))

/-- The sum of `a i * e i` over the first `n` positions. -/
def weightedSum (a e : Nat → Int) (n : Nat) : Int :=
  Nat.rec Int.zero (fun i total => total.add ((a i).mul (e i))) n

/-- The list has a number at every position below its length and at no other position. -/
theorem at_iff_lt_length (s : NatList) (i : Nat) : Iff (Exists (fun m => At s i m))
    (Nat.lt i (length s)) :=
  NatList.rec (motive := fun s => ∀ i, Iff (Exists (fun m => At s i m))
      (Nat.lt i (length s)))
    (fun i => Iff.intro (fun h => h.elim (fun _ h => False.elim h))
      (fun h => False.elim (Nat.not_succ_le_zero i h)))
    (fun head tail ih i => Nat.rec
      (motive := fun i => Iff (Exists (fun m => At (NatList.cons head tail) i m))
        (Nat.lt i (length tail).succ))
      (Iff.intro (fun _ => Nat.succ_le_succ (Nat.zero_le _))
        (fun _ => Exists.intro head rfl))
      (fun i _ => Iff.intro (fun h => Nat.succ_le_succ ((ih i).mp h))
        (fun h => (ih i).mpr (Nat.le_of_succ_le_succ h))) i) s i

/-- **The inverse of the channel map.** Prescribed residues `a i` are met by the sum of
`a i * e i`, for any switches `e`. -/
theorem weightedSum_solves {s : NatList} {e : Nat → Int} (he : Switches s e) (a : Nat → Int) :
    Solves s a (weightedSum a e (length s)) :=
  fun j m hj =>
    have total (n : Nat) : Nat.le n (length s) →
        And (Nat.le n j → IntCong (Int.ofNat m) (weightedSum a e n) Int.zero)
          (Nat.lt j n → IntCong (Int.ofNat m) (weightedSum a e n) (a j)) :=
      Nat.rec (motive := fun n => Nat.le n (length s) →
          And (Nat.le n j → IntCong (Int.ofNat m) (weightedSum a e n) Int.zero)
            (Nat.lt j n → IntCong (Int.ofNat m) (weightedSum a e n) (a j)))
        (fun _ => And.intro (fun _ => intCong_refl _ Int.zero)
          (fun h => False.elim (Nat.not_succ_le_zero j h)))
        (fun n ih hn =>
          have prior := ih (le_of_lt hn)
          have switch : IntCong (Int.ofNat m) (e n) (unitResidue n j) :=
            ((at_iff_lt_length s n).mpr hn).elim (fun k hk => he n k hk j m hj)
          have term : IntCong (Int.ofNat m) ((a n).mul (e n)) ((a n).mul (unitResidue n j)) :=
            intCong_mul (intCong_refl _ (a n)) switch
          natEq_cases j n (fun _ => And
              (Nat.le n.succ j → IntCong (Int.ofNat m) (weightedSum a e n.succ) Int.zero)
              (Nat.lt j n.succ → IntCong (Int.ofNat m) (weightedSum a e n.succ) (a j)))
            (fun same =>
              have value : Eq (Int.zero.add ((a n).mul (unitResidue n j))) (a j) :=
                (Int.zero_add _).trans ((Eq.subst
                  (motive := fun i => Eq ((a n).mul (unitResidue n i)) ((a n).mul Int.one))
                  same.symm (congrArg (a n).mul (unitResidue_self n))).trans
                    ((Int.mul_one (a n)).trans (congrArg a same.symm)))
              And.intro
                (fun h => False.elim (lt_irrefl j
                  (Eq.subst (motive := fun i => Nat.lt i j) same.symm h)))
                (fun _ => intCong_trans (intCong_add
                  (prior.left (Eq.subst (motive := Nat.le n) same.symm (Nat.le_refl n))) term)
                  (intCong_of_eq _ value)))
            (fun ne =>
              have keep : IntCong (Int.ofNat m) (weightedSum a e n.succ) (weightedSum a e n) :=
                intCong_trans (intCong_add (intCong_refl _ (weightedSum a e n)) term)
                  (intCong_of_eq _ ((congrArg (fun z : Int => (weightedSum a e n).add z)
                    ((congrArg (a n).mul (unitResidue_ne ne)).trans (Int.mul_zero (a n)))).trans
                      (Int.add_zero (weightedSum a e n))))
              And.intro (fun h => intCong_trans keep (prior.left (le_of_lt h)))
                (fun h => intCong_trans keep
                  (prior.right (lt_of_le_of_ne (Nat.le_of_succ_le_succ h) ne))))) n
    (total (length s) (Nat.le_refl (length s))).right
      ((at_iff_lt_length s j).mp (Exists.intro m hj))

/-- For pairwise coprime moduli, the integers with prescribed residues `a i` are exactly those
congruent to the sum of `a i * e i` modulo the product, for any switches `e`. -/
theorem solves_iff_weightedSum {s : NatList} (hs : PairwiseCoprime s) {e : Nat → Int}
    (he : Switches s e) (a : Nat → Int) (x : Int) :
    Iff (Solves s a x) (IntCong (Int.ofNat s.prod) x (weightedSum a e (length s))) :=
  Eq.subst (motive := fun p => Iff (Solves s a x)
      (IntCong (Int.ofNat p) x (weightedSum a e (length s)))) (lcm_eq_prod hs)
    (solves_iff_of_solves (weightedSum_solves he a) x)

private theorem cong_prod_of_channels {s : NatList} (hs : PairwiseCoprime s) {x y : Int}
    (h : ∀ i m, At s i m → IntCong (Int.ofNat m) x y) : IntCong (Int.ofNat s.prod) x y :=
  (intCong_prod_iff hs x y).mpr (fun m hm =>
    ((mem_iff_at m s).mp hm).elim (fun i hi => h i m hi))

/-- Switches are idempotent modulo the product, products of different switches vanish, and
the switches add up to one. -/
theorem switches_idempotent_orthogonal {s : NatList} (hs : PairwiseCoprime s) {e : Nat → Int}
    (he : Switches s e) :
    And (∀ i, Nat.lt i (length s) → IntCong (Int.ofNat s.prod) ((e i).mul (e i)) (e i))
      (And (∀ i j, Nat.lt i (length s) → Nat.lt j (length s) → Not (Eq i j) →
          IntCong (Int.ofNat s.prod) ((e i).mul (e j)) Int.zero)
        (IntCong (Int.ofNat s.prod) (weightedSum (fun _ => Int.one) e (length s)) Int.one)) :=
  have switch {i : Nat} (hi : Nat.lt i (length s)) : Solves s (unitResidue i) (e i) :=
    ((at_iff_lt_length s i).mpr hi).elim (fun k hk => he i k hk)
  And.intro
    (fun i hi => cong_prod_of_channels hs (fun j m hm =>
      have near := switch hi j m hm
      have square : Eq ((unitResidue i j).mul (unitResidue i j)) (unitResidue i j) :=
        natEq_cases j i (fun _ => Eq ((unitResidue i j).mul (unitResidue i j)) (unitResidue i j))
          (fun h => Eq.subst (motive := fun k =>
              Eq ((unitResidue i k).mul (unitResidue i k)) (unitResidue i k)) h.symm
            ((congrArg (unitResidue i i).mul (unitResidue_self i)).trans
              (Int.mul_one (unitResidue i i))))
          (fun ne => (congrArg (unitResidue i j).mul (unitResidue_ne ne)).trans
            ((Int.mul_zero (unitResidue i j)).trans (unitResidue_ne ne).symm))
      intCong_trans (intCong_mul near near)
        (intCong_trans (intCong_of_eq _ square) (intCong_symm near))))
    (And.intro
      (fun i j hi hj ne => cong_prod_of_channels hs (fun k m hm =>
        have product : Eq ((unitResidue i k).mul (unitResidue j k)) Int.zero :=
          natEq_cases k i (fun _ => Eq ((unitResidue i k).mul (unitResidue j k)) Int.zero)
            (fun h => (congrArg (unitResidue i k).mul
              (unitResidue_ne (fun g => ne (h.symm.trans g)))).trans (Int.mul_zero _))
            (fun h => (congrArg (fun z : Int => z.mul (unitResidue j k))
              (unitResidue_ne h)).trans (Int.zero_mul _))
        intCong_trans (intCong_mul (switch hi k m hm) (switch hj k m hm))
          (intCong_of_eq _ product)))
      (cong_prod_of_channels hs (weightedSum_solves he (fun _ => Int.one))))

end NatList

end Omega.Arithmetic
