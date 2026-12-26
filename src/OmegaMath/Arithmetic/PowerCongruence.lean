/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Arithmetic.IntCongruence

/-!
Omega original.

Congruences between two fixed powers of every integer. A modulus passes exactly when a
finite check of its residues passes, and coprime moduli can be checked separately. For the
exponents thirteen and one, the moduli that pass are the divisors of 2 * 3 * 5 * 7 * 13 = 2730.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

open Omega

/-- The modulus `m` divides `n ^ a - n ^ b` for every integer `n`. -/
def PowerCongruence (m a b : Nat) : Prop :=
  ∀ n : Int, IntDvd (Int.ofNat m) ((intPow n a).sub (intPow n b))

/-- For a positive modulus, two powers of every integer agree exactly when they leave the
same remainder at every natural number below the modulus. -/
theorem powerCongruence_iff_remainders (m a b : Nat) (hm : Nat.lt Nat.zero m) :
    Iff (PowerCongruence m a b) (∀ r, Nat.lt r m →
      Eq (divMod (Nat.pow r a) m).remainder (divMod (Nat.pow r b) m).remainder) :=
  Iff.intro
    (fun h r _ => (intDvd_sub_iff_remainder_eq (Nat.pow r a) (Nat.pow r b) m hm).mp
      (Eq.subst (motive := IntDvd (Int.ofNat m))
        (Eq.map₂ Int.sub (intPow_ofNat r a) (intPow_ofNat r b)) (h (Int.ofNat r))))
    (fun h n =>
      let r := intResidue n m
      have near := intCong_intResidue n hm
      have middle : IntCong (Int.ofNat m) (intPow (Int.ofNat r) a) (intPow (Int.ofNat r) b) :=
        Eq.subst (motive := IntDvd (Int.ofNat m))
          (Eq.map₂ Int.sub (intPow_ofNat r a) (intPow_ofNat r b)).symm
          ((intDvd_sub_iff_remainder_eq (Nat.pow r a) (Nat.pow r b) m hm).mpr
            (h r (intResidue_lt n hm)))
      intCong_trans (intCong_pow near a)
        (intCong_trans middle (intCong_symm (intCong_pow near b))))

/-! ## The finite check -/

/-- Compare the two power remainders at every natural number below `bound`. -/
def powerCheckBelow (m a b bound : Nat) : Bool :=
  Nat.rec Bool.true (fun r passed =>
    Bool.rec Bool.false passed (natEq (powRemainder m r a) (powRemainder m r b))) bound

/-- Compare the two power remainders at every residue of the modulus. -/
def powerCheck (m a b : Nat) : Bool := powerCheckBelow m a b m

private theorem false_ne_true (h : Eq Bool.false Bool.true) : False :=
  Eq.subst (motive := fun t => Bool.rec (motive := fun _ => Prop) True False t) h True.intro

private theorem powerCheckBelow_iff (m a b bound : Nat) :
    Iff (Eq (powerCheckBelow m a b bound) Bool.true)
      (∀ r, Nat.lt r bound → Eq (powRemainder m r a) (powRemainder m r b)) :=
  Nat.rec (motive := fun bound => Iff (Eq (powerCheckBelow m a b bound) Bool.true)
      (∀ r, Nat.lt r bound → Eq (powRemainder m r a) (powRemainder m r b)))
    (Iff.intro (fun _ r h => False.elim (Nat.not_succ_le_zero r h)) (fun _ => rfl))
    (fun n ih => natEq_cases (powRemainder m n a) (powRemainder m n b)
      (fun t => Iff (Eq (Bool.rec Bool.false (powerCheckBelow m a b n) t) Bool.true)
        (∀ r, Nat.lt r n.succ → Eq (powRemainder m r a) (powRemainder m r b)))
      (fun same => Iff.intro
        (fun h r hr => (le_or_lt n r).elim
          (fun hn => Eq.subst (motive := fun r => Eq (powRemainder m r a) (powRemainder m r b))
            (Nat.le_antisymm hn (Nat.le_of_succ_le_succ hr)) same)
          (fun hn => ih.mp h r hn))
        (fun h => ih.mpr (fun r hr => h r (Nat.le.step hr))))
      (fun different => Iff.intro (fun h => False.elim (false_ne_true h))
        (fun h => False.elim (different (h n (Nat.le_refl n.succ)))))) bound

/-- For a positive modulus, two powers of every integer agree exactly when the finite
residue check succeeds. -/
theorem powerCongruence_iff_check (m a b : Nat) (hm : Nat.lt Nat.zero m) :
    Iff (PowerCongruence m a b) (Eq (powerCheck m a b) Bool.true) :=
  have criterion := powerCongruence_iff_remainders m a b hm
  have check := powerCheckBelow_iff m a b m
  Iff.intro
    (fun h => check.mpr (fun r hr => (powRemainder_eq m r a hm).trans
      ((criterion.mp h r hr).trans (powRemainder_eq m r b hm).symm)))
    (fun h => criterion.mpr (fun r hr => (powRemainder_eq m r a hm).symm.trans
      ((check.mp h r hr).trans (powRemainder_eq m r b hm))))

/-- The modulus must be positive in the residue check: modulus zero has no residues to
compare, while the first and the zeroth power of zero differ. -/
theorem powerCheck_zero_modulus :
    And (Eq (powerCheck Nat.zero Nat.one Nat.zero) Bool.true)
      (Not (PowerCongruence Nat.zero Nat.one Nat.zero)) :=
  And.intro rfl (fun h => (h Int.zero).elim (fun k hk =>
    Int.negSucc_ne_zero Nat.zero (hk.trans (Int.zero_mul k))))

/-! ## Divisors and coprime products of moduli -/

/-- Every divisor of a modulus that works also works. -/
theorem powerCongruence_of_dvd {d m a b : Nat} (hd : Dvd d m) (h : PowerCongruence m a b) :
    PowerCongruence d a b :=
  fun n => hd.elim (fun k hk =>
    intDvd_trans (Exists.intro (Int.ofNat k) (congrArg Int.ofNat hk)) (h n))

/-- A product of coprime moduli works exactly when both factors work. -/
theorem powerCongruence_mul_iff {m k : Nat} (hg : Eq (gcd m k) Nat.one) (a b : Nat) :
    Iff (PowerCongruence (m.mul k) a b)
      (And (PowerCongruence m a b) (PowerCongruence k a b)) :=
  Iff.intro
    (fun h => And.intro (powerCongruence_of_dvd (Exists.intro k rfl) h)
      (powerCongruence_of_dvd (Exists.intro m (Nat.mul_comm m k)) h))
    (fun h n => intDvd_mul_of_coprime hg (h.left n) (h.right n))

/-! ## The exponent thirteen -/

namespace PowerThirteen

def two : Nat := Nat.one.succ
def three : Nat := two.succ
def five : Nat := three.succ.succ
def seven : Nat := five.succ.succ
def thirteen : Nat := seven.succ.succ.succ.succ.succ.succ

/-- The number 2730, kept as the product 2 * 3 * 5 * 7 * 13. -/
def modulus : Nat := (((two.mul three).mul five).mul seven).mul thirteen

private theorem square_succ (x : Nat) :
    Eq (x.succ.mul x.succ) ((x.mul x.succ.succ).add Nat.one) :=
  (Nat.succ_mul x x.succ).trans ((Nat.add_succ (x.mul x.succ) x).trans
    (congrArg Nat.succ (Nat.mul_succ x x.succ).symm))

private theorem pow_thirteen_expand {b x : Nat} (h : Eq (Nat.pow b seven.pred) x.succ) :
    Eq (Nat.pow b thirteen) (((x.mul x.succ.succ).mul b).add b) :=
  have twelfth : Eq (Nat.pow b thirteen.pred) ((x.mul x.succ.succ).add Nat.one) :=
    (Nat.pow_add b seven.pred seven.pred).trans
      ((congrArg (fun t : Nat => t.mul t) h).trans (square_succ x))
  (Nat.pow_succ (n := b) (m := thirteen.pred)).trans
    ((congrArg (fun t : Nat => t.mul b) twelfth).trans
      ((Nat.add_mul (x.mul x.succ.succ) Nat.one b).trans
        (congrArg (Nat.add ((x.mul x.succ.succ).mul b)) (Nat.one_mul b))))

private def n14 : Nat := two.mul seven
private def n15 : Nat := three.mul five
private def n42 : Nat := (two.mul three).mul seven
private def n63 : Nat := (three.mul three).mul seven
private def n65 : Nat := five.mul thirteen
private def n182 : Nat := n14.mul thirteen
private def n146 : Nat := (n15.mul (five.add five)).pred.pred.pred.pred
private def n728 : Nat := two.succ.succ.mul n182
private def n195 : Nat := n15.mul thirteen
private def n584 : Nat := two.succ.succ.mul n146

private theorem modulus_eq_42_mul_65 : Eq modulus (n42.mul n65) :=
  (congrArg (fun t : Nat => t.mul thirteen)
    (Nat.mul_right_comm (two.mul three) five seven)).trans (Nat.mul_assoc n42 five thirteen)

private theorem modulus_eq_182_mul_15 : Eq modulus (n182.mul n15) :=
  have reorder : Eq (((two.mul three).mul five).mul seven) (n14.mul n15) := rfl
  (congrArg (fun t : Nat => t.mul thirteen) reorder).trans (Nat.mul_right_comm n14 n15 thirteen)

/-- The difference between the thirteenth and the first power of two is three times 2730. -/
private theorem two_pow_thirteen : Eq (Nat.pow two thirteen) ((three.mul modulus).add two) :=
  have small : Eq (n63.mul two) (three.mul n42) := rfl
  have factor : Eq ((n63.mul n65).mul two) (three.mul modulus) :=
    (Nat.mul_right_comm n63 n65 two).trans ((congrArg (fun t : Nat => t.mul n65) small).trans
      ((Nat.mul_assoc three n42 n65).trans (congrArg three.mul modulus_eq_42_mul_65.symm)))
  have sixth : Eq (Nat.pow two seven.pred) n63.succ := rfl
  (pow_thirteen_expand sixth).trans (congrArg (fun t : Nat => t.add two) factor)

private theorem mul_mul_mul_comm (a b c d : Nat) :
    Eq ((a.mul b).mul (c.mul d)) ((a.mul c).mul (b.mul d)) :=
  (Nat.mul_assoc (a.mul b) c d).symm.trans
    ((congrArg (fun t : Nat => t.mul d) (Nat.mul_right_comm a b c)).trans
      (Nat.mul_assoc (a.mul c) b d))

/-- The difference between the thirteenth and the first power of three is 584 times 2730. -/
private theorem three_pow_thirteen :
    Eq (Nat.pow three thirteen) ((n584.mul modulus).add three) :=
  have sixth : Eq (Nat.pow three seven.pred) n728.succ := rfl
  have next : Eq n728.succ.succ (n146.mul five) := rfl
  have swap : Eq (n728.mul n728.succ.succ) (n584.mul (n182.mul five)) :=
    (congrArg n728.mul next).trans (mul_mul_mul_comm two.succ.succ n182 n146 five)
  have factor : Eq ((n728.mul n728.succ.succ).mul three) (n584.mul modulus) :=
    (congrArg (fun t : Nat => t.mul three) swap).trans
      ((Nat.mul_assoc n584 (n182.mul five) three).trans (congrArg n584.mul
        ((Nat.mul_assoc n182 five three).trans modulus_eq_182_mul_15.symm)))
  (pow_thirteen_expand sixth).trans (congrArg (fun t : Nat => t.add three) factor)

private theorem modulus_pos : Nat.lt Nat.zero modulus :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  mul_pos (mul_pos (mul_pos (mul_pos (pos _) (pos _)) (pos _)) (pos _)) (pos _)

set_option maxRecDepth 4000 in
private theorem modulus_works : PowerCongruence modulus thirteen Nat.one :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  have works2 := (powerCongruence_iff_check two thirteen Nat.one (pos _)).mpr rfl
  have works3 := (powerCongruence_iff_check three thirteen Nat.one (pos _)).mpr rfl
  have works5 := (powerCongruence_iff_check five thirteen Nat.one (pos _)).mpr rfl
  have works7 := (powerCongruence_iff_check seven thirteen Nat.one (pos _)).mpr rfl
  have works13 := (powerCongruence_iff_check thirteen thirteen Nat.one (pos _)).mpr rfl
  have works6 := (powerCongruence_mul_iff (m := two) (k := three) rfl thirteen Nat.one).mpr
    (And.intro works2 works3)
  have works30 := (powerCongruence_mul_iff (m := two.mul three) (k := five) rfl
    thirteen Nat.one).mpr (And.intro works6 works5)
  have works210 := (powerCongruence_mul_iff (m := (two.mul three).mul five) (k := seven) rfl
    thirteen Nat.one).mpr (And.intro works30 works7)
  (powerCongruence_mul_iff (m := ((two.mul three).mul five).mul seven) (k := thirteen) rfl
    thirteen Nat.one).mpr (And.intro works210 works13)

/-- For every integer `n`, the number 2730 divides `n ^ 13 - n`. -/
theorem pow_thirteen_congr (n : Int) :
    IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub n) :=
  Eq.subst (motive := fun t => IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub t))
    (intPow_one n) (modulus_works n)

/-- Coprimality is needed to multiply moduli: two divides `n ^ 13 - n` for every integer `n`,
but four does not. -/
theorem four_not_pow_thirteen_congr :
    And (PowerCongruence two thirteen Nat.one)
      (Not (PowerCongruence (two.mul two) thirteen Nat.one)) :=
  have pos (n : Nat) : Nat.lt Nat.zero n.succ := Nat.succ_le_succ (Nat.zero_le n)
  And.intro ((powerCongruence_iff_check two thirteen Nat.one (pos _)).mpr rfl)
    (fun h => false_ne_true
      ((powerCongruence_iff_check (two.mul two) thirteen Nat.one (pos _)).mp h))

private theorem dvd_of_value {g b z : Nat} (e : Eq (Nat.pow b thirteen) (z.add b))
    (h : IntDvd (Int.ofNat g) ((intPow (Int.ofNat b) thirteen).sub (Int.ofNat b))) : Dvd g z :=
  (intDvd_ofNat_ofNat_iff _ _).mp (Eq.subst (motive := IntDvd (Int.ofNat g))
    ((congrArg (fun t : Int => t.sub (Int.ofNat b))
      ((intPow_ofNat b thirteen).trans (congrArg Int.ofNat e))).trans
        (Int.add_sub_cancel (Int.ofNat z) (Int.ofNat b))) h)

/-- A natural number that divides both `2 ^ 13 - 2` and `3 ^ 13 - 3` divides 2730. -/
theorem dvd_modulus_of_two_values {g : Nat}
    (h2 : IntDvd (Int.ofNat g)
      ((intPow (Int.ofNat two) thirteen).sub (Int.ofNat two)))
    (h3 : IntDvd (Int.ofNat g)
      ((intPow (Int.ofNat three) thirteen).sub (Int.ofNat three))) : Dvd g modulus :=
  (dvd_of_value two_pow_thirteen h2).elim (fun s hs =>
    (dvd_of_value three_pow_thirteen h3).elim (fun t ht =>
      have unit : Eq (n195.mul three) (n584.add Nat.one) := rfl
      have large : Eq (n195.mul (three.mul modulus)) ((n584.mul modulus).add modulus) :=
        (Nat.mul_assoc n195 three modulus).symm.trans
          ((congrArg (fun t : Nat => t.mul modulus) unit).trans
            ((Nat.add_mul n584 Nat.one modulus).trans
              (congrArg (Nat.add (n584.mul modulus)) (Nat.one_mul modulus))))
      have base : IntDvd (Int.ofNat g) (Int.ofNat (three.mul modulus)) :=
        Exists.intro (Int.ofNat s) (congrArg Int.ofNat hs)
      have first : IntDvd (Int.ofNat g) (Int.ofNat ((n584.mul modulus).add modulus)) :=
        Eq.subst (motive := fun z => IntDvd (Int.ofNat g) (Int.ofNat z)) large
          (intDvd_mul_left (x := Int.ofNat (three.mul modulus)) base (Int.ofNat n195))
      have second : IntDvd (Int.ofNat g) (Int.ofNat (n584.mul modulus)) :=
        Exists.intro (Int.ofNat t) (congrArg Int.ofNat ht)
      have order : Eq ((n584.mul modulus).add modulus) (modulus.add (n584.mul modulus)) :=
        Nat.add_comm _ _
      (intDvd_ofNat_ofNat_iff _ _).mp (Eq.subst (motive := IntDvd (Int.ofNat g))
        ((congrArg (fun z : Nat => (Int.ofNat z).sub (Int.ofNat (n584.mul modulus))) order).trans
          (Int.add_sub_cancel (Int.ofNat modulus) (Int.ofNat (n584.mul modulus))))
        (intDvd_sub first second))))

/-- A natural number divides `n ^ 13 - n` for every integer `n` exactly when it divides 2730. -/
theorem pow_thirteen_modulus_iff (g : Nat) :
    Iff (∀ n : Int, IntDvd (Int.ofNat g) ((intPow n thirteen).sub n)) (Dvd g modulus) :=
  Iff.intro (fun h => dvd_modulus_of_two_values (h (Int.ofNat two)) (h (Int.ofNat three)))
    (fun hd n => hd.elim (fun k hk =>
      intDvd_trans (Exists.intro (Int.ofNat k) (congrArg Int.ofNat hk)) (pow_thirteen_congr n)))

/-- The number 2730 is the largest natural number dividing `n ^ 13 - n` for every integer `n`. -/
theorem pow_thirteen_modulus_max :
    And (∀ n : Int, IntDvd (Int.ofNat modulus) ((intPow n thirteen).sub n))
      (∀ g : Nat, (∀ n : Int, IntDvd (Int.ofNat g) ((intPow n thirteen).sub n)) →
        Nat.le g modulus) :=
  And.intro pow_thirteen_congr
    (fun g h => le_of_dvd_of_pos ((pow_thirteen_modulus_iff g).mp h) modulus_pos)

end PowerThirteen
end Omega.Arithmetic
