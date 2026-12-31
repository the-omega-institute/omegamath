/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.Rat.Lemmas
public import OmegaMath.Data.Int

/-!
Omega original.

Rational feasibility and cleared-power tests for rectangular tensor bounds.
For positive x, y, z the expression tested is
  (3^((x+y+z)/x) + (3^((y+z)/z) + 4^(y/z))^(z/x))^x.
The comparisons use integer powers only. They certify the numerical part
independently of any spectral or asymptotic interpretation.
-/

noncomputable section

@[expose] public section

namespace Omega.TensorAsymptoticCertificates

/-- A common denominator for the three positive parameters. -/
structure Parameters where
  a : Nat
  b : Nat
  c : Nat
  den : Nat

namespace Parameters

/-- Numerators of the three pair sums. -/
def x (p : Parameters) := p.b.add p.c

/-- Numerator of the second pair sum. -/
def y (p : Parameters) := p.a.add p.c

/-- Numerator of the third pair sum. -/
def z (p : Parameters) := p.a.add p.b

/-- Sum of three rational parameters minus the inverse sum of their inverses. -/
def constraint (p : Parameters) : Rat :=
  let a := mkRat (Int.ofNat p.a) p.den
  let b := mkRat (Int.ofNat p.b) p.den
  let c := mkRat (Int.ofNat p.c) p.den
  ((a.add b).add c).sub (((a.inv.add b.inv).add c.inv).inv)

/-- The cleared feasibility test, with positive denominators. -/
def Feasible (p : Parameters) :=
  let t := ((p.a.mul p.b).add (p.b.mul p.c)).add (p.c.mul p.a)
  And (Nat.lt 0 p.den) (And (Nat.lt 0 p.a) (And (Nat.lt 0 p.b) (And (Nat.lt 0 p.c)
    (Nat.le (((p.a.add p.b).add p.c).mul t)
      ((p.den.mul t).add ((p.a.mul p.b).mul p.c))))))

/-- Pair sums as normalized rationals. -/
def weights (p : Parameters) : Prod Rat (Prod Rat Rat) :=
  ⟨mkRat (Int.ofNat p.x) p.den, mkRat (Int.ofNat p.y) p.den, mkRat (Int.ofNat p.z) p.den⟩

end Parameters

private theorem add {a b x y : Rat} (h : Eq a x) (k : Eq b y) :
    Eq (a.add b) (mkRat ((x.num.mul (.ofNat y.den)).add (y.num.mul (.ofNat x.den)))
      (x.den.mul y.den)) :=
  (Eq.map₂ Rat.add h k).trans (Rat.add_def' x y)

private theorem reciprocal {a x : Rat} (h : Eq a x) :
    Eq a.inv (Rat.divInt (.ofNat x.den) x.num) :=
  (congrArg Rat.inv h).trans (Rat.inv_def x)

private theorem sub {a b x y : Rat} (h : Eq a x) (k : Eq b y) :
    Eq (a.sub b) (mkRat ((x.num.mul (.ofNat y.den)).sub (y.num.mul (.ofNat x.den)))
      (x.den.mul y.den)) :=
  (Eq.map₂ Rat.sub h k).trans (Rat.sub_def' x y)

private theorem evaluate (p : Parameters) (t : Rat)
    (h : let f := fun n => mkRat (Int.ofNat n) p.den
         let plus := fun x y : Rat => mkRat
           ((x.num.mul (.ofNat y.den)).add (y.num.mul (.ofNat x.den))) (x.den.mul y.den)
         let rev := fun x : Rat => Rat.divInt (.ofNat x.den) x.num
         let x := plus (plus (f p.a) (f p.b)) (f p.c)
         let y := rev (plus (plus (rev (f p.a)) (rev (f p.b))) (rev (f p.c)))
         Eq (mkRat ((x.num.mul (.ofNat y.den)).sub (y.num.mul (.ofNat x.den)))
           (x.den.mul y.den)) t) : Eq p.constraint t :=
  let f := fun n => mkRat (Int.ofNat n) p.den
  have e (n) : Eq (f n) (f n) := rfl
  (sub (add (add (e p.a) (e p.b)) (e p.c))
    (reciprocal (add (add (reciprocal (e p.a)) (reciprocal (e p.b)))
      (reciprocal (e p.c))))).trans h

/-- The point (7/25, 21/50, 21/50). -/
def symmetric : Parameters := ⟨14, 21, 21, 50⟩

/-- Exact boundary equality and the dual linear objective with weights 5,4,4. -/
theorem boundary :
    let t := symmetric.weights
    And (Eq (mkRat (.ofNat 14) 50) (mkRat (.ofNat 7) 25))
      (And (Eq symmetric.constraint (mkRat Int.one 1))
      (And (Eq t ⟨mkRat (.ofNat 21) 25, mkRat (.ofNat 7) 10, mkRat (.ofNat 7) 10⟩)
        (Eq ((((mkRat (.ofNat 5) 1).mul t.fst).add
          ((mkRat (.ofNat 4) 1).mul t.snd.fst)).add ((mkRat (.ofNat 4) 1).mul t.snd.snd))
          (mkRat (.ofNat 49) 5)))) :=
  ⟨rfl, evaluate _ _ rfl, rfl,
    add (add (Rat.mul_def' _ _) (Rat.mul_def' _ _)) (Rat.mul_def' _ _)⟩

/-- With equal second and third weights the inner sum reduces to 9 + 4.
The lower estimates are 1872075/100000 and 847785/100000. -/
theorem symmetricPowers :
    let q := 100000
    let u := 1872075
    let v := 847785
    And (Nat.lt (Nat.pow u 3) ((Nat.pow 3 8).mul (Nat.pow q 3)))
      (And (Nat.lt (Nat.pow v 6) ((Nat.pow 13 5).mul (Nat.pow q 6)))
        (And (Nat.lt ((Nat.pow 16 25).mul (Nat.pow q 21)) (Nat.pow (Nat.add u v) 21))
          (Nat.lt ((Nat.pow 160331 25).mul (Nat.pow q 21))
            ((Nat.pow (Nat.add u v) 21).mul (Nat.pow 10000 25))))) :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl⟩

/-- An interior point close to the unequal-weight maximum. -/
def interior : Parameters := ⟨225, 332, 293, 758⟩

private theorem addFractions {a b c : Int} {m n d : Nat}
    (hm : Ne m 0) (hn : Ne n 0) (hd : Ne d 0)
    (h : Eq (((a.mul (.ofNat n)).add (b.mul (.ofNat m))).mul (.ofNat d))
      (c.mul (.ofNat (m.mul n)))) :
    Eq ((mkRat a m).add (mkRat b n)) (mkRat c d) :=
  (Rat.mkRat_add_mkRat a b hm hn).trans
    ((Rat.mkRat_eq_iff (Nat.mul_ne_zero hm hn) hd).mpr h)

private theorem invertFraction (n d : Nat) :
    Eq (mkRat (.ofNat n) d).inv (mkRat (.ofNat d) n) :=
  (congrArg Rat.inv (Rat.divInt_ofNat (.ofNat n) d).symm).trans
    ((Rat.inv_divInt (.ofNat n) (.ofNat d)).trans (Rat.divInt_ofNat (.ofNat d) n))

-- Check each fraction by cross multiplication. Hosted replay then reduces
-- integer expressions instead of normalizing the nested rational expression.
private theorem interiorConstraint :
    Eq interior.constraint (mkRat (.ofNat 90164375) 90164479) := by
  have sumLeft :
      Eq ((mkRat (.ofNat 225) 758).add (mkRat (.ofNat 332) 758))
        (mkRat (.ofNat 557) 758) :=
    addFractions (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) rfl
  have sum :
      Eq (((mkRat (.ofNat 225) 758).add (mkRat (.ofNat 332) 758)).add (mkRat (.ofNat 293) 758))
        (mkRat (.ofNat 425) 379) :=
    (congrArg (fun x : Rat => x.add (mkRat (.ofNat 293) 758)) sumLeft).trans
      (addFractions (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) rfl)
  have invSumLeft :
      Eq ((mkRat (.ofNat 758) 225).add (mkRat (.ofNat 758) 332))
        (mkRat (.ofNat 211103) 37350) :=
    addFractions (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) rfl
  have invSum :
      Eq (((mkRat (.ofNat 758) 225).add (mkRat (.ofNat 758) 332)).add (mkRat (.ofNat 758) 293))
        (mkRat (.ofNat 90164479) 10943550) :=
    (congrArg (fun x : Rat => x.add (mkRat (.ofNat 758) 293)) invSumLeft).trans
      (addFractions (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) rfl)
  have harmonic :
      Eq (((mkRat (.ofNat 225) 758).inv.add (mkRat (.ofNat 332) 758).inv).add
        (mkRat (.ofNat 293) 758).inv).inv (mkRat (.ofNat 10943550) 90164479) :=
    (congrArg Rat.inv ((Eq.map₂ Rat.add
      (Eq.map₂ Rat.add (invertFraction 225 758) (invertFraction 332 758))
      (invertFraction 293 758)).trans invSum)).trans (invertFraction 90164479 10943550)
  exact (Eq.map₂ Rat.sub sum harmonic).trans
    ((Rat.sub_eq_add_neg _ _).trans
      ((congrArg (mkRat (.ofNat 425) 379).add (Rat.neg_mkRat (.ofNat 10943550) 90164479)).trans
        (addFractions (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) (Nat.succ_ne_zero _) rfl)))

/-- The constraint is strictly below one. -/
theorem interiorFeasible :
    And interior.Feasible (And (Eq interior.constraint (mkRat (.ofNat 90164375) 90164479))
      (And (Nat.lt 90164375 90164479)
        (Eq interior.weights ⟨mkRat (.ofNat 625) 758, mkRat (.ofNat 518) 758,
          mkRat (.ofNat 557) 758⟩))) :=
  ⟨⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
     Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩,
    interiorConstraint, Nat.le_of_ble_eq_true rfl, rfl⟩

/-- Five strict comparisons for nested positive powers. At scale q,
u bounds the first term, v and w the inner terms and t the second term.
The last test bounds the full expression from below by target/q. -/
def PowerCertificate (p : Parameters) (q u v w t target : Nat) : Prop :=
  And (Nat.lt 0 q)
  (And (Nat.lt (u.pow p.x) ((Nat.pow 3 ((p.x.add p.y).add p.z)).mul (q.pow p.x)))
  (And (Nat.lt (v.pow p.z) ((Nat.pow 3 (p.y.add p.z)).mul (q.pow p.z)))
  (And (Nat.lt (w.pow p.z) ((Nat.pow 4 p.y).mul (q.pow p.z)))
  (And (Nat.lt ((t.pow p.x).mul (q.pow p.z)) (((v.add w).pow p.z).mul (q.pow p.x)))
    (Nat.lt ((target.pow p.den).mul (q.pow p.x)) (((u.add t).pow p.x).mul (q.pow p.den)))))))

set_option exponentiation.threshold 2048 in
-- The largest exponent of the five integer comparisons is 1700.
/-- The unequal-weight lower bound is strictly greater than 16.05434. -/
theorem interiorPowers : PowerCertificate interior 100000 1985042 833365 362998 913253 1605434 :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The coarser threshold 16.054 falls short after cubing. The refined
threshold clears 6918 with a strictly positive integer margin. -/
theorem cubeThreshold :
    And (Nat.lt (Nat.pow (Nat.add 3000 16054) 3) (Nat.mul 6918 (Nat.pow 1000 3)))
      (And (Nat.lt (Nat.mul 16054 100) 1605434)
        (And (Eq (Nat.pow (Nat.add 300000 1605434) 3)
          ((Nat.mul 6918 (Nat.pow 100000 3)).add 18692086286504))
          (Nat.lt (Nat.mul 6918 (Nat.pow 100000 3)) (Nat.pow (Nat.add 300000 1605434) 3)))) :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, rfl, Nat.le_of_ble_eq_true rfl⟩

/-- At scale 10^8 the symmetric input 16.67233345 gives a shifted cube
strictly between 7613.20 and 7613.21. -/
theorem symmetricTypeCube :
    let v := Nat.pow 1967233345 3
    And (Eq v 7613206882039615745879538625)
      (And (Nat.lt (Nat.mul 761320 (Nat.pow 10 22)) v)
        (Nat.lt v (Nat.mul 761321 (Nat.pow 10 22)))) :=
  ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- Adjacent grid points bracketing the shifted cube threshold 7615.96. -/
theorem symmetricTypeCubeThreshold :
    let bound := Nat.mul 761596 (Nat.pow 10 22)
    And (Nat.lt (Nat.pow 1967470449 3) bound) (Nat.lt bound (Nat.pow 1967470450 3)) :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

/-- The shifted cubes at 16.68684355 and 17.546 clear the lower
endpoint 7630.0655 and stay below the upper endpoint 8674, respectively. -/
theorem curvedTypeCubeInterval :
    And (Nat.lt (Nat.mul 76300655 (Nat.pow 10 20)) (Nat.pow 1968684355 3))
      (Nat.lt (Nat.pow 20546 3) (Nat.mul 8674 (Nat.pow 10 9))) :=
  ⟨Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl⟩

end Omega.TensorAsymptoticCertificates
