/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Bound
public import OmegaMath.Data.FiniteRatio.Dyadic
public import OmegaMath.Arithmetic.RatioInterval.FiniteSum

/-!
Omega original.

Equally spaced rational points, the pieces between them, and the interval sum of a map from
intervals to intervals over the pieces. The level-`n` enclosure of the integral of such a map
from `a` to `b` cuts `[a, b]` into `2 ^ n` equal pieces and adds the length of a piece times the
value of the map there.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic twoPow)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point sum)
open RatioPolynomial (ratios ratiosLaws)

/-- The point `a + i ℓ`. -/
def node (a ℓ : FiniteRatio) (i : Nat) : FiniteRatio := a.add (ratios.nsmul i ℓ)

/-- The piece from `a + i ℓ` to `a + (i + 1) ℓ`. -/
def cell (a ℓ : FiniteRatio) (i : Nat) : RatioInterval := ⟨node a ℓ i, node a ℓ i.succ⟩

/-- The sum of `ℓ F(piece)` over the first `N` pieces of length `ℓ` that start at `a`. -/
def pieces (F : RatioInterval → RatioInterval) (a ℓ : FiniteRatio) (N : Nat) : RatioInterval :=
  sum (fun i => (point ℓ).mul (F (cell a ℓ i))) N

/-- The length `(b - a) / 2 ^ n` of the pieces at level `n`. -/
def pieceLength (a b : FiniteRatio) (n : Nat) : FiniteRatio := (b.sub a).mul (dyadic n)

/-- The level-`n` enclosure of the integral of `F` from `a` to `b`: cut `[a, b]` into `2 ^ n` equal
pieces and add the length of a piece times the value of `F` there. For `b < a` the length is
negative and the pieces are reversed. -/
def enclosure (F : RatioInterval → RatioInterval) (a b : FiniteRatio) (n : Nat) : RatioInterval :=
  pieces F a (pieceLength a b n) (Nat.one.succ.pow n)

/-! ### Natural multiples -/

/-- The natural multiple `n x` is the product with the ratio `n / 1`. -/
theorem nsmul_eq (n : Nat) (x : FiniteRatio) :
    Equivalent (ratios.nsmul n x) ((natDiv n Nat.one).mul x) :=
  have one_pos : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one
  Nat.rec (motive := fun n => Equivalent (ratios.nsmul n x) ((natDiv n Nat.one).mul x))
    (equivalent_symm (FiniteRatio.zero_mul x))
    (fun n ih =>
      have next : Equivalent (natDiv n.succ Nat.one) ((natDiv n Nat.one).add one) :=
        equivalent_symm (equivalent_trans (FiniteRatio.natDiv_add n Nat.one one_pos one_pos)
          (ratiosLaws.of_eq (congrArg (fun t : Nat => natDiv t.succ Nat.one) (Nat.mul_one n))))
      equivalent_trans
        (FiniteRatio.add_congr ih (equivalent_symm (FiniteRatio.one_mul x)))
        (equivalent_symm (equivalent_trans (FiniteRatio.mul_congr next (equivalent_refl x))
          (rationalRingLaws.add_mul _ _ x)))) n

/-- A multiple by a product is a multiple of a multiple. -/
theorem mul_nsmul (m n : Nat) (x : FiniteRatio) :
    Equivalent (ratios.nsmul (m.mul n) x) (ratios.nsmul n (ratios.nsmul m x)) :=
  Nat.rec (motive := fun n =>
      Equivalent (ratios.nsmul (m.mul n) x) (ratios.nsmul n (ratios.nsmul m x)))
    (equivalent_refl zero)
    (fun n ih => equivalent_trans (ratiosLaws.add_nsmul (m.mul n) m x)
      (FiniteRatio.add_congr ih (equivalent_refl _))) n

/-- Natural multiples of a nonnegative ratio are nonnegative. -/
theorem nsmul_nonneg (n : Nat) {x : FiniteRatio} (h : Le zero x) : Le zero (ratios.nsmul n x) :=
  Nat.rec (motive := fun n => Le zero (ratios.nsmul n x)) (FiniteRatio.le_refl zero)
    (fun _ ih => FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
      (FiniteRatio.add_le_add ih h)) n

/-- `2 ^ n` times `x / 2 ^ n` is `x`. -/
theorem nsmul_twoPow (x : FiniteRatio) (n : Nat) :
    Equivalent (ratios.nsmul (Nat.one.succ.pow n) (x.mul (dyadic n))) x :=
  have unit : Equivalent ((twoPow n).mul (dyadic n)) one :=
    Eq.subst (motive := fun k => Equivalent ((twoPow n).mul (dyadic k)) one) (Nat.zero_add n)
      (equivalent_trans (FiniteRatio.twoPow_mul_dyadic n Nat.zero) FiniteRatio.dyadic_zero)
  equivalent_trans (nsmul_eq _ _)
    (equivalent_trans (ratiosLaws.mul_left_comm (twoPow n) x (dyadic n))
      (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl x) unit)
        (ratiosLaws.mul_one x)))

/-! ### Positions of the points -/

/-- The first point is `a`. -/
theorem node_zero (a ℓ : FiniteRatio) : Equivalent (node a ℓ Nat.zero) a :=
  rationalRingLaws.add_zero a

/-- Points depend only on the values of the start and of the length. -/
theorem node_congr {a a' ℓ ℓ' : FiniteRatio} (h : Equivalent a a') (g : Equivalent ℓ ℓ')
    (i : Nat) : Equivalent (node a ℓ i) (node a' ℓ' i) :=
  FiniteRatio.add_congr h (ratiosLaws.nsmul_congr i g)

/-- For a nonnegative length the points are in order. -/
theorem node_le {a ℓ : FiniteRatio} (h : Le zero ℓ) {i j : Nat} (l : Nat.le i j) :
    Le (node a ℓ i) (node a ℓ j) :=
  Nat.le.rec (motive := fun j _ => Le (node a ℓ i) (node a ℓ j)) (FiniteRatio.le_refl _)
    (fun {j} _ ih => FiniteRatio.le_trans ih
      (FiniteRatio.add_le_add_left (FiniteRatio.le_congr (rationalRingLaws.add_zero _)
        (equivalent_refl _) (FiniteRatio.add_le_add_left h (ratios.nsmul j ℓ))) a)) l

/-- Counting `m + i` steps from `a` is counting `i` steps from the point number `m`. -/
theorem node_add (a ℓ : FiniteRatio) (m i : Nat) :
    Equivalent (node a ℓ (m.add i)) (node (node a ℓ m) ℓ i) :=
  equivalent_trans (FiniteRatio.add_congr (equivalent_refl a) (ratiosLaws.add_nsmul m i ℓ))
    (equivalent_symm (rationalRingLaws.add_assoc a _ _))

/-- If a piece of length `ℓ` consists of `m` pieces of length `d`, the point number `N` of the
first kind is the point number `m N` of the second kind. -/
theorem node_mul {a ℓ d : FiniteRatio} {m : Nat} (h : Equivalent ℓ (ratios.nsmul m d))
    (N : Nat) : Equivalent (node a d (m.mul N)) (node a ℓ N) :=
  FiniteRatio.add_congr (equivalent_refl a) (equivalent_trans (mul_nsmul m N d)
    (ratiosLaws.nsmul_congr N (equivalent_symm h)))

/-- The last point at level `n` is `b`. -/
theorem node_pieceLength (a b : FiniteRatio) (n : Nat) :
    Equivalent (node a (pieceLength a b n) (Nat.one.succ.pow n)) b :=
  equivalent_trans (FiniteRatio.add_congr (equivalent_refl a) (nsmul_twoPow (b.sub a) n))
    (equivalent_trans (rationalRingLaws.add_comm a (b.sub a)) (FiniteRatio.sub_add_cancel b a))

/-- For `a ≤ b` the length of the pieces is nonnegative. -/
theorem pieceLength_nonneg {a b : FiniteRatio} (h : Le a b) (n : Nat) :
    Le zero (pieceLength a b n) :=
  FiniteRatio.mul_nonneg (FiniteRatio.sub_nonneg_iff.mpr h)
    (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos n))

/-- Every piece is cut into two at the next level. -/
theorem pieceLength_succ (a b : FiniteRatio) (n : Nat) :
    Equivalent (pieceLength a b n) (ratios.nsmul Nat.one.succ (pieceLength a b n.succ)) :=
  let x := (b.sub a).mul (dyadic n.succ)
  equivalent_symm (equivalent_trans
    (FiniteRatio.add_congr (rationalRingLaws.zero_add x) (equivalent_refl x))
    (equivalent_trans (equivalent_symm (rationalRingLaws.mul_add _ _ _))
      (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.dyadic_add_self n))))

/-! ### Positions of the pieces -/

/-- For a nonnegative length the endpoints of a piece are in order. -/
theorem ordered_cell {a ℓ : FiniteRatio} (h : Le zero ℓ) (i : Nat) : Ordered (cell a ℓ i) :=
  node_le h (Nat.le_succ i)

/-- The width of a piece is its length. -/
theorem width_cell (a ℓ : FiniteRatio) (i : Nat) : Equivalent (cell a ℓ i).width ℓ :=
  equivalent_trans (FiniteRatio.add_congr
      (equivalent_symm (rationalRingLaws.add_assoc a (ratios.nsmul i ℓ) ℓ)) (equivalent_refl _))
    (FiniteRatio.add_sub_cancel_left (node a ℓ i) ℓ)

/-- Each of the first `N` pieces lies in the whole interval that they cover. -/
theorem cell_inside {a ℓ : FiniteRatio} (h : Le zero ℓ) {N i : Nat} (l : Nat.lt i N) :
    Inside (cell a ℓ i) ⟨a, node a ℓ N⟩ :=
  And.intro (FiniteRatio.le_congr (node_zero a ℓ) (equivalent_refl _)
    (node_le h (Nat.zero_le i))) (node_le h l)

/-- For `a ≤ b` every piece at level `n` lies in `[a, b]`. -/
theorem cell_pieceLength_inside {a b : FiniteRatio} (h : Le a b) (n : Nat) {i : Nat}
    (l : Nat.lt i (Nat.one.succ.pow n)) : Inside (cell a (pieceLength a b n) i) ⟨a, b⟩ :=
  RatioInterval.inside_congr (RatioInterval.same_refl _)
    (And.intro (equivalent_refl a) (node_pieceLength a b n))
    (cell_inside (pieceLength_nonneg h n) l)

/-- The interval sums have their endpoints in order, for every map and also for a negative
length. -/
theorem ordered_pieces (F : RatioInterval → RatioInterval) (a ℓ : FiniteRatio) (N : Nat) :
    Ordered (pieces F a ℓ N) :=
  RatioInterval.ordered_sum N (fun _ _ => RatioInterval.ordered_mul _ _)

/-- The enclosures of every level have their endpoints in order. -/
theorem ordered_enclosure (F : RatioInterval → RatioInterval) (a b : FiniteRatio) (n : Nat) :
    Ordered (enclosure F a b n) := ordered_pieces F a _ _

end Omega.Integral
