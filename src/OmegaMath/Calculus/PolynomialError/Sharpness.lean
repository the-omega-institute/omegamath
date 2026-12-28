/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.PolynomialError.Enclosure
public import OmegaMath.Arithmetic.RatioInterval.Range

/-!
Omega original.

On a rational interval with distinct endpoints, the order-`n` Taylor error lies in `h ^ n J`
for every pair of rational points `x`, `x + h` with `h ≠ 0` exactly when `J` contains the
order-`n` divided-power derivative at every rational point of the interval.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one min max abs dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Ordered point mem_iff magnitude)

private theorem add_gap (y e : FiniteRatio) : Equivalent (y.add (e.sub y)) e :=
  equivalent_trans (rationalRingLaws.add_comm y _) (FiniteRatio.sub_add_cancel e y)

/-- Going from `y` towards `e` by the fraction `2 ^ -k` of the way stays between them. -/
private theorem partway (y e : FiniteRatio) (k : Nat) :
    Mem (y.add ((e.sub y).mul (dyadic k))) ⟨y, e⟩ :=
  let w := e.sub y
  let d := dyadic k
  have d0 : Le zero d := FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos k)
  have d1 : Le d one := FiniteRatio.dyadic_le_iff.mpr (Nat.zero_le k)
  have base := rationalRingLaws.add_zero y
  have whole : Equivalent (y.add (w.mul one)) e := equivalent_trans
    (FiniteRatio.add_congr (equivalent_refl y) (rationalRingLaws.mul_one w)) (add_gap y e)
  have none : Equivalent (y.add (w.mul zero)) y := equivalent_trans
    (FiniteRatio.add_congr (equivalent_refl y) (FiniteRatio.mul_zero w)) base
  mem_iff.mpr ((FiniteRatio.le_total zero w).elim
    (fun h => Or.inl (And.intro
      (FiniteRatio.le_congr none (equivalent_refl _) (FiniteRatio.add_le_add_left
        (FiniteRatio.mul_le_mul_of_nonneg_left h d0) y))
      (FiniteRatio.le_congr (equivalent_refl _) whole (FiniteRatio.add_le_add_left
        (FiniteRatio.mul_le_mul_of_nonneg_left h d1) y))))
    (fun h => Or.inr (And.intro
      (FiniteRatio.le_congr whole (equivalent_refl _) (FiniteRatio.add_le_add_left
        (FiniteRatio.mul_le_mul_of_nonpos_left h d1) y))
      (FiniteRatio.le_congr (equivalent_refl _) none (FiniteRatio.add_le_add_left
        (FiniteRatio.mul_le_mul_of_nonpos_left h d0) y)))))

private theorem derivativeAt_mem_of_steps (n : Nat) (p : List FiniteRatio) {I J : RatioInterval}
    {y e : FiniteRatio} (hy : Mem y I) (he : Mem e I) (ne : Not (Equivalent y e))
    (all : ∀ x h, Mem x I → Mem (x.add h) I → Not (Equivalent h zero) →
      Mem (quotient n p x h) J) : Mem (derivativeAt n p y) J :=
  let w := e.sub y
  let D := derivativeAt n p y
  let Q := fun k => quotient n p y (w.mul (dyadic k))
  let C := derivativeAt n.succ (absolute p) (magnitude I)
  have hw : Not (Equivalent w zero) := fun z => ne
    (equivalent_trans (equivalent_symm (rationalRingLaws.add_zero y))
      (equivalent_trans (FiniteRatio.add_congr (equivalent_refl y) (equivalent_symm z))
        (add_gap y e)))
  have inside (k : Nat) : Mem (y.add (w.mul (dyadic k))) I :=
    RatioInterval.mem_of_between hy he (partway y e k)
  have member (k : Nat) : Mem (Q k) J := all y (w.mul (dyadic k)) hy (inside k)
    (fun z => (FiniteRatio.mul_eq_zero_iff.mp z).elim hw
      (FiniteRatio.ne_zero_of_pos (FiniteRatio.dyadic_pos k)))
  have near (k : Nat) : Le ((Q k).sub D).abs ((w.abs.mul C).mul (dyadic k)) :=
    FiniteRatio.le_trans
      (abs_quotient_sub_derivativeAt_le n p (RatioInterval.abs_le_magnitude hy)
        (RatioInterval.abs_le_magnitude (inside k)))
      (FiniteRatio.le_of_equivalent (equivalent_trans
        (FiniteRatio.mul_congr (equivalent_trans (FiniteRatio.abs_mul w (dyadic k))
          (FiniteRatio.mul_congr (equivalent_refl _) (FiniteRatio.abs_of_nonneg
            (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos k))))) (equivalent_refl C))
        (equivalent_trans (rationalRingLaws.mul_assoc _ _ _)
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
            (FiniteRatio.mul_comm (dyadic k) C))
            (equivalent_symm (rationalRingLaws.mul_assoc _ _ _))))))
  And.intro
    (FiniteRatio.le_of_forall_dyadic (fun k => FiniteRatio.le_trans (member k).left
      (FiniteRatio.sub_le_iff_le_add.mp
        (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (near k)))))
    (FiniteRatio.le_of_forall_dyadic (fun k => FiniteRatio.le_trans
      (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
        (FiniteRatio.le_trans
          (FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm D (Q k))) (near k))))
      (FiniteRatio.add_le_add_right (member k).right _)))

/-- The enclosure of the Taylor quotients is sharp for nonzero steps: if the endpoints of `I` are
different, an interval `J` contains the Taylor quotients of order `n` of all pairs `x`, `x + h` in
`I` with `h ≠ 0` exactly when it contains the derivative of order `n` at every point of `I`. -/
theorem quotient_mem_iff_nonzero_steps (n : Nat) (p : List FiniteRatio) {I : RatioInterval}
    (J : RatioInterval) (hI : Not (Equivalent I.lower I.upper)) :
    Iff (∀ x h, Mem x I → Mem (x.add h) I → Not (Equivalent h zero) → Mem (quotient n p x h) J)
      (∀ y, Mem y I → Mem (derivativeAt n p y) J) :=
  Iff.intro
    (fun all y hy => (FiniteRatio.equivalent_or_not y I.lower).elim
      (fun low => derivativeAt_mem_of_steps n p hy (RatioInterval.mem_upper I)
        (fun high => hI (equivalent_trans (equivalent_symm low) high)) all)
      (fun off => derivativeAt_mem_of_steps n p hy (RatioInterval.mem_lower I) off all))
    (fun all _ _ hx hh _ =>
      quotient_mem n p (fun y hy => all y (RatioInterval.mem_of_between hx hh hy)))

private theorem pow_ne_zero {h : FiniteRatio} (hh : Not (Equivalent h zero)) (n : Nat) :
    Not (Equivalent (ratios.pow h n) zero) :=
  Nat.rec (motive := fun n => Not (Equivalent (ratios.pow h n) zero))
    (FiniteRatio.ne_zero_of_pos FiniteRatio.zero_lt_one)
    (fun _ ih e => (FiniteRatio.mul_eq_zero_iff.mp e).elim hh ih) n

/-- For `h ≠ 0` the error of the Taylor polynomial with terms below degree `n` lies in `h ^ n J`
exactly when the Taylor quotient lies in `J`. -/
theorem error_mem_iff_quotient_mem (n : Nat) (p : List FiniteRatio) (x : FiniteRatio)
    {h : FiniteRatio} (hh : Not (Equivalent h zero)) (J : RatioInterval) :
    Iff (Mem (error n p x h) ((point (ratios.pow h n)).mul J)) (Mem (quotient n p x h) J) :=
  let c := ratios.pow h n
  Iff.intro
    (fun m => ((RatioInterval.mul_range (point c) J (error n p x h)).mp
        ((RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul (point c) J)).mp m)).elim
      (fun _ step => step.elim (fun _ g => RatioInterval.mem_congr
        (FiniteRatio.mul_left_cancel (pow_ne_zero hh n)
          (equivalent_trans (FiniteRatio.mul_congr
              (equivalent_symm (RatioInterval.mem_point_iff.mp g.left)) (equivalent_refl _))
            (equivalent_trans (equivalent_symm g.right.right) (error_eq n p x h))))
        g.right.left)))
    (fun m => RatioInterval.mem_congr (equivalent_symm (error_eq n p x h))
      (RatioInterval.mem_mul (RatioInterval.mem_point c) m))

/-- The enclosure of the errors is sharp: if the endpoints of `I` are different, the error of the
Taylor polynomial with terms below degree `n` lies in `h ^ n J` for all pairs `x`, `x + h` in `I`
with `h ≠ 0` exactly when `J` contains the derivative of order `n` at every point of `I`. -/
theorem error_mem_iff (n : Nat) (p : List FiniteRatio) {I : RatioInterval}
    (J : RatioInterval) (hI : Not (Equivalent I.lower I.upper)) :
    Iff (∀ x h, Mem x I → Mem (x.add h) I → Not (Equivalent h zero) →
        Mem (error n p x h) ((point (ratios.pow h n)).mul J))
      (∀ y, Mem y I → Mem (derivativeAt n p y) J) :=
  Iff.intro
    (fun all => (quotient_mem_iff_nonzero_steps n p J hI).mp (fun x h hx hs hh =>
      (error_mem_iff_quotient_mem n p x hh J).mp (all x h hx hs hh)))
    (fun all x h hx hs hh => (error_mem_iff_quotient_mem n p x hh J).mpr
      ((quotient_mem_iff_nonzero_steps n p J hI).mpr all x h hx hs hh))

end Omega.RatioPolynomial
