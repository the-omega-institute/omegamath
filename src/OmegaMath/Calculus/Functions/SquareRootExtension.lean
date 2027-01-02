/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.SquareRoot
public import OmegaMath.Calculus.Integral.Stream.Rational

/-!
Omega original.

The square root as an example that separates the two notions of extension. On an interval of
positive length it is a stream extension and no single interval extension has its values. A single
interval extension exists exactly when the interval is one point that is the square of a rational
number.
-/

noncomputable section

@[expose] public section

namespace Omega.SquareRoot

open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_trans)
open RatioInterval (Inside Ordered point inside_trans)
open Integral (Extension StreamExtension)

variable {D : RatioInterval} (h : Le zero D.lower)

/-- On an interval of positive length no interval extension has the values of the square root at the
rational points. -/
theorem sqrt_not_extension (p : Lt D.lower D.upper) :
    Not (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
      RatioInterval.Sequence.Overlap ((sqrt D h).value x)
        ((StreamExtension.ofExtension G).value x))) :=
  StreamExtension.square_root_not_extension p (sqrt D h) (fun x i n =>
    RatioInterval.overlap_symm (RatioInterval.overlap_of_inside (RatioInterval.ordered_point x)
      (RatioInterval.inside_refl _) (inside_sqrt_mul_self h (RatioInterval.ordered_point x) i n)))

/-- On an ordered interval of nonnegative numbers an interval extension has the values of the square
root at the rational points exactly when the interval is a single point and this point is the square
of a rational number. -/
theorem sqrt_extension_iff (o : Ordered D) :
    Iff (Exists (fun G : Extension D => ∀ x, Inside (point x) D →
        RatioInterval.Sequence.Overlap ((sqrt D h).value x)
          ((StreamExtension.ofExtension G).value x)))
      (And (Equivalent D.lower D.upper)
        (Exists (fun r : FiniteRatio => Equivalent (r.mul r) D.lower))) :=
  let S := sqrt D h
  Iff.intro
    (fun e =>
      have single : Equivalent D.lower D.upper := (FiniteRatio.lt_or_le D.lower D.upper).elim
        (fun p => False.elim (sqrt_not_extension h p e)) (fun l => FiniteRatio.le_antisymm o l)
      have inD : Inside (point D.lower) D := And.intro (FiniteRatio.le_refl _) o
      And.intro single ((S.exists_extension_iff.mp e).elim (fun f hf =>
        Exists.intro (f D.lower) (Integral.eq_of_inside_convergent
          ((S.mul S).convergent_value inD)
          (fun n => inside_trans
            (RatioInterval.inside_of_same (RatioInterval.same_symm
              (Integral.point_mul_point _ _)))
            (RatioInterval.mul_inside (RatioInterval.ordered_point _)
              (RatioInterval.ordered_point _) (hf _ inD n) (hf _ inD n)))
          (fun n => inside_sqrt_mul_self h (RatioInterval.ordered_point _) inD n)))))
    (fun e => e.right.elim (fun r hr => S.exists_extension_iff.mpr (Exists.intro (fun _ => r.abs)
      (fun x hx n =>
        have same : Equivalent (r.mul r) x := equivalent_trans hr (FiniteRatio.le_antisymm hx.left
          (FiniteRatio.le_trans hx.right (FiniteRatio.ge_of_equivalent e.left)))
        have hs : Inside (point (r.mul r)) D := inside_trans
          (RatioInterval.inside_of_same (RatioInterval.Sequence.point_congr same)) hx
        have m := (RatioInterval.mem_iff_of_ordered (S.ordered_value hs n)).mp
          (abs_mem_sqrt_mul_self h hs n)
        inside_trans m (RatioInterval.inside_of_same (S.value_congr hs same n))))))

end Omega.SquareRoot
