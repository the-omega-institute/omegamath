/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Enclosure
public import OmegaMath.Arithmetic.RatioInterval.Members

/-!
Omega original.

Every function with rational values at rational points that satisfies a Lipschitz condition with
constant `L` has an explicit interval extension, whose values are exactly `L` times as wide as the
inputs. Its integral between rational endpoints is therefore a computed stream. Conversely, a
monotone interval map with values at most `M` times as wide as the inputs belongs to a function
that satisfies the Lipschitz condition with constant `M`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6)
open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Mem Inside Ordered point)

/-- On the rational points of `D`, `f` satisfies `|f(x) - f(y)| ≤ L |x - y|`. -/
def Lipschitz (f : FiniteRatio → FiniteRatio) (L : FiniteRatio) (D : RatioInterval) : Prop :=
  ∀ x y, Inside (point x) D → Inside (point y) D →
    Le ((f x).sub (f y)).abs (L.mul (x.sub y).abs)

/-- For `I = [u, v]` the interval from `(f(u) + f(v) - L (v - u)) / 2` to
`(f(u) + f(v) + L (v - u)) / 2`. -/
def lipschitzValue (f : FiniteRatio → FiniteRatio) (L : FiniteRatio) (I : RatioInterval) :
    RatioInterval :=
  ⟨(((f I.lower).add (f I.upper)).sub (L.mul I.width)).half,
    (((f I.lower).add (f I.upper)).add (L.mul I.width)).half⟩

private theorem half_le_half {x y : FiniteRatio} (h : Le x y) : Le x.half y.half :=
  FiniteRatio.mul_le_mul_of_nonneg_right (FiniteRatio.natDiv_nonneg Nat.one Nat.one.succ) h

private theorem steps {f : FiniteRatio → FiniteRatio} {L : FiniteRatio} {D : RatioInterval}
    (h : Lipschitz f L D) {x y : FiniteRatio} (hx : Inside (point x) D) (hy : Inside (point y) D)
    (l : Le x y) : And (Le (f x) ((f y).add (L.mul (y.sub x))))
      (Le (f y) ((f x).add (L.mul (y.sub x)))) :=
  have flat : Equivalent (y.sub x).abs (y.sub x) :=
    FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr l)
  have flip : Equivalent (x.sub y).abs (y.sub x) :=
    equivalent_trans (FiniteRatio.abs_sub_comm x y) flat
  have use {s t e : FiniteRatio} (g : Le (s.sub t).abs (L.mul e))
      (he : Equivalent e (y.sub x)) : Le s (t.add (L.mul (y.sub x))) :=
    FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
      (FiniteRatio.le_trans g (FiniteRatio.le_of_equivalent
        (FiniteRatio.mul_congr (equivalent_refl L) he))))
  And.intro (use (h x y hx hy) flip) (use (h y x hy hx) flat)

/-- The value at `I` is exactly `L` times as wide as `I`. -/
theorem width_lipschitzValue (f : FiniteRatio → FiniteRatio) (L : FiniteRatio)
    (I : RatioInterval) : Equivalent (lipschitzValue f L I).width (L.mul I.width) :=
  let c : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
  equivalent_trans (prove rationalRing rationalRingLaws
      (.cons ((f I.lower).add (f I.upper)) (.cons (L.mul I.width) (.cons c
        (Variables.nil rationalRing))))
      (.sub (.mul (.add e0 e1) e2) (.mul (.sub e0 e1) e2)) (.add (.mul e1 e2) (.mul e1 e2)) rfl)
    (FiniteRatio.half_add_half (L.mul I.width))

/-- For a function that satisfies the Lipschitz condition smaller intervals have smaller values. -/
theorem lipschitzValue_inside {f : FiniteRatio → FiniteRatio} {L : FiniteRatio}
    {D : RatioInterval} (h : Lipschitz f L D) (I J : RatioInterval) (o : Ordered I)
    (i : Inside I J) (g : Inside J D) :
    Inside (lipschitzValue f L I) (lipschitzValue f L J) :=
  have pIl : Inside (point I.lower) D := And.intro (FiniteRatio.le_trans g.left i.left)
    (FiniteRatio.le_trans o (FiniteRatio.le_trans i.right g.right))
  have pIu : Inside (point I.upper) D := And.intro
    (FiniteRatio.le_trans g.left (FiniteRatio.le_trans i.left o))
    (FiniteRatio.le_trans i.right g.right)
  have pJl : Inside (point J.lower) D := And.intro g.left
    (FiniteRatio.le_trans i.left pIl.right)
  have pJu : Inside (point J.upper) D := And.intro
    (FiniteRatio.le_trans pIu.left i.right) g.right
  have l := steps h pJl pIl i.left
  have u := steps h pIu pJu i.right
  And.intro
    (half_le_half (FiniteRatio.le_congr (equivalent_refl _)
      (prove rationalRing rationalRingLaws
        (.cons (f I.lower) (.cons (f I.upper) (.cons L (.cons I.lower (.cons I.upper
          (.cons J.lower (.cons J.upper (Variables.nil rationalRing))))))))
        (.sub (.add (.add e0 (.mul e2 (.sub e3 e5))) (.add e1 (.mul e2 (.sub e6 e4))))
          (.mul e2 (.sub e6 e5))) (.sub (.add e0 e1) (.mul e2 (.sub e4 e3))) rfl)
      (FiniteRatio.add_le_add_right (FiniteRatio.add_le_add l.left u.right)
        (L.mul J.width).neg)))
    (half_le_half (FiniteRatio.le_congr (equivalent_refl _)
      (prove rationalRing rationalRingLaws
        (.cons (f J.lower) (.cons (f J.upper) (.cons L (.cons I.lower (.cons I.upper
          (.cons J.lower (.cons J.upper (Variables.nil rationalRing))))))))
        (.add (.add (.add e0 (.mul e2 (.sub e3 e5))) (.add e1 (.mul e2 (.sub e6 e4))))
          (.mul e2 (.sub e4 e3))) (.add (.add e0 e1) (.mul e2 (.sub e6 e5))) rfl)
      (FiniteRatio.add_le_add_right (FiniteRatio.add_le_add l.right u.left)
        (L.mul I.width))))

/-- For a function that satisfies the Lipschitz condition the value at an interval contains the
values of the function at the rational points of the interval. -/
theorem mem_lipschitzValue {f : FiniteRatio → FiniteRatio} {L : FiniteRatio} {D : RatioInterval}
    (h : Lipschitz f L D) {I : RatioInterval} (g : Inside I D) {x : FiniteRatio}
    (hx : Inside (point x) I) : Mem (f x) (lipschitzValue f L I) :=
  let c : FiniteRatio := ⟨Int.one, Nat.zero.succ⟩
  let vars : Variables FiniteRatio := .cons (f x) (.cons L (.cons x (.cons c
    (Variables.nil rationalRing))))
  have low : Equivalent (lipschitzValue f L (point x)).lower (f x) :=
    equivalent_trans (prove rationalRing rationalRingLaws vars
      (.mul (.sub (.add e0 e0) (.mul e1 (.sub e2 e2))) e3) (.add (.mul e0 e3) (.mul e0 e3)) rfl)
      (FiniteRatio.half_add_half (f x))
  have high : Equivalent (lipschitzValue f L (point x)).upper (f x) :=
    equivalent_trans (prove rationalRing rationalRingLaws vars
      (.mul (.add (.add e0 e0) (.mul e1 (.sub e2 e2))) e3) (.add (.mul e0 e3) (.mul e0 e3)) rfl)
      (FiniteRatio.half_add_half (f x))
  have at_point : RatioInterval.Same (lipschitzValue f L (point x)) (point (f x)) :=
    And.intro low high
  RatioInterval.mem_of_inside (RatioInterval.ordered_point (f x))
    (RatioInterval.inside_congr at_point (RatioInterval.same_refl _)
      (lipschitzValue_inside h (point x) I (FiniteRatio.le_refl x) hx g))
    (RatioInterval.mem_point (f x))

/-- For a function that satisfies the Lipschitz condition with constant `L ≥ 0`, the intervals from
`(f(u) + f(v) - L (v - u)) / 2` to `(f(u) + f(v) + L (v - u)) / 2` as a monotone interval map. -/
def lipschitzMap (D : RatioInterval) (f : FiniteRatio → FiniteRatio) (L : FiniteRatio)
    (hL : Le zero L) (h : Lipschitz f L D) : IntervalMap D where
  toFun := lipschitzValue f L
  ordered I o _ := FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_congr (equivalent_refl zero)
    (equivalent_symm (width_lipschitzValue f L I))
    (FiniteRatio.mul_nonneg hL (FiniteRatio.sub_nonneg_iff.mpr o)))
  inside := lipschitzValue_inside h

/-- Every function with rational values at rational points that satisfies the Lipschitz condition
with constant `L ≥ 0` on `D` has an interval extension on `D`. -/
def lipschitzExtension (D : RatioInterval) (f : FiniteRatio → FiniteRatio) (L : FiniteRatio)
    (hL : Le zero L) (h : Lipschitz f L D) : Extension D :=
  Extension.ofFactor (lipschitzMap D f L hL h) L hL
    (fun I _ _ => FiniteRatio.le_of_equivalent (width_lipschitzValue f L I))

/-- Let `f` have rational values at rational points and satisfy the Lipschitz condition with
constant `L ≥ 0` on `[a, b]`. The integral of `f` from `a` to `b` is an ordered nested sequence of
rational intervals of width at most `2 ^ -k`, and the enclosure of level `n` has width exactly `L
(b - a)² / 2 ^ n`. -/
theorem lipschitz_integral (f : FiniteRatio → FiniteRatio) {a b L : FiniteRatio} (hab : Le a b)
    (hL : Le zero L) (h : Lipschitz f L ⟨a, b⟩) :
    And (RatioInterval.Sequence.IsDyadic (integral (lipschitzExtension ⟨a, b⟩ f L hL h) a b))
      (∀ n, Equivalent (enclosure (lipschitzValue f L) a b n).width.abs
        ((L.mul ((b.sub a).mul (b.sub a))).mul (dyadic n))) :=
  And.intro (isDyadic_integral _ hab (RatioInterval.inside_refl _))
    (abs_width_enclosure_eq_factor (lipschitzMap ⟨a, b⟩ f L hL h) hab
      (RatioInterval.inside_refl _) (fun I _ _ => width_lipschitzValue f L I))

private theorem between {x y : FiniteRatio} {J : RatioInterval} (hx : Inside (point x) J)
    (hy : Inside (point y) J) : Le (x.sub y).abs J.width :=
  FiniteRatio.abs_le_iff.mpr (And.intro
    (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.neg_sub J.upper J.lower))
      (equivalent_refl _) (FiniteRatio.add_le_add hx.left (FiniteRatio.neg_le_neg hy.right)))
    (FiniteRatio.add_le_add hx.right (FiniteRatio.neg_le_neg hy.left)))

/-- If the values of a monotone interval map on `D` are at most `M` times as wide as the inputs, the
function that sends `x` to the lower endpoint of the value at `[x, x]` satisfies the Lipschitz
condition with constant `M` on `D`. -/
theorem lipschitz_of_factor {D : RatioInterval} (F : IntervalMap D) {M : FiniteRatio}
    (hM : ∀ I, Ordered I → Inside I D → Le (F.toFun I).width (M.mul I.width)) :
    Lipschitz (fun x => (F.toFun (point x)).lower) M D :=
  have up : ∀ x y, Inside (point x) D → Inside (point y) D → Le x y →
      Le ((F.toFun (point x)).lower.sub (F.toFun (point y)).lower).abs (M.mul (y.sub x)) :=
    fun x y hx hy l =>
      let I : RatioInterval := ⟨x, y⟩
      have hI : Inside I D := And.intro hx.left hy.right
      have inner (z : FiniteRatio) (hz : Inside (point z) D) (i : Inside (point z) I) :
          Inside (point (F.toFun (point z)).lower) (F.toFun I) :=
        have m := F.inside (point z) I (FiniteRatio.le_refl z) i hI
        And.intro m.left (FiniteRatio.le_trans
          (F.ordered (point z) (FiniteRatio.le_refl z) hz) m.right)
      FiniteRatio.le_trans
        (between (inner x hx (And.intro (FiniteRatio.le_refl x) l))
          (inner y hy (And.intro l (FiniteRatio.le_refl y)))) (hM I l hI)
  have size {x y : FiniteRatio} (l : Le x y) : Equivalent (y.sub x) (y.sub x).abs :=
    equivalent_symm (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr l))
  fun x y hx hy => (FiniteRatio.le_total x y).elim
    (fun l => FiniteRatio.le_congr (equivalent_refl _)
      (FiniteRatio.mul_congr (equivalent_refl M)
        (equivalent_trans (size l) (FiniteRatio.abs_sub_comm y x))) (up x y hx hy l))
    (fun l => FiniteRatio.le_congr (FiniteRatio.abs_sub_comm _ _)
      (FiniteRatio.mul_congr (equivalent_refl M) (size l)) (up y x hy hx l))

end Omega.Integral
