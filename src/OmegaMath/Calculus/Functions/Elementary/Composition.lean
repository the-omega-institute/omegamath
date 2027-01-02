/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.PrimitiveRules
public import OmegaMath.Calculus.Integral.Stream.Clamp
public import OmegaMath.Calculus.Integral.Stream.Indefinite

/-!
Omega original.

Composition of stream extensions and the chain rule. Let `F` be a stream extension on `D` and `G`
one on `E`. Every interval value of `F` is first replaced by the interval between the points of `E`
nearest to its endpoints, so the composition is defined without any condition on `F`, with the
computed rate of `G` after `F`. If the values of `F` at the rational points lie in `E`, its value at
a rational point `x` is the value of `G` at the number `F(x)`, and it has the derivative
`G'(F(x)) F'(x)`. An interval value of `F` may still leave `E`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero)
open RatioInterval (Same Inside Ordered Overlap Mem point inside_trans inside_refl inside_of_same)
open RatioInterval.Sequence (Convergent Nested overlap_mono left_inside right_inside)

variable {D E K : RatioInterval}

/-! ### The part of an interval value inside a domain -/

/-- The interval between the points of `E` nearest to the endpoints of `J`. -/
def confineInterval (E J : RatioInterval) : RatioInterval := ⟨clamp E J.lower, clamp E J.upper⟩

/-- The new interval lies inside `E`. -/
theorem confineInterval_inside (oE : Ordered E) (J : RatioInterval) :
    Inside (confineInterval E J) E :=
  And.intro (clamp_inside oE J.lower).left (clamp_inside oE J.upper).right

/-- An ordered interval is replaced by an ordered one. -/
theorem ordered_confineInterval (E : RatioInterval) {J : RatioInterval} (o : Ordered J) :
    Ordered (confineInterval E J) := clamp_mono E o

/-- Smaller intervals are replaced by smaller ones. -/
theorem confineInterval_mono (E : RatioInterval) {I J : RatioInterval} (h : Inside I J) :
    Inside (confineInterval E I) (confineInterval E J) :=
  And.intro (clamp_mono E h.left) (clamp_mono E h.right)

/-- The new interval is at most as wide as the old one. -/
theorem width_confineInterval_le (E : RatioInterval) {J : RatioInterval} (o : Ordered J) :
    Le (confineInterval E J).width J.width := clamp_sub_le E o

/-- The new interval lies inside the old one exactly when the old one overlaps `E`, if the endpoints
of `E` are in order. -/
theorem confineInterval_inside_self_iff (oE : Ordered E) {J : RatioInterval} :
    Iff (Inside (confineInterval E J) J) (Overlap J E) :=
  Iff.intro
    (fun h =>
      have low := clamp_inside oE J.lower
      have high := clamp_inside oE J.upper
      And.intro (FiniteRatio.le_trans h.left low.right) (FiniteRatio.le_trans high.left h.right))
    (fun h => And.intro
      (FiniteRatio.le_trans (FiniteRatio.le_min (FiniteRatio.le_refl _) h.left)
        (FiniteRatio.le_max_right _ _))
      (FiniteRatio.max_le h.right (FiniteRatio.min_le_left _ _)))

/-- An ordered interval inside `E` is not changed. -/
theorem confineInterval_same {J : RatioInterval} (o : Ordered J) (h : Inside J E) :
    Same (confineInterval E J) J :=
  And.intro (clamp_of_inside (And.intro h.left (FiniteRatio.le_trans o h.right)))
    (clamp_of_inside (And.intro (FiniteRatio.le_trans h.left o) h.right))

namespace StreamExtension

/-- The values of `F` at the rational points of `K` lie in `E`: at every level they overlap `E`. -/
def StaysIn (F : StreamExtension D) (K E : RatioInterval) : Prop :=
  ∀ x, Inside (point x) K → ∀ n, Overlap (F.value x n) E

/-- If one map of `F` sends the whole interval `K` into `E`, the values of `F` on `K` lie in `E`. -/
theorem staysIn_of_level (F : StreamExtension D) (hK : Inside K D) (k : Nat)
    (h : Inside ((F.map k).toFun K) E) : F.StaysIn K E :=
  fun x hx n =>
    let M := Nat.max k n
    have inD : Inside (point x) D := inside_trans hx hK
    RatioInterval.overlap_of_inside (F.ordered_value inD M)
      (F.nested_value inD n M (Nat.le_max_right k n))
      (inside_trans (F.inside_map (Nat.le_max_left k n) (RatioInterval.ordered_point x) hx hK) h)

/-- The stream extension `F` with every value replaced by the interval between the nearest points of
`E`. It has the rate of `F`. -/
def confine (F : StreamExtension D) (E : RatioInterval) : StreamExtension D where
  map n := {
    toFun := fun I => confineInterval E ((F.map n).toFun I)
    ordered := fun I o h => ordered_confineInterval E ((F.map n).ordered I o h)
    inside := fun I J o h g => confineInterval_mono E ((F.map n).inside I J o h g) }
  nested n I o h := confineInterval_mono E (F.nested n I o h)
  precision := F.precision
  precision_pos := F.precision_pos
  stage := F.stage
  narrow ε I n hε o h l s := FiniteRatio.le_trans
    (width_confineInterval_le E ((F.map n).ordered I o h)) (F.narrow ε I n hε o h l s)

/-- If the values of `F` at the rational points of `K` lie in `E`, they overlap the replaced values
there, so both give the same numbers. -/
theorem overlap_confine (F : StreamExtension D) (hK : Inside K D) (s : F.StaysIn K E)
    {x : FiniteRatio} (hx : Inside (point x) K) :
    RatioInterval.Sequence.Overlap ((F.confine E).value x) (F.value x) :=
  overlap_clamped_self (F.ordered_value (inside_trans hx hK)) (s x hx)

/-- A primitive of `f` whose values lie in `E` stays a primitive of `f` when its interval values are
replaced by the parts inside `E`. -/
theorem Primitive.confine {f F : StreamExtension D} (h : f.Primitive F.value K) (hK : Inside K D)
    (s : F.StaysIn K E) : f.Primitive (F.confine E).value K :=
  fun x y l g =>
    have hx : Inside (point x) K := inside_trans (left_inside l) g
    have hy : Inside (point y) K := inside_trans (right_inside l) g
    have inD := inside_trans g hK
    have convergent (H : StreamExtension D) : Convergent
        (RatioInterval.Sequence.add (H.value y) (RatioInterval.Sequence.neg (H.value x))) :=
      (H.convergent_value (inside_trans hy hK)).add (H.convergent_value (inside_trans hx hK)).neg
    have right : Nested (fun n => (point (y.sub x)).mul ((f.map n).toFun ⟨x, y⟩)) := fun _ m c =>
      RatioInterval.mul_inside (RatioInterval.ordered_point _) ((f.map m).ordered _ l inD)
        (inside_refl _) (f.inside_map c l (inside_refl _) inD)
    RatioInterval.Sequence.overlap_trans_of_convergent (convergent (F.confine E)).nested
      (convergent F) right
      (RatioInterval.Sequence.overlap_add (F.overlap_confine hK s hy)
        (RatioInterval.Sequence.overlap_neg (F.overlap_confine hK s hx)))
      (h x y l g)

/-! ### Composition -/

/-- The composition of a stream extension `F` on `D` with a stream extension `G` on `E`. Every value
of `F` is first replaced by the interval between the nearest points of `E`. For the error `ε` the
rate of `G` gives the width asked of `F`, and the stage is the greater one of the two stages. -/
def compose (G : StreamExtension E) (F : StreamExtension D) (h : Ordered D → Ordered E) :
    StreamExtension D where
  map n := {
    toFun := fun I => (G.map n).toFun (confineInterval E ((F.map n).toFun I))
    ordered := fun I o i => (G.map n).ordered _
      (ordered_confineInterval E ((F.map n).ordered I o i))
      (confineInterval_inside (h (domain_ordered o i)) _)
    inside := fun I J o i j => (G.map n).inside _ _
      (ordered_confineInterval E ((F.map n).ordered I o (inside_trans i j)))
      (confineInterval_mono E ((F.map n).inside I J o i j))
      (confineInterval_inside (h (domain_ordered o (inside_trans i j))) _) }
  nested n I o i := G.inside_map (Nat.le_succ n)
    (ordered_confineInterval E ((F.map n.succ).ordered I o i))
    (confineInterval_mono E (F.nested n I o i))
    (confineInterval_inside (h (domain_ordered o i)) _)
  precision ε := F.precision (G.precision ε)
  precision_pos ε hε := F.precision_pos _ (G.precision_pos ε hε)
  stage ε := Nat.max (G.stage ε) (F.stage (G.precision ε))
  narrow ε I n hε o i l s := G.narrow ε _ n hε
    (ordered_confineInterval E ((F.map n).ordered I o i))
    (confineInterval_inside (h (domain_ordered o i)) _)
    (FiniteRatio.le_trans (width_confineInterval_le E ((F.map n).ordered I o i))
      (F.narrow _ I n (G.precision_pos ε hε) o i l (Nat.le_trans (Nat.le_max_right _ _) s)))
    (Nat.le_trans (Nat.le_max_left _ _) s)

/-- The value of the composition at a rational point is the value of `G` at the sequence of values
of `F`, each replaced by the part inside `E`. -/
theorem value_compose (G : StreamExtension E) (F : StreamExtension D) (h : Ordered D → Ordered E)
    (x : FiniteRatio) : Eq ((G.compose F h).value x) (G.along (clamped E (F.value x))) := rfl

/-- If `F` sends the rational points of `K` into `E`, the value of the composition at a rational
point `x` of `K` is the value of `G` at the number `F(x)`: it overlaps the value of `G` at every
convergent sequence inside `E` that overlaps `F(x)`. -/
theorem overlap_compose (G : StreamExtension E) (F : StreamExtension D) (h : Ordered D → Ordered E)
    (hK : Inside K D) (s : F.StaysIn K E) {x : FiniteRatio} (hx : Inside (point x) K)
    {y : Nat → RatioInterval} (cy : Convergent y) (hy : ∀ n, Inside (y n) E)
    (e : RatioInterval.Sequence.Overlap (F.value x) y) :
    RatioInterval.Sequence.Overlap ((G.compose F h).value x) (G.along y) :=
  have inD := inside_trans hx hK
  have oE : Ordered E := h (domain_ordered (RatioInterval.ordered_point x) inD)
  have c := (F.confine E).convergent_value inD
  G.overlap_along G
    (fun _ hp => RatioInterval.Sequence.overlap_self_iff.mpr (G.ordered_value hp))
    c.ordered cy.ordered (fun _ => confineInterval_inside oE _) hy
    (RatioInterval.Sequence.overlap_trans_of_convergent c.nested (F.convergent_value inD) cy.nested
      (F.overlap_confine hK s hx) e)

/-- If the first map of `F` sends `D` into `E`, the composition agrees at every level and every
ordered interval inside `D` with the composition that does not change the values of `F`. -/
theorem compose_same_comp (G : StreamExtension E) (F : StreamExtension D)
    (h : Ordered D → Ordered E) (k : Inside ((F.map Nat.zero).toFun D) E) (n : Nat)
    {I : RatioInterval} (o : Ordered I) (i : Inside I D) :
    Same (((G.compose F h).map n).toFun I) (((G.comp F k).map n).toFun I) :=
  have oJ := (F.map n).ordered I o i
  (G.map n).congr (ordered_confineInterval E oJ)
    (confineInterval_inside (h (domain_ordered o i)) _)
    (confineInterval_same oJ (inside_trans (F.inside_whole o i n) k))

/-! ### The chain rule -/

/-- The mean value property for endpoints in any order. If `G` is a primitive of `g` on `E` and `H`
is an interval inside `E` that contains the rational points `p` and `q`, then `G(p) - G(q)` overlaps
`(p - q) g(H)` at every level. -/
theorem Primitive.difference_overlap {g : StreamExtension D}
    {G : FiniteRatio → Nat → RatioInterval} (h : g.Primitive G E) (hE : Inside E D)
    {H : RatioInterval} (hH : Inside H E) {p q : FiniteRatio} (hp : Inside (point p) H)
    (hq : Inside (point q) H) (n : Nat) :
    Overlap ((G p n).add (G q n).neg) ((point (p.sub q)).mul ((g.map n).toFun H)) :=
  have rise {p q : FiniteRatio} (hp : Inside (point p) H) (hq : Inside (point q) H) (l : Le q p) :
      Overlap ((G p n).add (G q n).neg) ((point (p.sub q)).mul ((g.map n).toFun H)) :=
    have i : Inside ⟨q, p⟩ H := And.intro hq.left hp.right
    have inD := inside_trans hH hE
    overlap_mono (h q p l (inside_trans i hH) n) (inside_refl _)
      (RatioInterval.mul_inside (RatioInterval.ordered_point _)
        ((g.map n).ordered _ l (inside_trans i inD)) (inside_refl _)
        ((g.map n).inside _ _ l i inD))
  (FiniteRatio.le_total q p).elim (rise hp hq) (fun l =>
    RatioInterval.overlap_congr
      (And.intro (FiniteRatio.neg_sub (G q n).upper (G p n).lower)
        (FiniteRatio.neg_sub (G q n).lower (G p n).upper))
      (RatioInterval.same_trans (RatioInterval.same_symm (RatioInterval.neg_mul _ _))
        (RatioInterval.mul_congr (I := (point (q.sub p)).neg)
          (And.intro (FiniteRatio.neg_sub q p) (FiniteRatio.neg_sub q p))
          (RatioInterval.same_refl _)))
      (RatioInterval.overlap_neg_iff.mpr (rise hq hp l)))

/-- The chain rule. Let `G` be a primitive of `g` on `E` and `F` a primitive of `f` on `K`, and let
the values of `F` at the rational points of `K` lie in `E`. Then the composition of `F` with `G` is
a primitive on `K` of the composition of `F` with `g`, multiplied by `f`. -/
theorem Primitive.compose {g G : StreamExtension E} {f F : StreamExtension D}
    (hG : g.Primitive G.value E) (hF : f.Primitive F.value K) (hK : Inside K D)
    (s : F.StaysIn K E) (h : Ordered D → Ordered E) :
    ((g.compose F h).mul f).Primitive (G.compose F h).value K :=
  fun x y l i n =>
    let I : RatioInterval := ⟨x, y⟩
    let C := F.confine E
    let H := (C.map n).toFun I
    let d := point (y.sub x)
    have inD : Inside I D := inside_trans i hK
    have oE : Ordered E := h (domain_ordered (I := I) l inD)
    have inE (J : RatioInterval) : Inside (confineInterval E J) E := confineInterval_inside oE J
    have hx : Inside (point x) I := left_inside l
    have hy : Inside (point y) I := right_inside l
    have order {z : FiniteRatio} (hz : Inside (point z) I) : Ordered (C.value z n) :=
      C.ordered_value (inside_trans hz inD) n
    have whole {z : FiniteRatio} (hz : Inside (point z) I) : Inside (C.value z n) H :=
      (C.map n).inside (point z) I (RatioInterval.ordered_point z) hz inD
    have og : Ordered ((g.map n).toFun H) := (g.map n).ordered H ((C.map n).ordered I l inD) (inE _)
    have outer {p z : FiniteRatio} (hp : Inside (point p) (C.value z n)) :
        Inside (G.value p n) ((G.compose F h).value z n) :=
      (G.map n).inside (point p) _ (RatioInterval.ordered_point p) hp (inE _)
    (RatioInterval.exists_sub_of_overlap (order hx) (order hy)
      (hF.confine hK s x y l i n)).elim (fun p hp => hp.elim (fun q hq =>
        have hp' : Inside (point p) (C.value y n) :=
          (RatioInterval.mem_iff_of_ordered (order hy)).mp hq.left.left
        have hq' : Inside (point q) (C.value x n) :=
          (RatioInterval.mem_iff_of_ordered (order hx)).mp hq.left.right
        have step : Inside (point (p.sub q)) (d.mul ((f.map n).toFun I)) :=
          (RatioInterval.mem_iff_of_ordered (RatioInterval.ordered_mul _ _)).mp hq.right
        have arrange : Same ((d.mul ((f.map n).toFun I)).mul ((g.map n).toFun H))
            (d.mul (((g.map n).toFun H).mul ((f.map n).toFun I))) :=
          RatioInterval.same_trans (RatioInterval.mul_assoc _ _ _)
            (RatioInterval.mul_congr (RatioInterval.same_refl _) (RatioInterval.mul_comm _ _))
        overlap_mono
          (hG.difference_overlap (inside_refl E) (inE _) (inside_trans hp' (whole hy))
            (inside_trans hq' (whole hx)) n)
          (RatioInterval.inside_add (outer hp')
            (RatioInterval.inside_neg_iff.mpr (outer hq')))
          (inside_trans (RatioInterval.mul_inside (RatioInterval.ordered_point _) og step
            (inside_refl _)) (inside_of_same arrange))))

end StreamExtension

end Omega.Integral
