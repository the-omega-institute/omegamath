/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Enclosure

/-!
Omega original.

Additivity of the integral at a rational cut point `c` between `a` and `b`. The pieces of `[a, b]`
and those of `[a, c]` and `[c, b]` at one level have different lengths, but since the endpoints are
rational they have a common refinement into equal parts. The interval sum over these parts lies
inside both enclosures, which therefore overlap. No rate is needed.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open FiniteRatio (Le Lt Equivalent zero one natDiv dyadic)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered Overlap point)
open RatioInterval (inside_trans inside_of_same same_symm same_trans same_refl)
open RatioInterval.Sequence (IsDyadic Nested sample shift)
open RatioPolynomial (ratios ratiosLaws)

variable {D : RatioInterval}

/-! ### A common part of two lengths -/

private theorem eq_natDiv {x : FiniteRatio} (h : Le zero x) :
    Exists (fun n : Nat => Equivalent x (natDiv n x.denPred.succ)) :=
  (Int.nonneg_def.mp (FiniteRatio.zero_le_iff_num_nonneg.mp h)).elim (fun n e =>
    Exists.intro n (Eq.subst (motive := fun t =>
      Equivalent ⟨t, x.denPred⟩ (natDiv n x.denPred.succ)) e.symm
        (equivalent_refl (natDiv n x.denPred.succ))))

/-- The ratio `n / d` is the multiple by `n e` of `1 / (d e)`. -/
private theorem natDiv_eq_nsmul (n : Nat) {d e : Nat} (hd : Nat.lt Nat.zero d)
    (he : Nat.lt Nat.zero e) :
    Equivalent (natDiv n d) (ratios.nsmul (n.mul e) (natDiv Nat.one (d.mul e))) :=
  have pos : Nat.lt Nat.zero (d.mul e) := Arithmetic.mul_pos hd he
  have one_pos : Nat.lt Nat.zero Nat.one := Nat.zero_lt_one
  equivalent_symm (equivalent_trans (nsmul_eq _ _)
    (equivalent_trans (FiniteRatio.natDiv_mul (n.mul e) Nat.one one_pos pos)
      ((FiniteRatio.natDiv_equivalent_iff (Arithmetic.mul_pos one_pos pos) hd).mpr
        ((congrArg (fun t : Nat => t.mul d) (Nat.mul_one (n.mul e))).trans
          ((Nat.mul_assoc n e d).trans (congrArg n.mul
            ((Nat.mul_comm e d).trans (Nat.one_mul (d.mul e)).symm)))))))

/-- Two nonnegative ratios are natural multiples of a common nonnegative ratio. -/
theorem common_part {x y : FiniteRatio} (hx : Le zero x) (hy : Le zero y) :
    Exists (fun u : FiniteRatio => And (Le zero u) (Exists (fun p : Nat => Exists (fun q : Nat =>
      And (Equivalent x (ratios.nsmul p u)) (Equivalent y (ratios.nsmul q u)))))) :=
  (eq_natDiv hx).elim (fun m em => (eq_natDiv hy).elim (fun n en =>
    let d := x.denPred.succ
    let e := y.denPred.succ
    have hd : Nat.lt Nat.zero d := Nat.zero_lt_succ _
    have he : Nat.lt Nat.zero e := Nat.zero_lt_succ _
    Exists.intro (natDiv Nat.one (d.mul e)) (And.intro (FiniteRatio.natDiv_nonneg _ _)
      (Exists.intro (m.mul e) (Exists.intro (n.mul d) (And.intro
        (equivalent_trans em (natDiv_eq_nsmul m hd he))
        (equivalent_trans en (Eq.subst (motive := fun t : Nat =>
            Equivalent (natDiv n e) (ratios.nsmul (n.mul d) (natDiv Nat.one t)))
          (Nat.mul_comm e d) (natDiv_eq_nsmul n he hd)))))))))

/-! ### The common refinement -/

private theorem pieceLength_multiple {a b u : FiniteRatio} {m : Nat}
    (h : Equivalent (b.sub a) (ratios.nsmul m u)) (n : Nat) :
    Equivalent (pieceLength a b n) (ratios.nsmul m (u.mul (dyadic n))) :=
  equivalent_trans (FiniteRatio.mul_congr h (equivalent_refl _))
    (equivalent_trans (FiniteRatio.mul_comm _ _)
      (equivalent_symm (equivalent_trans
        (ratiosLaws.nsmul_congr m (FiniteRatio.mul_comm u (dyadic n)))
        (CoeffList.nsmul_mul_right ratiosLaws m (dyadic n) u))))

private theorem parts_inside (F : IntervalMap D) {a b u : FiniteRatio} {m : Nat} (hab : Le a b)
    (hD : Inside ⟨a, b⟩ D) (hu : Le zero u) (h : Equivalent (b.sub a) (ratios.nsmul m u))
    (n : Nat) :
    Inside (pieces F.toFun a (u.mul (dyadic n)) (m.mul (Nat.one.succ.pow n)))
      (enclosure F.toFun a b n) :=
  pieces_refine F (FiniteRatio.mul_nonneg hu (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos n)))
    (pieceLength_multiple h n) _
    (fun _ l => inside_trans (cell_pieceLength_inside hab n l) hD)

private theorem parts_end {a b u : FiniteRatio} {m : Nat}
    (h : Equivalent (b.sub a) (ratios.nsmul m u)) (n : Nat) :
    Equivalent (node a (u.mul (dyadic n)) (m.mul (Nat.one.succ.pow n))) b :=
  equivalent_trans (node_mul (pieceLength_multiple h n) _) (node_pieceLength a b n)

private theorem parts_cell {a b u : FiniteRatio} {m : Nat} (hD : Inside ⟨a, b⟩ D)
    (hu : Le zero u) (h : Equivalent (b.sub a) (ratios.nsmul m u)) (n : Nat) {i : Nat}
    (l : Nat.lt i (m.mul (Nat.one.succ.pow n))) : Inside (cell a (u.mul (dyadic n)) i) D :=
  inside_trans (RatioInterval.inside_congr (same_refl _)
    (And.intro (equivalent_refl a) (parts_end h n))
    (cell_inside (FiniteRatio.mul_nonneg hu (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos n)))
      l)) hD

/-- At one level the enclosure over `[a, b]` and the sum of the enclosures over `[a, c]` and `[c,
b]` contain a common ordered interval. -/
private theorem common_refinement (F : IntervalMap D) {a c b : FiniteRatio} (hac : Le a c)
    (hcb : Le c b) (hD : Inside ⟨a, b⟩ D) (n : Nat) :
    Exists (fun K => And (Ordered K) (And (Inside K (enclosure F.toFun a b n))
      (Inside K ((enclosure F.toFun a c n).add (enclosure F.toFun c b n))))) :=
  (common_part (FiniteRatio.sub_nonneg_iff.mpr hac) (FiniteRatio.sub_nonneg_iff.mpr hcb)).elim
    (fun u hu => hu.right.elim (fun p hp => hp.elim (fun q hq =>
      let w := Nat.one.succ.pow n
      let v := u.mul (dyadic n)
      have hv : Le zero v :=
        FiniteRatio.mul_nonneg hu.left (FiniteRatio.le_of_lt (FiniteRatio.dyadic_pos n))
      have leftD : Inside ⟨a, c⟩ D := And.intro hD.left (FiniteRatio.le_trans hcb hD.right)
      have rightD : Inside ⟨c, b⟩ D := And.intro (FiniteRatio.le_trans hD.left hac) hD.right
      have whole : Equivalent (b.sub a) (ratios.nsmul (p.add q) u) :=
        equivalent_trans (equivalent_symm (FiniteRatio.sub_add_sub_cancel b c a))
          (equivalent_trans (rationalRingLaws.add_comm _ _)
            (equivalent_trans (FiniteRatio.add_congr hq.left hq.right)
              (equivalent_symm (ratiosLaws.add_nsmul p q u))))
      have count : Eq ((p.add q).mul w) ((p.mul w).add (q.mul w)) := Nat.add_mul p q w
      have inD : ∀ i, Nat.lt i ((p.mul w).add (q.mul w)) → Inside (cell a v i) D := fun i l =>
        parts_cell hD hu.left whole n (Eq.subst (motive := fun t : Nat => Nat.lt i t) count.symm l)
      have right : Same (pieces F.toFun (node a v (p.mul w)) v (q.mul w))
          (pieces F.toFun c v (q.mul w)) :=
        same_symm (pieces_congr F (equivalent_symm (parts_end hq.left n)) (equivalent_refl v) hv _
          (fun _ l => parts_cell rightD hu.left hq.right n l))
      Exists.intro (pieces F.toFun a v ((p.mul w).add (q.mul w)))
        (And.intro (ordered_pieces F.toFun a v _) (And.intro
          (Eq.subst (motive := fun t => Inside (pieces F.toFun a v t) (enclosure F.toFun a b n))
            count (parts_inside F (FiniteRatio.le_trans hac hcb) hD hu.left whole n))
          (inside_trans (inside_of_same (same_trans
              (pieces_append F hv (p.mul w) (q.mul w) inD)
              (RatioInterval.add_congr (same_refl _) right)))
            (RatioInterval.inside_add (parts_inside F hac leftD hu.left hq.left n)
              (parts_inside F hcb rightD hu.left hq.right n))))))))

/-! ### Additivity -/

/-- For rational `a ≤ c ≤ b` every enclosure of the integral from `a` to `b` overlaps the sum of
every enclosure of the integral from `a` to `c` and every enclosure of that from `c` to `b`. -/
theorem overlap_enclosure_cut (F : IntervalMap D) {a c b : FiniteRatio} (hac : Le a c)
    (hcb : Le c b) (hD : Inside ⟨a, b⟩ D) (n m k : Nat) :
    Overlap (enclosure F.toFun a b n)
      ((enclosure F.toFun a c m).add (enclosure F.toFun c b k)) :=
  let N := Nat.max n (Nat.max m k)
  have hm : Nat.le m N := Nat.le_trans (Nat.le_max_left m k) (Nat.le_max_right n _)
  have hk : Nat.le k N := Nat.le_trans (Nat.le_max_right m k) (Nat.le_max_right n _)
  have leftD : Inside ⟨a, c⟩ D := And.intro hD.left (FiniteRatio.le_trans hcb hD.right)
  have rightD : Inside ⟨c, b⟩ D := And.intro (FiniteRatio.le_trans hD.left hac) hD.right
  (common_refinement F hac hcb hD N).elim (fun _ hK =>
    RatioInterval.overlap_of_inside hK.left
      (inside_trans hK.right.left (nested_enclosure F (FiniteRatio.le_trans hac hcb) hD n N
        (Nat.le_max_left n _)))
      (inside_trans hK.right.right (RatioInterval.inside_add
        (nested_enclosure F hac leftD m N hm) (nested_enclosure F hcb rightD k N hk))))

/-- Additivity of the integral at a rational cut point `a ≤ c ≤ b`: the integral from `a` to `b`
overlaps the sum of the integrals from `a` to `c` and from `c` to `b`, read one level later as the
sum of two streams, and that sum is again a stream of width at most `2 ^ -k`. -/
theorem integral_cut (F : Extension D) {a c b : FiniteRatio} (hac : Le a c) (hcb : Le c b)
    (hD : Inside ⟨a, b⟩ D) :
    let total := RatioInterval.Sequence.add (sample (shift Nat.one) (integral F a c))
      (sample (shift Nat.one) (integral F c b))
    And (IsDyadic total) (RatioInterval.Sequence.Overlap (integral F a b) total) :=
  And.intro (RatioInterval.Sequence.isDyadic_add
      (isDyadic_integral F hac (And.intro hD.left (FiniteRatio.le_trans hcb hD.right)))
      (isDyadic_integral F hcb (And.intro (FiniteRatio.le_trans hD.left hac) hD.right)))
    (fun _ => overlap_enclosure_cut F.map hac hcb hD _ _ _)

end Omega.Integral
