/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Functions.Elementary.Expression

/-!
Omega original.

Where the check of an expression succeeds. The values of an expression do not depend on the level of
refinement or on the interval, as long as the check passes. The check passes at some level exactly
when every function in the expression has its argument, on the whole of `D`, in an interval that
passes the test of this function; it then passes at all levels from some level on. For the
reciprocal this says that the values of the argument stay away from zero. The computed enclosure of
an expression that passes its check contains its values and comes as close to them as wanted.
-/

noncomputable section

@[expose] public section

namespace Omega.Elementary

open FiniteRatio (Le Lt Equivalent zero one dyadic)
open FiniteRatio (equivalent_refl equivalent_symm)
open RatioInterval (Inside Ordered Overlap point inside_trans inside_refl widen magnitude)
open RatioInterval.Sequence (left_inside overlap_mono)
open Integral (StreamExtension Extension)

variable {D D' K : RatioInterval}

/-! ### Families of functions with a common rate -/

/-- From some index on, the members of the family have a common rate. -/
def UniformRate (F : Nat → StreamExtension D) : Prop :=
  ∀ ε, Lt zero ε → Exists (fun δ => And (Lt zero δ) (Exists (fun N => ∀ k n I, Nat.le N k →
    Nat.le N n → Ordered I → Inside I D → Le I.width δ → Le (((F k).map n).toFun I).width ε)))

/-- A constant family has a common rate. -/
theorem UniformRate.const (F : StreamExtension D) : UniformRate (fun _ => F) :=
  fun ε hε => Exists.intro (F.precision ε) (And.intro (F.precision_pos ε hε)
    (Exists.intro (F.stage ε) (fun _ n I _ l o i w => F.narrow ε I n hε o i w l)))

/-- The negatives of a family with a common rate have a common rate. -/
theorem UniformRate.neg {F : Nat → StreamExtension D} (h : UniformRate F) :
    UniformRate (fun k => (F k).neg) :=
  fun ε hε => (h ε hε).elim (fun δ hδ => hδ.right.elim (fun N hN => Exists.intro δ
    (And.intro hδ.left (Exists.intro N (fun k n I l l' o i w => FiniteRatio.le_congr
      (equivalent_symm (RatioInterval.width_neg _)) (equivalent_refl _)
      (hN k n I l l' o i w))))))

/-- The sums of two families with common rates have a common rate. -/
theorem UniformRate.add {F G : Nat → StreamExtension D} (h : UniformRate F) (g : UniformRate G) :
    UniformRate (fun k => (F k).add (G k)) :=
  fun ε hε =>
    (h ε.half (FiniteRatio.half_pos hε)).elim (fun δ hδ => hδ.right.elim (fun N hN =>
      (g ε.half (FiniteRatio.half_pos hε)).elim (fun δ' hδ' => hδ'.right.elim (fun N' hN' =>
        Exists.intro (FiniteRatio.min δ δ') (And.intro
          (FiniteRatio.min_elim (Lt zero) hδ.left hδ'.left)
          (Exists.intro (Nat.max N N') (fun k n I l l' o i w =>
            FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_add _ _))
              (FiniteRatio.half_add_half ε) (FiniteRatio.add_le_add
                (hN k n I (Nat.le_trans (Nat.le_max_left _ _) l)
                  (Nat.le_trans (Nat.le_max_left _ _) l') o i
                  (FiniteRatio.le_trans w (FiniteRatio.min_le_left _ _)))
                (hN' k n I (Nat.le_trans (Nat.le_max_right _ _) l)
                  (Nat.le_trans (Nat.le_max_right _ _) l') o i
                  (FiniteRatio.le_trans w (FiniteRatio.min_le_right _ _)))))))))))

/-- A family with a common rate whose members agree from some index on has a common bound for the
absolute values on short intervals. -/
theorem UniformRate.bounded {F : Nat → StreamExtension D} (h : UniformRate F) (M : Nat)
    (a : ∀ k, Nat.le M k → (F k).Agree (F M) D) :
    Exists (fun B => And (Le zero B) (Exists (fun δ => And (Lt zero δ) (Exists (fun N =>
      ∀ k n I, Nat.le N k → Nat.le N n → Ordered I → Inside I D → Le I.width δ →
        Le (magnitude (((F k).map n).toFun I)) B))))) :=
  let W := ((F M).map Nat.zero).toFun D
  (h one FiniteRatio.zero_lt_one).elim (fun δ hδ => hδ.right.elim (fun N hN =>
    Exists.intro (magnitude (widen W one)) (And.intro (RatioInterval.magnitude_nonneg _)
      (Exists.intro δ (And.intro hδ.left (Exists.intro (Nat.max M N) (fun k n I l l' o i w =>
        have hx := inside_trans (left_inside o) i
        have px := RatioInterval.ordered_point I.lower
        have near := RatioInterval.Sequence.overlap_levels ((F k).nested_value hx)
          ((F M).nested_value hx) (a k (Nat.le_trans (Nat.le_max_left _ _) l) I.lower hx) n
          Nat.zero
        RatioInterval.magnitude_le_of_inside (((F k).map n).ordered I o i)
          (Integral.inside_widen_of_overlap
            (overlap_mono near (((F k).map n).inside _ I px (left_inside o) i)
              ((F M).inside_whole px hx Nat.zero))
            (hN k n I (Nat.le_trans (Nat.le_max_right _ _) l)
              (Nat.le_trans (Nat.le_max_right _ _) l') o i w)))))))))

private theorem width_mul_le {I J : RatioInterval} (oI : Ordered I) (oJ : Ordered J)
    {B C ε : FiniteRatio} (hB : Le zero B) (hC : Le zero C) (hε : Lt zero ε)
    (mI : Le (magnitude I) B) (mJ : Le (magnitude J) C)
    (wI : Le I.width (ε.half.mul (C.add one).inv)) (wJ : Le J.width (ε.half.mul (B.add one).inv)) :
    Le (I.mul J).width ε :=
  have nonneg {H : RatioInterval} (o : Ordered H) : Le zero H.width :=
    FiniteRatio.sub_nonneg_iff.mpr o
  have hh := FiniteRatio.half_pos hε
  FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans
    (RatioInterval.abs_width_mul_le I J) (FiniteRatio.le_congr
      (FiniteRatio.add_congr
        (FiniteRatio.mul_congr (equivalent_refl _)
          (equivalent_symm (RatioInterval.Sequence.abs_width_of_ordered oJ)))
        (FiniteRatio.mul_congr (equivalent_refl _)
          (equivalent_symm (RatioInterval.Sequence.abs_width_of_ordered oI))))
      (FiniteRatio.half_add_half ε)
      (FiniteRatio.add_le_add
        (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right (nonneg oJ) mI)
          (Extension.mul_share_le hB hh wJ))
        (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right (nonneg oI) mJ)
          (Extension.mul_share_le hC hh wI)))))

/-- The products of two families with common rates whose members agree from some index on have a
common rate. -/
theorem UniformRate.mul {F G : Nat → StreamExtension D} (h : UniformRate F) (g : UniformRate G)
    {M M' : Nat} (a : ∀ k, Nat.le M k → (F k).Agree (F M) D)
    (b : ∀ k, Nat.le M' k → (G k).Agree (G M') D) : UniformRate (fun k => (F k).mul (G k)) :=
  fun _ hε =>
    have hh := FiniteRatio.half_pos hε
    (h.bounded M a).elim (fun _ hB => hB.right.elim (fun δ₁ h₁ => h₁.right.elim (fun N₁ q₁ =>
      (g.bounded M' b).elim (fun _ hC => hC.right.elim (fun δ₂ h₂ => h₂.right.elim (fun N₂ q₂ =>
        (h _ (Extension.share_pos hC.left hh)).elim (fun δ₃ h₃ => h₃.right.elim (fun N₃ q₃ =>
          (g _ (Extension.share_pos hB.left hh)).elim (fun δ₄ h₄ => h₄.right.elim (fun N₄ q₄ =>
            let δ := FiniteRatio.min (FiniteRatio.min δ₁ δ₂) (FiniteRatio.min δ₃ δ₄)
            let N := Nat.max (Nat.max N₁ N₂) (Nat.max N₃ N₄)
            have d₁ : Le δ δ₁ :=
              FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (FiniteRatio.min_le_left _ _)
            have d₂ : Le δ δ₂ :=
              FiniteRatio.le_trans (FiniteRatio.min_le_left _ _) (FiniteRatio.min_le_right _ _)
            have d₃ : Le δ δ₃ :=
              FiniteRatio.le_trans (FiniteRatio.min_le_right _ _) (FiniteRatio.min_le_left _ _)
            have d₄ : Le δ δ₄ :=
              FiniteRatio.le_trans (FiniteRatio.min_le_right _ _) (FiniteRatio.min_le_right _ _)
            have n₁ : Nat.le N₁ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
            have n₂ : Nat.le N₂ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
            have n₃ : Nat.le N₃ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
            have n₄ : Nat.le N₄ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
            Exists.intro δ (And.intro (FiniteRatio.min_elim (Lt zero)
                (FiniteRatio.min_elim (Lt zero) h₁.left h₂.left)
                (FiniteRatio.min_elim (Lt zero) h₃.left h₄.left))
              (Exists.intro N (fun k n I l l' o i w =>
                width_mul_le (((F k).map n).ordered I o i) (((G k).map n).ordered I o i)
                  hB.left hC.left hε
                  (q₁ k n I (Nat.le_trans n₁ l) (Nat.le_trans n₁ l') o i
                    (FiniteRatio.le_trans w d₁))
                  (q₂ k n I (Nat.le_trans n₂ l) (Nat.le_trans n₂ l') o i
                    (FiniteRatio.le_trans w d₂))
                  (q₃ k n I (Nat.le_trans n₃ l) (Nat.le_trans n₃ l') o i
                    (FiniteRatio.le_trans w d₃))
                  (q₄ k n I (Nat.le_trans n₄ l) (Nat.le_trans n₄ l') o i
                    (FiniteRatio.le_trans w d₄)))))))))))))))

/-- If the members of a family with a common rate have all their values in `J`, then from some index
on the computed range of member `k` at level `k` lies inside `J` widened by `ε`. -/
theorem UniformRate.range_inside {F : Nat → StreamExtension D} (h : UniformRate F) (o : Ordered D)
    {J : RatioInterval} (M : Nat) (s : ∀ k, Nat.le M k → (F k).StaysIn D J) {ε : FiniteRatio}
    (hε : Lt zero ε) :
    Exists (fun N => ∀ k, Nat.le N k → Inside ((F k).range k) (widen J ε)) :=
  (h ε hε).elim (fun δ hδ => hδ.right.elim (fun N hN =>
    Exists.intro (Nat.max (Nat.max M N) (FiniteRatio.ceilLog2 (D.width.mul δ.inv))) (fun k l =>
      have l₁ : Nat.le M k := Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_left _ _) l)
      have l₂ : Nat.le N k := Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_left _ _) l)
      (F k).range_inside_widen k o (fun x hx => s k l₁ x hx k) (fun P oP iP w =>
        hN k k P l₂ l₂ oP iP (FiniteRatio.le_trans w (FiniteRatio.le_trans
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.sub_nonneg_iff.mpr o)
            (FiniteRatio.dyadic_le_iff.mpr (Nat.le_trans (Nat.le_max_right _ _) l)))
          (FiniteRatio.mul_dyadic_ceilLog2_le D.width hδ.left)))))))

namespace Library

variable {L : Library} {k k' : Nat}

/-! ### Independence of the level and the interval -/

/-- The value of an expression depends neither on the level of refinement nor on the interval: two
values for which the check passes agree at the common rational points. -/
theorem agree_value (o : Ordered D) (o' : Ordered D') (hK : Inside K D) (hK' : Inside K D')
    (e : Expression L.Symbol) : Eq (L.check k D e) Bool.true → Eq (L.check k' D' e) Bool.true →
      (L.value k D e).Agree (L.value k' D' e) K :=
  Expression.rec (motive := fun e => Eq (L.check k D e) Bool.true →
      Eq (L.check k' D' e) Bool.true → (L.value k D e).Agree (L.value k' D' e) K)
    (fun c _ _ _ _ _ => RatioInterval.overlap_of_inside (RatioInterval.ordered_point c)
      (inside_refl _) (inside_refl _))
    (fun _ _ x _ _ => RatioInterval.overlap_of_inside (RatioInterval.ordered_point x)
      (inside_refl _) (inside_refl _))
    (fun _ _ iha ihb h h' => (iha (Bool.and_parts h).left (Bool.and_parts h').left).add
      (ihb (Bool.and_parts h).right (Bool.and_parts h').right))
    (fun _ _ iha ihb h h' => (iha (Bool.and_parts h).left (Bool.and_parts h').left).mul
      (ihb (Bool.and_parts h).right (Bool.and_parts h').right))
    (fun _ ih h h' => (ih h h').neg)
    (fun s q ih h h' =>
      have p := Bool.and_parts h
      have p' := Bool.and_parts h'
      let Q := L.value k D q
      let Q' := L.value k' D' q
      Eq.subst (motive := fun V : StreamExtension D =>
          V.Agree (L.value k' D' (.apply s q)) K) (value_apply p.right).symm
        (Eq.subst (motive := fun V : StreamExtension D' =>
            ((L.extension s (Q.range k) p.right).compose Q (Q.ordered_range k)).Agree V K)
          (value_apply p'.right).symm
          (StreamExtension.Agree.compose (L.overlap s p.right p'.right) (ih p.left p'.left) hK hK'
            (fun x hx => Q.staysIn_range k o x (inside_trans hx hK))
            (fun x hx => Q'.staysIn_range k' o' x (inside_trans hx hK'))
            (Q.ordered_range k) (Q'.ordered_range k')))) e

/-! ### When the check succeeds -/

/-- On `D` every function in the expression has its argument in an interval that passes the test of
this function. -/
def Regular (L : Library) (D : RatioInterval) (e : Expression L.Symbol) : Prop :=
  Expression.rec (motive := fun _ => Prop) (fun _ => True) True (fun _ _ a b => And a b)
    (fun _ _ a b => And a b) (fun _ a => a)
    (fun s q a => And a (Exists (fun J => And (Eq (L.test s J) Bool.true)
      (∀ k, Eq (L.check k D q) Bool.true → (L.value k D q).StaysIn D J)))) e

/-- If the check passes at one level, every function in the expression has its argument in an
interval that passes the test. -/
theorem regular_of_check (o : Ordered D) (e : Expression L.Symbol) :
    Eq (L.check k D e) Bool.true → L.Regular D e :=
  Expression.rec (motive := fun e => Eq (L.check k D e) Bool.true → L.Regular D e)
    (fun _ _ => True.intro) (fun _ => True.intro)
    (fun _ _ iha ihb h => And.intro (iha (Bool.and_parts h).left) (ihb (Bool.and_parts h).right))
    (fun _ _ iha ihb h => And.intro (iha (Bool.and_parts h).left) (ihb (Bool.and_parts h).right))
    (fun _ ih h => ih h)
    (fun _ q ih h =>
      have p := Bool.and_parts h
      And.intro (ih p.left) (Exists.intro ((L.value k D q).range k) (And.intro p.right
        (fun _ h' => ((L.value k D q).staysIn_range k o).of_agree (inside_refl D) (inside_refl D)
          (agree_value o o (inside_refl D) (inside_refl D) q p.left h'))))) e

private theorem eventually (o : Ordered D) (e : Expression L.Symbol) :
    L.Regular D e → And (Exists (fun N => ∀ k, Nat.le N k → Eq (L.check k D e) Bool.true))
      (UniformRate (fun k => L.value k D e)) :=
  have both {P Q : Nat → Prop} (h : Exists (fun N => ∀ k, Nat.le N k → P k))
      (g : Exists (fun N => ∀ k, Nat.le N k → Q k)) :
      Exists (fun N => ∀ k, Nat.le N k → And (P k) (Q k)) :=
    h.elim (fun N hN => g.elim (fun M hM => Exists.intro (Nat.max N M) (fun k l =>
      And.intro (hN k (Nat.le_trans (Nat.le_max_left _ _) l))
        (hM k (Nat.le_trans (Nat.le_max_right _ _) l)))))
  have same {q : Expression L.Symbol} {N : Nat}
      (h : ∀ k, Nat.le N k → Eq (L.check k D q) Bool.true) :
      ∀ k, Nat.le N k → (L.value k D q).Agree (L.value N D q) D := fun k l =>
    agree_value o o (inside_refl D) (inside_refl D) q (h k l) (h N (Nat.le_refl N))
  Expression.rec (motive := fun e => L.Regular D e →
      And (Exists (fun N => ∀ k, Nat.le N k → Eq (L.check k D e) Bool.true))
        (UniformRate (fun k => L.value k D e)))
    (fun c _ => And.intro (Exists.intro Nat.zero (fun _ _ => rfl))
      (UniformRate.const (StreamExtension.constant D c)))
    (fun _ => And.intro (Exists.intro Nat.zero (fun _ _ => rfl))
      (UniformRate.const (StreamExtension.identity D)))
    (fun _ _ iha ihb h =>
      have a := iha h.left
      have b := ihb h.right
      And.intro ((both a.left b.left).elim (fun N hN => Exists.intro N (fun k l =>
        Bool.and_join (hN k l).left (hN k l).right))) (a.right.add b.right))
    (fun _ _ iha ihb h =>
      have a := iha h.left
      have b := ihb h.right
      And.intro ((both a.left b.left).elim (fun N hN => Exists.intro N (fun k l =>
          Bool.and_join (hN k l).left (hN k l).right)))
        (a.left.elim (fun _ hN => b.left.elim (fun _ hM =>
          a.right.mul b.right (same hN) (same hM)))))
    (fun _ ih h => And.intro (ih h).left (ih h).right.neg)
    (fun s q ih h =>
      have a := ih h.left
      h.right.elim (fun _ hJ => (L.test_widen s hJ.left).elim (fun _ hε => a.left.elim (fun M hM =>
        (a.right.range_inside o M (fun k l => hJ.right k (hM k l)) hε.left).elim (fun N hN =>
          have pass (k : Nat) (l : Nat.le (Nat.max M N) k) :
              Eq (L.test s ((L.value k D q).range k)) Bool.true :=
            L.test_inside s ((L.value k D q).ordered_range k o)
              (hN k (Nat.le_trans (Nat.le_max_right _ _) l)) hε.right
          And.intro
            (Exists.intro (Nat.max M N) (fun k l =>
              Bool.and_join (hM k (Nat.le_trans (Nat.le_max_left _ _) l)) (pass k l)))
            (fun η hη => (L.rate s hε.right hη).elim (fun δ hδ => hδ.right.elim (fun N₁ h₁ =>
              (a.right δ hδ.left).elim (fun δ' hδ' => hδ'.right.elim (fun N₂ h₂ =>
                Exists.intro δ' (And.intro hδ'.left
                  (Exists.intro (Nat.max (Nat.max M N) (Nat.max N₁ N₂)) (fun k n I l l' oI iI w =>
                    have l₀ := Nat.le_trans (Nat.le_max_left _ _) l
                    have l₁ : Nat.le N₁ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _)
                      (Nat.le_max_right _ _)) l'
                    have l₂ : Nat.le N₂ k := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _)
                      (Nat.le_max_right _ _)) l
                    have l₃ : Nat.le N₂ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _)
                      (Nat.le_max_right _ _)) l'
                    let Q := L.value k D q
                    have oQ := (Q.map n).ordered I oI iI
                    Eq.subst (motive := fun V : StreamExtension D =>
                        Le ((V.map n).toFun I).width η) (value_apply (pass k l₀)).symm
                      (h₁ (Q.range k) (pass k l₀)
                        (hN k (Nat.le_trans (Nat.le_max_right _ _) l₀)) _ n
                        (Integral.ordered_confineInterval _ oQ)
                        (Integral.confineInterval_inside (Q.ordered_range k o) _)
                        (FiniteRatio.le_trans (Integral.width_confineInterval_le _ oQ)
                          (h₂ k n I l₂ l₃ oI iI w)) l₁))))))))))))) ) e

/-- If on `D` every function in the expression has its argument in an interval that passes the test,
the check passes at every level from some level on. -/
theorem check_of_regular (o : Ordered D) {e : Expression L.Symbol} (h : L.Regular D e) :
    Exists (fun N => ∀ k, Nat.le N k → Eq (L.check k D e) Bool.true) := (eventually o e h).left

/-- Under the same condition the values of the expression at the different levels have a common rate
from some level on. -/
theorem uniformRate_of_regular (o : Ordered D) {e : Expression L.Symbol} (h : L.Regular D e) :
    UniformRate (fun k => L.value k D e) := (eventually o e h).right

/-- The check passes at some level exactly when every function in the expression has its argument,
on the whole of `D`, in an interval that passes the test of this function. -/
theorem exists_check_iff (o : Ordered D) {e : Expression L.Symbol} :
    Iff (Exists (fun k => Eq (L.check k D e) Bool.true)) (L.Regular D e) :=
  Iff.intro (fun h => h.elim (fun _ hk => regular_of_check o e hk))
    (fun h => (check_of_regular o h).elim (fun N hN => Exists.intro N (hN N (Nat.le_refl N))))

/-- If the check passes at one level, it passes at all levels from some level on. -/
theorem check_eventually (o : Ordered D) {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) :
    Exists (fun N => ∀ k, Nat.le N k → Eq (L.check k D e) Bool.true) :=
  check_of_regular o (regular_of_check o e h)

/-- The derivative satisfies the condition wherever the expression does. -/
theorem regular_derivative (o : Ordered D) {e : Expression L.Symbol} (h : L.Regular D e) :
    L.Regular D (L.derivative e) :=
  ((exists_check_iff o).mpr h).elim (fun _ hk =>
    regular_of_check o (L.derivative e) (check_derivative e hk))

/-! ### The computed enclosure -/

/-- The computed enclosure contains the values of an expression that passes its check. Let the check
pass on `D` at level `k`. Then at every rational point `x` of `D` the value of the expression
overlaps the enclosure of level `k` at every level `n`. The value may be computed on any interval
`D'` and at any level of refinement `k'` at which the check passes, for example on `D` at level
`k`. -/
theorem overlap_enclosure (o : Ordered D) (o' : Ordered D') {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) (h' : Eq (L.check k' D' e) Bool.true) {x : FiniteRatio}
    (hx : Inside (point x) D) (hx' : Inside (point x) D') (n : Nat) :
    Overlap ((L.value k' D' e).value x n) (L.enclosure k D e) :=
  StreamExtension.StaysIn.of_agree
    (fun y hy => (L.value k D e).staysIn_range k o y (inside_trans hy hx)) hx hx'
    (agree_value o o' hx hx' e h h') x (inside_refl _) n

/-- The computed enclosures come as close as wanted to the range: if the check passes at some level
and `J` contains the values of the expression on `D`, then from some level on the enclosure lies
inside `J` widened by `ε`. -/
theorem enclosure_inside (o : Ordered D) {e : Expression L.Symbol}
    (h : Eq (L.check k D e) Bool.true) {J : RatioInterval} (s : (L.value k D e).StaysIn D J)
    {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun N => ∀ m, Nat.le N m → Inside (L.enclosure m D e) (widen J ε)) :=
  (check_eventually o h).elim (fun M hM =>
    (uniformRate_of_regular o (regular_of_check o e h)).range_inside o M (fun _ l =>
      s.of_agree (inside_refl D) (inside_refl D)
        (agree_value o o (inside_refl D) (inside_refl D) e h (hM _ l))) hε)

end Library

end Omega.Elementary
