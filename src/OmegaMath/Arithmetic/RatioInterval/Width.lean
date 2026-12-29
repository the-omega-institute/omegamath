/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sum
public import OmegaMath.Arithmetic.RatioInterval.Corner

/-!
Omega original.

The magnitude and the width of a product of exact-ratio intervals. Magnitudes multiply, and the
width of the product is bounded by the widths of the factors weighted by their magnitudes.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval

open FiniteRatio (Le Lt Equivalent zero one min max abs)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

/-! ### Magnitudes -/

/-- Every point of an interval has absolute value at most the magnitude. -/
theorem abs_le_magnitude {x : FiniteRatio} {I : RatioInterval} (h : Mem x I) :
    Le x.abs (magnitude I) :=
  have l : Le I.lower.abs (magnitude I) := FiniteRatio.le_max_left _ _
  have u : Le I.upper.abs (magnitude I) := FiniteRatio.le_max_right _ _
  (mem_iff.mp h).elim (fun g => FiniteRatio.abs_le_between g.left g.right l u)
    (fun g => FiniteRatio.abs_le_between g.left g.right u l)

/-- The magnitude is nonnegative. -/
theorem magnitude_nonneg (I : RatioInterval) : Le zero (magnitude I) :=
  FiniteRatio.le_trans (FiniteRatio.abs_nonneg I.lower) (FiniteRatio.le_max_left _ _)

/-- An ordered interval inside another interval has at most its magnitude. -/
theorem magnitude_le_of_inside {I J : RatioInterval} (o : Ordered I) (h : Inside I J) :
    Le (magnitude I) (magnitude J) :=
  FiniteRatio.max_le (abs_le_magnitude (mem_of_inside o h (mem_lower I)))
    (abs_le_magnitude (mem_of_inside o h (mem_upper I)))

/-- An endpoint of an interval is a point of it. -/
private theorem mem_end {x : FiniteRatio} {I : RatioInterval}
    (h : Or (Eq x I.lower) (Eq x I.upper)) : Mem x I :=
  h.elim (fun e => Eq.subst (motive := fun t => Mem t I) e.symm (mem_lower I))
    (fun e => Eq.subst (motive := fun t => Mem t I) e.symm (mem_upper I))

/-- The magnitude is the absolute value of an endpoint. -/
theorem magnitude_attained (I : RatioInterval) :
    Exists (fun x => And (Or (Eq x I.lower) (Eq x I.upper)) (Eq (magnitude I) x.abs)) :=
  (FiniteRatio.max_cases I.lower.abs I.upper.abs).elim
    (fun h => Exists.intro I.upper (And.intro (Or.inr rfl) h.left))
    (fun h => Exists.intro I.lower (And.intro (Or.inl rfl) h.left))

/-- A point of an interval times a ratio with a bounded absolute value. -/
private theorem abs_mul_le {I : RatioInterval} {x d m : FiniteRatio} (hx : Mem x I)
    (hd : Le d.abs m) : Le (x.mul d).abs ((magnitude I).mul m) :=
  FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_mul x d)) (equivalent_refl _)
    (FiniteRatio.mul_le_mul (abs_le_magnitude hx) hd (FiniteRatio.abs_nonneg d)
      (magnitude_nonneg I))

/-- The magnitude of a product is the product of the magnitudes. -/
theorem magnitude_mul (I J : RatioInterval) :
    Equivalent (magnitude (mul I J)) ((magnitude I).mul (magnitude J)) :=
  let m := (magnitude I).mul (magnitude J)
  have small : ∀ {x y}, Mem x I → Mem y J → Le (x.mul y).abs m := fun hx hy =>
    abs_mul_le hx (abs_le_magnitude hy)
  have ll := small (mem_lower I) (mem_lower J)
  have lu := small (mem_lower I) (mem_upper J)
  have ul := small (mem_upper I) (mem_lower J)
  have uu := small (mem_upper I) (mem_upper J)
  FiniteRatio.le_antisymm
    (FiniteRatio.max_le (mul_lower_elim (I := I) (J := J) (fun z => Le z.abs m) ll lu ul uu)
      (mul_upper_elim (I := I) (J := J) (fun z => Le z.abs m) ll lu ul uu))
    ((magnitude_attained I).elim (fun x hx => (magnitude_attained J).elim (fun y hy =>
      Eq.subst (motive := fun t => Le (t.mul (magnitude J)) (magnitude (mul I J))) hx.right.symm
        (Eq.subst (motive := fun t => Le (x.abs.mul t) (magnitude (mul I J))) hy.right.symm
          (FiniteRatio.le_congr (FiniteRatio.abs_mul x y) (equivalent_refl _)
            (abs_le_magnitude (mem_mul (mem_end hx.left) (mem_end hy.left))))))))

/-! ### Widths -/

/-- Two endpoints of an interval differ by at most the absolute width. -/
private theorem abs_sub_ends_le {I : RatioInterval} {x y : FiniteRatio}
    (hx : Or (Eq x I.lower) (Eq x I.upper)) (hy : Or (Eq y I.lower) (Eq y I.upper)) :
    Le (x.sub y).abs (width I).abs :=
  let w := (width I).abs
  have same : ∀ z : FiniteRatio, Le (z.sub z).abs w := fun z =>
    FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_sub_self z)) (equivalent_refl w)
      (FiniteRatio.abs_nonneg _)
  have swap : Le (I.lower.sub I.upper).abs w :=
    FiniteRatio.le_of_equivalent (FiniteRatio.abs_sub_comm I.lower I.upper)
  have both : ∀ {u v}, Eq x u → Eq y v → Le (u.sub v).abs w → Le (x.sub y).abs w :=
    fun {u _} ex ey h => Eq.subst (motive := fun t => Le (t.sub y).abs w) ex.symm
      (Eq.subst (motive := fun t => Le (u.sub t).abs w) ey.symm h)
  hx.elim (fun ex => hy.elim (fun ey => both ex ey (same _)) (fun ey => both ex ey swap))
    (fun ex => hy.elim (fun ey => both ex ey (FiniteRatio.le_refl w))
      (fun ey => both ex ey (same _)))

/-- A bound for the difference of any two endpoint products bounds the width of the product. -/
private theorem abs_width_mul_le_of_corners {I J : RatioInterval} {m : FiniteRatio}
    (h : ∀ x y x' y', Or (Eq x I.lower) (Eq x I.upper) → Or (Eq y J.lower) (Eq y J.upper) →
      Or (Eq x' I.lower) (Eq x' I.upper) → Or (Eq y' J.lower) (Eq y' J.upper) →
      Le ((x.mul y).sub (x'.mul y')).abs m) : Le (width (mul I J)).abs m :=
  have l {K : RatioInterval} : Or (Eq K.lower K.lower) (Eq K.lower K.upper) := Or.inl rfl
  have u {K : RatioInterval} : Or (Eq K.upper K.lower) (Eq K.upper K.upper) := Or.inr rfl
  have low : ∀ x y, Or (Eq x I.lower) (Eq x I.upper) → Or (Eq y J.lower) (Eq y J.upper) →
      Le ((x.mul y).sub (mul I J).lower).abs m := fun x y hx hy =>
    mul_lower_elim (I := I) (J := J) (fun w => Le ((x.mul y).sub w).abs m)
      (h _ _ _ _ hx hy l l) (h _ _ _ _ hx hy l u) (h _ _ _ _ hx hy u l) (h _ _ _ _ hx hy u u)
  mul_upper_elim (I := I) (J := J) (fun z => Le (z.sub (mul I J).lower).abs m)
    (low _ _ l l) (low _ _ l u) (low _ _ u l) (low _ _ u u)

/-- The width of a product is at most the magnitude of each factor times the absolute width of the
other, added together. -/
theorem abs_width_mul_le (I J : RatioInterval) :
    Le (width (mul I J)).abs
      (((magnitude I).mul (width J).abs).add ((magnitude J).mul (width I).abs)) :=
  let B := ((magnitude I).mul (width J).abs).add ((magnitude J).mul (width I).abs)
  abs_width_mul_le_of_corners (fun x y x' y' hx hy hx' hy' =>
    have split : Equivalent ((x.mul (y.sub y')).add (y'.mul (x.sub x')))
        ((x.mul y).sub (x'.mul y')) :=
      equivalent_trans
        (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.mul_comm y' (x.sub x')))
        (equivalent_symm (FiniteRatio.mul_sub_mul x y x' y'))
    FiniteRatio.le_congr (FiniteRatio.abs_congr split) (equivalent_refl B)
      (FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _)
        (FiniteRatio.add_le_add (abs_mul_le (mem_end hx) (abs_sub_ends_le hy hy'))
          (abs_mul_le (mem_end hy') (abs_sub_ends_le hx hx')))))

/-! ### The exact width of a product -/

/-- The sign of the endpoint of larger absolute value is also the sign of its difference from the
other endpoint. -/
private theorem common_sign {p q : FiniteRatio} (h : Le q.abs p.abs) :
    Exists (fun s : FiniteRatio => And (Equivalent s.abs one)
      (And (Equivalent p (s.mul p.abs)) (Equivalent (p.sub q) (s.mul (p.sub q).abs)))) :=
  let R := rationalRingLaws
  have one_abs : Equivalent one.abs one := FiniteRatio.abs_of_nonneg FiniteRatio.zero_le_one
  have pos : ∀ {z}, Le zero z → Equivalent z (one.mul z.abs) := fun g =>
    R.symm (R.trans (R.one_mul _) (FiniteRatio.abs_of_nonneg g))
  have nonpos : ∀ {z}, Le z zero → Equivalent z (one.neg.mul z.abs) := fun {z} g =>
    R.symm (R.trans (R.neg_mul one z.abs) (R.trans (R.neg_congr
      (R.trans (R.one_mul z.abs) (FiniteRatio.abs_of_nonpos g))) (R.neg_neg z)))
  (FiniteRatio.le_total zero p).elim
    (fun g => Exists.intro one (And.intro one_abs (And.intro (pos g)
      (pos (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_trans (FiniteRatio.le_abs_self q)
        (FiniteRatio.le_congr (R.refl _) (FiniteRatio.abs_of_nonneg g) h)))))))
    (fun g =>
      have hpq : Le p q := FiniteRatio.le_of_neg_le_neg
        (FiniteRatio.le_trans (FiniteRatio.neg_le_abs q)
          (FiniteRatio.le_congr (R.refl _) (FiniteRatio.abs_of_nonpos g) h))
      Exists.intro one.neg (And.intro (R.trans (FiniteRatio.abs_neg one) one_abs)
        (And.intro (nonpos g) (nonpos (FiniteRatio.sub_le_iff_le_add.mpr
          (FiniteRatio.le_congr (R.refl p) (R.symm (R.add_zero q)) hpq))))))

/-- The two endpoints `p` and `q` of an interval, `p` having the larger absolute value, with the
sign `s` of `p`. -/
private structure Frame (I : RatioInterval) (p q s : FiniteRatio) : Prop where
  left : Mem p I
  right : Mem q I
  unit : Equivalent s.abs one
  big : Equivalent p (s.mul (magnitude I))
  gap : Equivalent (p.sub q) (s.mul (width I).abs)
  pairs : ∀ x y, Or (Eq x I.lower) (Eq x I.upper) → Or (Eq y I.lower) (Eq y I.upper) →
    Or (Eq x y) (Or (And (Eq x p) (Eq y q)) (And (Eq x q) (Eq y p)))

private theorem frame (I : RatioInterval) :
    Exists (fun p => Exists (fun q => Exists (fun s => Frame I p q s))) :=
  (FiniteRatio.max_cases I.lower.abs I.upper.abs).elim
    (fun h => (common_sign h.right).elim (fun s hs =>
      Exists.intro I.upper (Exists.intro I.lower (Exists.intro s
        (Frame.mk (mem_upper I) (mem_lower I) hs.left
          (Eq.subst (motive := fun t => Equivalent I.upper (s.mul t)) h.left.symm hs.right.left)
          hs.right.right
          (fun _ _ hx hy => hx.elim
            (fun ex => hy.elim (fun ey => Or.inl (ex.trans ey.symm))
              (fun ey => Or.inr (Or.inr (And.intro ex ey))))
            (fun ex => hy.elim (fun ey => Or.inr (Or.inl (And.intro ex ey)))
              (fun ey => Or.inl (ex.trans ey.symm)))))))))
    (fun h => (common_sign h.right).elim (fun s hs =>
      Exists.intro I.lower (Exists.intro I.upper (Exists.intro s
        (Frame.mk (mem_lower I) (mem_upper I) hs.left
          (Eq.subst (motive := fun t => Equivalent I.lower (s.mul t)) h.left.symm hs.right.left)
          (equivalent_trans hs.right.right
            (FiniteRatio.mul_congr (equivalent_refl s) (FiniteRatio.abs_sub_comm I.lower I.upper)))
          (fun _ _ hx hy => hx.elim
            (fun ex => hy.elim (fun ey => Or.inl (ex.trans ey.symm))
              (fun ey => Or.inr (Or.inl (And.intro ex ey))))
            (fun ex => hy.elim (fun ey => Or.inr (Or.inr (And.intro ex ey)))
              (fun ey => Or.inl (ex.trans ey.symm)))))))))

/-- The absolute width is at most twice the magnitude. -/
theorem abs_width_le (I : RatioInterval) :
    Le (width I).abs ((magnitude I).add (magnitude I)) :=
  FiniteRatio.le_trans (FiniteRatio.abs_add_le I.upper I.lower.neg)
    (FiniteRatio.add_le_add (FiniteRatio.le_max_right _ _)
      (FiniteRatio.le_congr (equivalent_symm (FiniteRatio.abs_neg I.lower))
        (equivalent_refl _) (FiniteRatio.le_max_left _ _)))

/-- The width of a product. With `m` the magnitude and `w` the absolute width, it is the largest of
`m I * w J`, `m J * w I` and `m I * w J + m J * w I - w I * w J`. -/
theorem width_mul (I J : RatioInterval) :
    Equivalent (width (mul I J))
      (FiniteRatio.max
        (FiniteRatio.max ((magnitude I).mul (width J).abs) ((magnitude J).mul (width I).abs))
        ((((magnitude I).mul (width J).abs).add ((magnitude J).mul (width I).abs)).sub
          ((width I).abs.mul (width J).abs))) :=
  let R := rationalRingLaws
  let a := magnitude I
  let b := magnitude J
  let u := (width I).abs
  let v := (width J).abs
  let A := a.mul v
  let B := b.mul u
  let T := (A.add B).sub (u.mul v)
  let M := FiniteRatio.max (FiniteRatio.max A B) T
  have hA : Le zero A := FiniteRatio.mul_nonneg (magnitude_nonneg I) (FiniteRatio.abs_nonneg _)
  have hB : Le zero B := FiniteRatio.mul_nonneg (magnitude_nonneg J) (FiniteRatio.abs_nonneg _)
  have hu : Le zero u := FiniteRatio.abs_nonneg _
  have hv : Le zero v := FiniteRatio.abs_nonneg _
  have AM : Le A M := FiniteRatio.le_trans (FiniteRatio.le_max_left _ _)
    (FiniteRatio.le_max_left _ _)
  have BM : Le B M := FiniteRatio.le_trans (FiniteRatio.le_max_right _ _)
    (FiniteRatio.le_max_left _ _)
  have TM : Le T M := FiniteRatio.le_max_right _ _
  have uvA : Le (u.mul v) (A.add A) :=
    FiniteRatio.le_congr (R.refl _) (R.add_mul a a v)
      (FiniteRatio.mul_le_mul_of_nonneg_right hv (abs_width_le I))
  have uvB : Le (u.mul v) (B.add B) :=
    FiniteRatio.le_congr (R.mul_comm v u) (R.add_mul b b u)
      (FiniteRatio.mul_le_mul_of_nonneg_right hu (abs_width_le J))
  have uv : Le (u.mul v) (A.add B) := (FiniteRatio.le_total A B).elim
    (fun h => FiniteRatio.le_trans uvA (FiniteRatio.add_le_add (FiniteRatio.le_refl A) h))
    (fun h => FiniteRatio.le_trans uvB (FiniteRatio.add_le_add h (FiniteRatio.le_refl B)))
  have absT : Le T.abs M := FiniteRatio.le_congr
    (R.symm (FiniteRatio.abs_of_nonneg (FiniteRatio.sub_nonneg_iff.mpr uv))) (R.refl M) TM
  have drop : ∀ {x y}, Le zero y → Le x M → Le (x.sub y) M := fun {x _} hy hx =>
    FiniteRatio.sub_le_iff_le_add.mpr (FiniteRatio.le_congr (R.zero_add x) (R.refl _)
      (FiniteRatio.add_le_add hy hx))
  have absBA : Le (B.sub A).abs M := FiniteRatio.max_le (drop hA BM)
    (FiniteRatio.le_congr (R.symm (FiniteRatio.neg_sub B A)) (R.refl M) (drop hB AM))
  (frame I).elim (fun p e => e.elim (fun q e => e.elim (fun s f =>
  (frame J).elim (fun p' e => e.elim (fun q' e => e.elim (fun t g =>
    let σ := s.mul t
    have scale : ∀ z, Equivalent (σ.mul z).abs z.abs := fun z =>
      R.trans (FiniteRatio.abs_mul σ z) (R.trans (R.mul_congr
        (R.trans (FiniteRatio.abs_mul s t) (R.trans (R.mul_congr f.unit g.unit)
          (R.one_mul one))) (R.refl z.abs)) (R.one_mul z.abs))
    have eA : Equivalent (p.mul (p'.sub q')) (σ.mul A) :=
      R.trans (R.mul_congr f.big g.gap) (FiniteRatio.mul_mul_mul_comm s a t v)
    have eB : Equivalent ((p.sub q).mul p') (σ.mul B) :=
      R.trans (R.mul_congr f.gap g.big) (R.trans (FiniteRatio.mul_mul_mul_comm s u t b)
        (R.mul_congr (R.refl σ) (R.mul_comm u b)))
    have eC : Equivalent ((p.sub q).mul (p'.sub q')) (σ.mul (u.mul v)) :=
      R.trans (R.mul_congr f.gap g.gap) (FiniteRatio.mul_mul_mul_comm s u t v)
    have outer : Equivalent ((p.mul p').sub (q.mul q')) (σ.mul T) :=
      have e : Equivalent ((p.sub q).mul q') (σ.mul (B.sub (u.mul v))) :=
        R.trans (R.symm (FiniteRatio.sub_sub_self ((p.sub q).mul p') ((p.sub q).mul q')))
          (R.trans (R.sub_congr eB (R.trans (R.symm (FiniteRatio.mul_sub (p.sub q) p' q')) eC))
            (R.symm (FiniteRatio.mul_sub σ B (u.mul v))))
      R.trans (FiniteRatio.mul_sub_mul p p' q q') (R.trans (R.add_congr eA e)
        (R.trans (R.symm (R.mul_add σ A (B.sub (u.mul v))))
          (R.mul_congr (R.refl σ) (R.symm (R.add_assoc A B (u.mul v).neg)))))
    have inner : Equivalent ((p.mul q').sub (q.mul p')) (σ.mul (B.sub A)) :=
      have e : Equivalent (p.mul (q'.sub p')) (σ.mul A).neg :=
        R.trans (R.mul_congr (R.refl p) (R.symm (FiniteRatio.neg_sub p' q')))
          (R.trans (R.mul_neg p (p'.sub q')) (R.neg_congr eA))
      R.trans (FiniteRatio.mul_sub_mul p q' q p') (R.trans (R.add_congr e eB)
        (R.trans (R.add_comm (σ.mul A).neg (σ.mul B)) (R.symm (FiniteRatio.mul_sub σ B A))))
    have absOuter : Equivalent ((p.mul p').sub (q.mul q')).abs T.abs :=
      R.trans (FiniteRatio.abs_congr outer) (scale T)
    have absInner : Equivalent ((p.mul q').sub (q.mul p')).abs (B.sub A).abs :=
      R.trans (FiniteRatio.abs_congr inner) (scale (B.sub A))
    let D := fun x y x' y' : FiniteRatio => Le ((x.mul y).sub (x'.mul y')).abs M
    have flip : ∀ {x y x' y' : FiniteRatio}, D x y x' y' → D x' y' x y := fun {x y x' y'} h =>
      FiniteRatio.le_congr (FiniteRatio.abs_sub_comm (x.mul y) (x'.mul y')) (R.refl M) h
    have d1 : D p p' q q' := FiniteRatio.le_congr (R.symm absOuter) (R.refl M) absT
    have d2 : D p q' q p' := FiniteRatio.le_congr (R.symm absInner) (R.refl M) absBA
    have move : ∀ {x y x' y' x₁ y₁ x₂ y₂ : FiniteRatio},
        Eq x x₁ → Eq y y₁ → Eq x' x₂ → Eq y' y₂ →
        D x₁ y₁ x₂ y₂ → D x y x' y' := fun {x y x' _ _ y₁ x₂ y₂} e₁ e₂ e₃ e₄ h =>
      Eq.subst (motive := fun z => D x y x' z) e₄.symm
        (Eq.subst (motive := fun z => D x y z y₂) e₃.symm
          (Eq.subst (motive := fun z => D x z x₂ y₂) e₂.symm
            (Eq.subst (motive := fun z => D z y₁ x₂ y₂) e₁.symm h)))
    have upper : Le (width (mul I J)).abs M :=
      abs_width_mul_le_of_corners (fun x y x' y' hx hy hx' hy' =>
        (f.pairs x x' hx hx').elim
          (fun e => move (y := y) (y' := y') rfl rfl e.symm rfl
            (FiniteRatio.le_trans (FiniteRatio.le_congr
              (FiniteRatio.abs_congr (FiniteRatio.mul_sub x y y')) (R.refl A)
              (abs_mul_le (mem_end hx) (abs_sub_ends_le hy hy'))) AM))
          (fun hp => (g.pairs y y' hy hy').elim
            (fun e => move (x := x) (x' := x') rfl rfl rfl e.symm
              (FiniteRatio.le_trans (FiniteRatio.le_congr (FiniteRatio.abs_congr
                (R.trans (R.mul_comm y (x.sub x')) (FiniteRatio.sub_mul x x' y)))
                (R.refl B) (abs_mul_le (mem_end hy) (abs_sub_ends_le hx hx'))) BM))
            (fun hq => hp.elim
              (fun hp => hq.elim
                (fun hq => move hp.left hq.left hp.right hq.right d1)
                (fun hq => move hp.left hq.left hp.right hq.right d2))
              (fun hp => hq.elim
                (fun hq => move hp.left hq.left hp.right hq.right (flip d2))
                (fun hq => move hp.left hq.left hp.right hq.right (flip d1))))))
    have spread : ∀ {x y x' y'}, Mem x I → Mem y J → Mem x' I → Mem y' J →
        Le ((x.mul y).sub (x'.mul y')).abs (width (mul I J)) := fun {x y x' y'} hx hy hx' hy' =>
      have m := mul_between hx hy
      have m' := mul_between hx' hy'
      FiniteRatio.max_le (FiniteRatio.add_le_add m.right (FiniteRatio.neg_le_neg m'.left))
        (FiniteRatio.le_congr (R.symm (FiniteRatio.neg_sub (x.mul y) (x'.mul y'))) (R.refl _)
          (FiniteRatio.add_le_add m'.right (FiniteRatio.neg_le_neg m.left)))
    have reach : ∀ {z w}, Equivalent w (σ.mul z) → Le w.abs (width (mul I J)) →
        Le z (width (mul I J)) := fun {z _} e h =>
      FiniteRatio.le_trans (FiniteRatio.le_abs_self z)
        (FiniteRatio.le_congr (R.trans (FiniteRatio.abs_congr e) (scale z)) (R.refl _) h)
    FiniteRatio.le_antisymm (FiniteRatio.le_trans (FiniteRatio.le_abs_self _) upper)
      (FiniteRatio.max_le (FiniteRatio.max_le
        (reach (R.trans (R.symm (FiniteRatio.mul_sub p p' q')) eA)
          (spread f.left g.left f.left g.right))
        (reach (R.trans (R.symm (FiniteRatio.sub_mul p q p')) eB)
          (spread f.left g.left f.right g.left)))
        (reach outer (spread f.left g.left f.right g.right)))))))))

end Omega.RatioInterval
