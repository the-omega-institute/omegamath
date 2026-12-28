/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.PolynomialRoot

/-!
Omega original.

Three supplied rational intervals, one after the other, across which `x³ - t x² + e x - d` rises,
falls and rises through zero. For each choice of bisection levels the sum of the three intervals
meets `t`, the sum of their pairwise products meets `e` and their product meets `d`. No limit is
taken: the ratios that witness the overlap are endpoints of the intervals.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioInterval.Cubic

open Omega.Polynomial (Variables prove e0 e1 e2 e3 e4 e5)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)

private abbrev vars (t e d x y z : FiniteRatio) : Variables FiniteRatio :=
  .cons t (.cons e (.cons d (.cons x (.cons y (.cons z (Variables.nil rationalRing))))))

/-- The coefficients of `x³ - t x² + e x - d`. -/
def monic (t e d : FiniteRatio) : List FiniteRatio :=
  List.cons d.neg (List.cons e (List.cons t.neg (List.cons one List.nil)))

/-- The value of `x³ - t x² + e x - d`. -/
abbrev value (t e d x : FiniteRatio) : FiniteRatio := RatioPolynomial.value (monic t e d) x

/-- The list `monic t e d` evaluates to `((x x) x - t (x x)) + (e x - d)`. -/
theorem value_eq (t e d x : FiniteRatio) : Equivalent (value t e d x)
    ((((x.mul x).mul x).sub (t.mul (x.mul x))).add ((e.mul x).sub d)) :=
  prove rationalRing rationalRingLaws (vars t e d x zero zero)
    (.add (.neg e2) (.mul e3 (.add e1 (.mul e3 (.add (.neg e0)
      (.mul e3 (.add .one (.mul e3 .zero))))))))
    (.add (.sub (.mul (.mul e3 e3) e3) (.mul e0 (.mul e3 e3))) (.sub (.mul e1 e3) e2)) rfl

/-- The product of the three differences of `x`, `y` and `z`. -/
def spread (x y z : FiniteRatio) : FiniteRatio := ((y.sub x).mul (z.sub x)).mul (z.sub y)

private theorem combine {p q r p' q' r' a b c : FiniteRatio} (hp : Equivalent p p')
    (hq : Equivalent q q') (hr : Equivalent r r') :
    Equivalent (((p.mul a).add (q.mul b)).add (r.mul c))
      (((p'.mul a).add (q'.mul b)).add (r'.mul c)) :=
  FiniteRatio.add_congr (FiniteRatio.add_congr (FiniteRatio.mul_congr hp (equivalent_refl a))
    (FiniteRatio.mul_congr hq (equivalent_refl b))) (FiniteRatio.mul_congr hr (equivalent_refl c))

/-- The error of the sum of three ratios against `t` is a combination of the three values. -/
theorem sum_error (t e d x y z : FiniteRatio) :
    Equivalent ((((x.add y).add z).sub t).mul (spread x y z))
      ((((value t e d x).mul (z.sub y)).add ((value t e d y).neg.mul (z.sub x))).add
        ((value t e d z).mul (y.sub x))) :=
  equivalent_trans
    (prove rationalRing rationalRingLaws (vars t e d x y z)
      (.mul (.sub (.add (.add e3 e4) e5) e0) (.mul (.mul (.sub e4 e3) (.sub e5 e3)) (.sub e5 e4)))
      (.add (.add
        (.mul (.add (.sub (.mul (.mul e3 e3) e3) (.mul e0 (.mul e3 e3))) (.sub (.mul e1 e3) e2))
          (.sub e5 e4))
        (.mul (.neg (.add (.sub (.mul (.mul e4 e4) e4) (.mul e0 (.mul e4 e4)))
          (.sub (.mul e1 e4) e2))) (.sub e5 e3)))
        (.mul (.add (.sub (.mul (.mul e5 e5) e5) (.mul e0 (.mul e5 e5))) (.sub (.mul e1 e5) e2))
          (.sub e4 e3))) rfl)
    (equivalent_symm (combine (value_eq t e d x) (FiniteRatio.neg_congr (value_eq t e d y))
      (value_eq t e d z)))

/-- The error of the product of three ratios against `d` is a combination of the three values. -/
theorem product_error (t e d x y z : FiniteRatio) :
    Equivalent ((((x.mul y).mul z).sub d).mul (spread x y z))
      (((((value t e d x).mul (y.mul z)).mul (z.sub y)).add
        (((value t e d y).neg.mul (x.mul z)).mul (z.sub x))).add
          (((value t e d z).mul (x.mul y)).mul (y.sub x))) :=
  equivalent_trans
    (prove rationalRing rationalRingLaws (vars t e d x y z)
      (.mul (.sub (.mul (.mul e3 e4) e5) e2) (.mul (.mul (.sub e4 e3) (.sub e5 e3)) (.sub e5 e4)))
      (.add (.add
        (.mul (.mul (.add (.sub (.mul (.mul e3 e3) e3) (.mul e0 (.mul e3 e3)))
          (.sub (.mul e1 e3) e2)) (.mul e4 e5)) (.sub e5 e4))
        (.mul (.mul (.neg (.add (.sub (.mul (.mul e4 e4) e4) (.mul e0 (.mul e4 e4)))
          (.sub (.mul e1 e4) e2))) (.mul e3 e5)) (.sub e5 e3)))
        (.mul (.mul (.add (.sub (.mul (.mul e5 e5) e5) (.mul e0 (.mul e5 e5)))
          (.sub (.mul e1 e5) e2)) (.mul e3 e4)) (.sub e4 e3))) rfl)
    (equivalent_symm (combine
      (FiniteRatio.mul_congr (value_eq t e d x) (equivalent_refl _))
      (FiniteRatio.mul_congr (FiniteRatio.neg_congr (value_eq t e d y)) (equivalent_refl _))
      (FiniteRatio.mul_congr (value_eq t e d z) (equivalent_refl _))))

/-- The error of the sum of the pairwise products of three ratios against `e` is a combination of
the three values. -/
theorem pairs_error (t e d x y z : FiniteRatio) :
    Equivalent (((((x.mul y).add (x.mul z)).add (y.mul z)).sub e).mul (spread x y z))
      (((((value t e d x).mul (y.add z)).mul (z.sub y)).add
        (((value t e d y).neg.mul (x.add z)).mul (z.sub x))).add
          (((value t e d z).mul (x.add y)).mul (y.sub x))) :=
  equivalent_trans
    (prove rationalRing rationalRingLaws (vars t e d x y z)
      (.mul (.sub (.add (.add (.mul e3 e4) (.mul e3 e5)) (.mul e4 e5)) e1)
        (.mul (.mul (.sub e4 e3) (.sub e5 e3)) (.sub e5 e4)))
      (.add (.add
        (.mul (.mul (.add (.sub (.mul (.mul e3 e3) e3) (.mul e0 (.mul e3 e3)))
          (.sub (.mul e1 e3) e2)) (.add e4 e5)) (.sub e5 e4))
        (.mul (.mul (.neg (.add (.sub (.mul (.mul e4 e4) e4) (.mul e0 (.mul e4 e4)))
          (.sub (.mul e1 e4) e2))) (.add e3 e5)) (.sub e5 e3)))
        (.mul (.mul (.add (.sub (.mul (.mul e5 e5) e5) (.mul e0 (.mul e5 e5)))
          (.sub (.mul e1 e5) e2)) (.add e3 e4)) (.sub e4 e3))) rfl)
    (equivalent_symm (combine
      (FiniteRatio.mul_congr (value_eq t e d x) (equivalent_refl _))
      (FiniteRatio.mul_congr (FiniteRatio.neg_congr (value_eq t e d y)) (equivalent_refl _))
      (FiniteRatio.mul_congr (value_eq t e d z) (equivalent_refl _))))

private theorem nonneg_of_neg {x : FiniteRatio} (h : Le x.neg zero) : Le zero x :=
  FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (equivalent_refl _)
    (equivalent_symm FiniteRatio.neg_zero) h)

private theorem nonpos_of_neg {x : FiniteRatio} (h : Le zero x.neg) : Le x zero :=
  FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr
    (equivalent_symm FiniteRatio.neg_zero) (equivalent_refl _) h)

private theorem spread_pos {x y z : FiniteRatio} (l : Lt x y) (g : Lt y z) :
    Lt zero (spread x y z) :=
  FiniteRatio.mul_pos (FiniteRatio.mul_pos (FiniteRatio.sub_pos_iff.mpr l)
    (FiniteRatio.sub_pos_iff.mpr (FiniteRatio.lt_of_lt_of_le l g.left)))
    (FiniteRatio.sub_pos_iff.mpr g)

private theorem differences {x y z : FiniteRatio} (o : And (Lt x y) (Lt y z)) :
    And (Le zero (z.sub y)) (And (Le zero (z.sub x)) (Le zero (y.sub x))) :=
  And.intro (FiniteRatio.sub_nonneg_iff.mpr o.right.left)
    (And.intro (FiniteRatio.sub_nonneg_iff.mpr (FiniteRatio.le_trans o.left.left o.right.left))
      (FiniteRatio.sub_nonneg_iff.mpr o.left.left))

private theorem mul_nonpos {x y : FiniteRatio} (h : Le x zero) (g : Le zero y) :
    Le (x.mul y) zero :=
  FiniteRatio.le_congr (equivalent_refl _)
    (equivalent_trans (FiniteRatio.mul_comm zero y) (rationalRingLaws.mul_zero y))
    (FiniteRatio.mul_le_mul_of_nonneg_right g h)

private theorem combination_nonpos {p q r a b c : FiniteRatio} (hp : Le p zero) (hq : Le q zero)
    (hr : Le r zero) (ha : Le zero a) (hb : Le zero b) (hc : Le zero c) :
    Le (((p.mul a).add (q.mul b)).add (r.mul c)) zero :=
  FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.add_zero zero)
    (FiniteRatio.add_le_add (FiniteRatio.le_congr (equivalent_refl _)
      (rationalRingLaws.add_zero zero) (FiniteRatio.add_le_add (mul_nonpos hp ha)
        (mul_nonpos hq hb))) (mul_nonpos hr hc))

private theorem combination_nonneg {p q r a b c : FiniteRatio} (hp : Le zero p) (hq : Le zero q)
    (hr : Le zero r) (ha : Le zero a) (hb : Le zero b) (hc : Le zero c) :
    Le zero (((p.mul a).add (q.mul b)).add (r.mul c)) :=
  FiniteRatio.le_congr (rationalRingLaws.add_zero zero) (equivalent_refl _)
    (FiniteRatio.add_le_add (FiniteRatio.le_congr (rationalRingLaws.add_zero zero)
      (equivalent_refl _) (FiniteRatio.add_le_add (FiniteRatio.mul_nonneg hp ha)
        (FiniteRatio.mul_nonneg hq hb))) (FiniteRatio.mul_nonneg hr hc))

private theorem le_of_error {s t V N : FiniteRatio} (hV : Lt zero V)
    (e : Equivalent ((s.sub t).mul V) N) (h : Le N zero) : Le s t :=
  FiniteRatio.le_congr (equivalent_refl s) (rationalRingLaws.add_zero t)
    (FiniteRatio.sub_le_iff_le_add.mp (FiniteRatio.le_of_mul_le_mul_left hV
      (FiniteRatio.le_congr (equivalent_trans (equivalent_symm e) (FiniteRatio.mul_comm _ _))
        (equivalent_symm (rationalRingLaws.mul_zero V)) h)))

private theorem ge_of_error {s t V N : FiniteRatio} (hV : Lt zero V)
    (e : Equivalent ((s.sub t).mul V) N) (h : Le zero N) : Le t s :=
  FiniteRatio.sub_nonneg_iff.mp (FiniteRatio.le_of_mul_le_mul_left hV
    (FiniteRatio.le_congr (equivalent_symm (rationalRingLaws.mul_zero V))
      (equivalent_trans (equivalent_symm e) (FiniteRatio.mul_comm _ _)) h))

/-- If the values at `x < y < z` are at most, at least and at most zero, then `x + y + z ≤ t`. -/
theorem sum_le {t e d x y z : FiniteRatio} (l : Lt x y) (g : Lt y z)
    (hx : Le (value t e d x) zero) (hy : Le zero (value t e d y)) (hz : Le (value t e d z) zero) :
    Le ((x.add y).add z) t :=
  have n := differences (And.intro l g)
  le_of_error (spread_pos l g) (sum_error t e d x y z)
    (combination_nonpos hx (FiniteRatio.neg_nonpos hy) hz n.left n.right.left n.right.right)

/-- If the values at `x < y < z` are at least, at most and at least zero, then `t ≤ x + y + z`. -/
theorem le_sum {t e d x y z : FiniteRatio} (l : Lt x y) (g : Lt y z)
    (hx : Le zero (value t e d x)) (hy : Le (value t e d y) zero) (hz : Le zero (value t e d z)) :
    Le t ((x.add y).add z) :=
  have n := differences (And.intro l g)
  ge_of_error (spread_pos l g) (sum_error t e d x y z)
    (combination_nonneg hx (FiniteRatio.neg_nonneg hy) hz n.left n.right.left n.right.right)

/-- The values at `w < x < y < z` are never at least, at most, at least and at most zero in this
order. -/
theorem no_four_signs {t e d w x y z : FiniteRatio} (l : Lt w x) (m : Lt x y) (g : Lt y z)
    (hw : Le zero (value t e d w)) (hx : Le (value t e d x) zero) (hy : Le zero (value t e d y))
    (hz : Le (value t e d z) zero) : False :=
  have up := FiniteRatio.le_trans (sum_le m g hx hy hz) (le_sum l m hw hx hy)
  have wz : Lt w z := FiniteRatio.lt_of_lt_of_le l (FiniteRatio.le_trans m.left g.left)
  FiniteRatio.lt_iff_not_le.mp (FiniteRatio.lt_congr
    (equivalent_symm (rationalRingLaws.add_assoc w x y))
    (equivalent_trans (rationalRingLaws.add_comm z (x.add y)) (equivalent_refl _))
    (FiniteRatio.add_lt_add_of_lt_of_le wz (FiniteRatio.le_refl (x.add y)))) up

/-! ### Choosing endpoints with prescribed signs -/

/-- Some point of `I` gives `q` a value at most zero and some point a value at least zero. -/
private def Crosses (q : FiniteRatio → FiniteRatio) (I : RatioInterval) : Prop :=
  And (Exists (fun x => And (Mem x I) (Le (q x) zero)))
    (Exists (fun x => And (Mem x I) (Le zero (q x))))

/-- All ratios with the property have the same weak sign. -/
private def OneSign (T : FiniteRatio → Prop) : Prop :=
  Or (∀ s, T s → Le zero s) (∀ s, T s → Le s zero)

private theorem crosses_neg {q : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : Crosses q I) : Crosses (fun x => (q x).neg) I :=
  And.intro
    (h.right.elim (fun x g => Exists.intro x (And.intro g.left (FiniteRatio.neg_nonpos g.right))))
    (h.left.elim (fun x g => Exists.intro x (And.intro g.left (FiniteRatio.neg_nonneg g.right))))

private theorem crosses_of_rises {q : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (o : Ordered I) (h : Rises q I) : Crosses q I :=
  And.intro
    (Exists.intro I.lower (And.intro ((mem_iff_of_ordered o).mpr
      (And.intro (FiniteRatio.le_refl _) o)) h.left))
    (Exists.intro I.upper (And.intro ((mem_iff_of_ordered o).mpr
      (And.intro o (FiniteRatio.le_refl _))) h.right))

private theorem pick {q : FiniteRatio → FiniteRatio} {I : RatioInterval}
    {T : FiniteRatio → Prop} (h : Crosses q I) (g : OneSign T) :
    Exists (fun x => And (Mem x I) (∀ s, T s → Le ((q x).mul s) zero)) :=
  g.elim
    (fun g => h.left.elim (fun x hx => Exists.intro x (And.intro hx.left
      (fun s hs => mul_nonpos hx.right (g s hs)))))
    (fun g => h.right.elim (fun x hx => Exists.intro x (And.intro hx.left
      (fun s hs => FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero (q x))
        (FiniteRatio.mul_le_mul_of_nonneg_left hx.right (g s hs))))))

/-- The products of `x` with the ratios that have the property. -/
private def Scaled (x : FiniteRatio) (T : FiniteRatio → Prop) (s : FiniteRatio) : Prop :=
  Exists (fun y => And (T y) (Eq s (x.mul y)))

private theorem scaled_nonneg {x : FiniteRatio} {T : FiniteRatio → Prop} (hx : Le zero x)
    (g : OneSign T) : OneSign (Scaled x T) :=
  g.elim
    (fun g => Or.inl (fun _ hs => hs.elim (fun y hy => Eq.subst (motive := fun s => Le zero s)
      hy.right.symm (FiniteRatio.mul_nonneg hx (g y hy.left)))))
    (fun g => Or.inr (fun _ hs => hs.elim (fun y hy => Eq.subst (motive := fun s => Le s zero)
      hy.right.symm (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero x)
        (FiniteRatio.mul_le_mul_of_nonneg_left hx (g y hy.left))))))

private theorem scaled_nonpos {x : FiniteRatio} {T : FiniteRatio → Prop} (hx : Le x zero)
    (g : OneSign T) : OneSign (Scaled x T) :=
  g.elim
    (fun g => Or.inr (fun _ hs => hs.elim (fun y hy => Eq.subst (motive := fun s => Le s zero)
      hy.right.symm (mul_nonpos hx (g y hy.left)))))
    (fun g => Or.inl (fun _ hs => hs.elim (fun y hy => Eq.subst (motive := fun s => Le zero s)
      hy.right.symm (FiniteRatio.le_congr (rationalRingLaws.mul_zero x) (equivalent_refl _)
        (FiniteRatio.mul_le_mul_of_nonpos_left hx (g y hy.left))))))

private theorem scaled (x : FiniteRatio) {T : FiniteRatio → Prop} (g : OneSign T) :
    OneSign (Scaled x T) :=
  (FiniteRatio.le_total zero x).elim (fun h => scaled_nonneg h g) (fun h => scaled_nonpos h g)

private def Products (J K : RatioInterval) (s : FiniteRatio) : Prop :=
  Exists (fun y => And (Mem y J) (Scaled y (fun z => Mem z K) s))

private theorem products {J K : RatioInterval} (j : OneSign (fun y => Mem y J))
    (k : OneSign (fun z => Mem z K)) : OneSign (Products J K) :=
  j.elim
    (fun j => k.elim
      (fun k => Or.inl (fun _ hs => hs.elim (fun y hy => hy.right.elim (fun z hz =>
        Eq.subst (motive := fun s => Le zero s) hz.right.symm
          (FiniteRatio.mul_nonneg (j y hy.left) (k z hz.left))))))
      (fun k => Or.inr (fun _ hs => hs.elim (fun y hy => hy.right.elim (fun z hz =>
        Eq.subst (motive := fun s => Le s zero) hz.right.symm
          (FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero y)
            (FiniteRatio.mul_le_mul_of_nonneg_left (j y hy.left) (k z hz.left))))))))
    (fun j => k.elim
      (fun k => Or.inr (fun _ hs => hs.elim (fun y hy => hy.right.elim (fun z hz =>
        Eq.subst (motive := fun s => Le s zero) hz.right.symm
          (mul_nonpos (j y hy.left) (k z hz.left))))))
      (fun k => Or.inl (fun _ hs => hs.elim (fun y hy => hy.right.elim (fun z hz =>
        Eq.subst (motive := fun s => Le zero s) hz.right.symm
          (FiniteRatio.le_congr (rationalRingLaws.mul_zero y) (equivalent_refl _)
            (FiniteRatio.mul_le_mul_of_nonpos_left (j y hy.left) (k z hz.left))))))))

/-- Points of three intervals such that each value times the other two points is at most zero. -/
private structure Selection (p q r : FiniteRatio → FiniteRatio) (I J K : RatioInterval)
    (x y z : FiniteRatio) : Prop where
  first : Mem x I
  second : Mem y J
  third : Mem z K
  signFirst : Le ((p x).mul (y.mul z)) zero
  signSecond : Le ((q y).mul (x.mul z)) zero
  signThird : Le ((r z).mul (x.mul y)) zero

private theorem select {p q r : FiniteRatio → FiniteRatio} {I J K : RatioInterval}
    (hp : Crosses p I) (hq : Crosses q J) (hr : Crosses r K)
    (j : OneSign (fun y => Mem y J)) (k : OneSign (fun z => Mem z K)) :
    Exists (fun x => Exists (fun y => Exists (Selection p q r I J K x y))) :=
  (pick hp (products j k)).elim (fun x hx => (pick hq (scaled x k)).elim (fun y hy =>
    have one : OneSign (fun s => Eq s (x.mul y)) := (FiniteRatio.le_total zero (x.mul y)).elim
      (fun l => Or.inl (fun _ e => Eq.subst (motive := fun s => Le zero s) e.symm l))
      (fun l => Or.inr (fun _ e => Eq.subst (motive := fun s => Le s zero) e.symm l))
    (pick hr one).elim (fun z hz => Exists.intro x (Exists.intro y (Exists.intro z
      (Selection.mk hx.left hy.left hz.left
        (hx.right _ (Exists.intro y (And.intro hy.left (Exists.intro z
          (And.intro hz.left rfl)))))
        (hy.right _ (Exists.intro z (And.intro hz.left rfl)))
        (hz.right _ rfl)))))))

private theorem swap_mul {a x y : FiniteRatio} (h : Le (a.mul (x.mul y)) zero) :
    Le (a.mul (y.mul x)) zero :=
  FiniteRatio.le_congr (FiniteRatio.mul_congr (equivalent_refl a) (FiniteRatio.mul_comm x y))
    (equivalent_refl zero) h

private theorem one_sign_of_nonneg {I : RatioInterval} (o : Ordered I) (h : Le zero I.lower) :
    OneSign (fun x => Mem x I) :=
  Or.inl (fun _ m => FiniteRatio.le_trans h ((mem_iff_of_ordered o).mp m).left)

private theorem one_sign_of_nonpos {I : RatioInterval} (o : Ordered I) (h : Le I.upper zero) :
    OneSign (fun x => Mem x I) :=
  Or.inr (fun _ m => FiniteRatio.le_trans ((mem_iff_of_ordered o).mp m).right h)

private theorem select_apart {p q r : FiniteRatio → FiniteRatio} {I J K : RatioInterval}
    (oI : Ordered I) (oJ : Ordered J) (oK : Ordered K) (l : Lt I.upper J.lower)
    (g : Lt J.upper K.lower) (hp : Crosses p I) (hq : Crosses q J) (hr : Crosses r K) :
    Exists (fun x => Exists (fun y => Exists (Selection p q r I J K x y))) :=
  (FiniteRatio.lt_or_le zero I.upper).elim
    (fun s =>
      have j := FiniteRatio.le_trans s.left l.left
      select hp hq hr (one_sign_of_nonneg oJ j)
        (one_sign_of_nonneg oK (FiniteRatio.le_trans j (FiniteRatio.le_trans oJ g.left))))
    (fun s =>
      have i := one_sign_of_nonpos oI s
      (FiniteRatio.lt_or_le K.lower zero).elim
        (fun n =>
          have j := one_sign_of_nonpos oJ (FiniteRatio.le_trans g.left n.left)
          (select hr hp hq i j).elim (fun z h => h.elim (fun x h => h.elim (fun y h =>
            Exists.intro x (Exists.intro y (Exists.intro z (Selection.mk h.second h.third h.first
              (swap_mul h.signSecond) (swap_mul h.signThird) h.signFirst)))))))
        (fun n =>
          have k := one_sign_of_nonneg oK n
          (select hq hp hr i k).elim (fun y h => h.elim (fun x h => h.elim (fun z h =>
            Exists.intro x (Exists.intro y (Exists.intro z (Selection.mk h.second h.first h.third
              h.signSecond h.signFirst (swap_mul h.signThird)))))))))

/-! ### Three enclosures -/

/-- `I`, `J` and `K` are ordered and lie strictly one after the other, and `x³ - t x² + e x - d`
rises through zero across `I` and `K` and falls through zero across `J`. -/
structure Triple (t e d : FiniteRatio) (I J K : RatioInterval) : Prop where
  orderedFirst : Ordered I
  orderedSecond : Ordered J
  orderedThird : Ordered K
  apartFirst : Lt I.upper J.lower
  apartSecond : Lt J.upper K.lower
  risesFirst : Rises (value t e d) I
  fallsSecond : Rises (fun x => (value t e d x).neg) J
  risesThird : Rises (value t e d) K

section

variable {t e d : FiniteRatio} {I J K : RatioInterval} (h : Triple t e d I J K)
include h

/-- Every rational zero lies in one of the three closed intervals. In each of the four
complementary regions it would complete a forbidden sequence of signs +, −, +, −. -/
theorem Triple.mem_of_root {x : FiniteRatio} (root : Equivalent (value t e d x) zero) :
    Or (Mem x I) (Or (Mem x J) (Mem x K)) :=
  have pos := FiniteRatio.ge_of_equivalent root
  have neg := FiniteRatio.le_of_equivalent root
  have jl := nonneg_of_neg h.fallsSecond.left
  have ju := nonpos_of_neg h.fallsSecond.right
  have ij := FiniteRatio.lt_of_lt_of_le h.apartFirst h.orderedSecond
  have jk := FiniteRatio.lt_of_le_of_lt h.orderedSecond h.apartSecond
  have lower : Le I.lower x := FiniteRatio.le_stable (fun a =>
    no_four_signs (FiniteRatio.lt_iff_not_le.mpr a)
      (FiniteRatio.lt_of_le_of_lt h.orderedFirst h.apartFirst) jk
      pos h.risesFirst.left jl h.risesThird.left)
  have upper : Le x K.upper := FiniteRatio.le_stable (fun a =>
    no_four_signs ij (FiniteRatio.lt_of_lt_of_le h.apartSecond h.orderedThird)
      (FiniteRatio.lt_iff_not_le.mpr a) h.risesFirst.right ju h.risesThird.right neg)
  (FiniteRatio.lt_or_le I.upper x).elim
    (fun afterI =>
      have fromJ : Le J.lower x := FiniteRatio.le_stable (fun a =>
        no_four_signs afterI (FiniteRatio.lt_iff_not_le.mpr a) jk
          h.risesFirst.right neg jl h.risesThird.left)
      Or.inr ((FiniteRatio.lt_or_le J.upper x).elim
        (fun afterJ =>
          have fromK : Le K.lower x := FiniteRatio.le_stable (fun a =>
            no_four_signs ij afterJ (FiniteRatio.lt_iff_not_le.mpr a)
              h.risesFirst.right ju pos h.risesThird.left)
          Or.inr ((mem_iff_of_ordered h.orderedThird).mpr (And.intro fromK upper)))
        (fun beforeJ => Or.inl ((mem_iff_of_ordered h.orderedSecond).mpr
          (And.intro fromJ beforeJ)))))
    (fun beforeI => Or.inl ((mem_iff_of_ordered h.orderedFirst).mpr (And.intro lower beforeI)))

private theorem Triple.order {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J) (hz : Mem z K) :
    And (Lt x y) (Lt y z) :=
  have mx := (mem_iff_of_ordered h.orderedFirst).mp hx
  have my := (mem_iff_of_ordered h.orderedSecond).mp hy
  have mz := (mem_iff_of_ordered h.orderedThird).mp hz
  And.intro (FiniteRatio.lt_of_le_of_lt mx.right (FiniteRatio.lt_of_lt_of_le h.apartFirst my.left))
    (FiniteRatio.lt_of_le_of_lt my.right (FiniteRatio.lt_of_lt_of_le h.apartSecond mz.left))

/-- The sum of the three enclosures meets `t`. -/
theorem Triple.overlap_add : Overlap (add (add I J) K) (point t) :=
  have low := fun {T : RatioInterval} (o : Ordered T) =>
    (mem_iff_of_ordered o).mpr (And.intro (FiniteRatio.le_refl _) o)
  have high := fun {T : RatioInterval} (o : Ordered T) =>
    (mem_iff_of_ordered o).mpr (And.intro o (FiniteRatio.le_refl _))
  have a := h.order (low h.orderedFirst) (low h.orderedSecond) (low h.orderedThird)
  have b := h.order (high h.orderedFirst) (high h.orderedSecond) (high h.orderedThird)
  And.intro
    (sum_le a.left a.right h.risesFirst.left (nonneg_of_neg h.fallsSecond.left) h.risesThird.left)
    (le_sum b.left b.right h.risesFirst.right (nonpos_of_neg h.fallsSecond.right)
      h.risesThird.right)

omit h in
private theorem product_between {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J)
    (hz : Mem z K) : And (Le (mul (mul I J) K).lower ((x.mul y).mul z))
      (Le ((x.mul y).mul z) (mul (mul I J) K).upper) :=
  mul_between (mem_iff.mpr (Or.inl (mul_between hx hy))) hz

/-- The product of the three enclosures meets `d`. -/
theorem Triple.overlap_mul : Overlap (mul (mul I J) K) (point d) :=
  have cI := crosses_of_rises h.orderedFirst h.risesFirst
  have cJ := crosses_of_rises h.orderedSecond h.fallsSecond
  have cK := crosses_of_rises h.orderedThird h.risesThird
  have back : ∀ {p s : FiniteRatio}, Le (p.neg.mul s) zero → Le zero (p.mul s) := fun g =>
    FiniteRatio.le_of_neg_le_neg (FiniteRatio.le_congr (FiniteRatio.neg_mul _ _)
      (equivalent_symm FiniteRatio.neg_zero) g)
  And.intro
    ((select_apart h.orderedFirst h.orderedSecond h.orderedThird h.apartFirst h.apartSecond
      cI cJ cK).elim (fun _ s => s.elim (fun _ s => s.elim (fun _ s =>
        have o := h.order s.first s.second s.third
        have n := differences o
        FiniteRatio.le_trans (product_between s.first s.second s.third).left
          (le_of_error (spread_pos o.left o.right) (product_error t e d _ _ _)
            (combination_nonpos s.signFirst s.signSecond s.signThird
              n.left n.right.left n.right.right))))))
    ((select_apart h.orderedFirst h.orderedSecond h.orderedThird h.apartFirst h.apartSecond
      (crosses_neg cI) (crosses_neg cJ) (crosses_neg cK)).elim (fun _ s => s.elim (fun _ s =>
        s.elim (fun _ s =>
          have o := h.order s.first s.second s.third
          have n := differences o
          FiniteRatio.le_trans
            (ge_of_error (spread_pos o.left o.right) (product_error t e d _ _ _)
              (combination_nonneg (back s.signFirst) (back s.signSecond) (back s.signThird)
                n.left n.right.left n.right.right))
            (product_between s.first s.second s.third).right))))

/-- The interval value of `x³ - t x² + e x - d` on each of the three enclosures contains zero. -/
theorem Triple.zero_mem : And (Mem zero (RatioPolynomial.horner (monic t e d) I))
    (And (Mem zero (RatioPolynomial.horner (monic t e d) J))
      (Mem zero (RatioPolynomial.horner (monic t e d) K))) :=
  And.intro (zero_mem_horner (Or.inl h.risesFirst))
    (And.intro (zero_mem_horner (signChange_of_neg h.fallsSecond))
      (zero_mem_horner (Or.inl h.risesThird)))

omit h in
private theorem pairs_between {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J)
    (hz : Mem z K) :
    And (Le (add (add (mul I J) (mul I K)) (mul J K)).lower
        (((x.mul y).add (x.mul z)).add (y.mul z)))
      (Le (((x.mul y).add (x.mul z)).add (y.mul z))
        (add (add (mul I J) (mul I K)) (mul J K)).upper) :=
  have a := mul_between hx hy
  have b := mul_between hx hz
  have c := mul_between hy hz
  And.intro (FiniteRatio.add_le_add (FiniteRatio.add_le_add a.left b.left) c.left)
    (FiniteRatio.add_le_add (FiniteRatio.add_le_add a.right b.right) c.right)

private theorem Triple.pairs_lower {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J)
    (hz : Mem z K) (sx : Le ((value t e d x).mul (y.add z)) zero)
    (sy : Le ((value t e d y).neg.mul (x.add z)) zero)
    (sz : Le ((value t e d z).mul (x.add y)) zero) :
    Le (add (add (mul I J) (mul I K)) (mul J K)).lower e :=
  have o := h.order hx hy hz
  have n := differences o
  FiniteRatio.le_trans (pairs_between hx hy hz).left
    (le_of_error (spread_pos o.left o.right) (pairs_error t e d x y z)
      (combination_nonpos sx sy sz n.left n.right.left n.right.right))

private theorem Triple.pairs_upper {x y z : FiniteRatio} (hx : Mem x I) (hy : Mem y J)
    (hz : Mem z K) (sx : Le zero ((value t e d x).mul (y.add z)))
    (sy : Le zero ((value t e d y).neg.mul (x.add z)))
    (sz : Le zero ((value t e d z).mul (x.add y))) :
    Le e (add (add (mul I J) (mul I K)) (mul J K)).upper :=
  have o := h.order hx hy hz
  have n := differences o
  FiniteRatio.le_trans
    (ge_of_error (spread_pos o.left o.right) (pairs_error t e d x y z)
      (combination_nonneg sx sy sz n.left n.right.left n.right.right))
    (pairs_between hx hy hz).right

/-- The sum of the three pairwise products of the enclosures meets `e`. -/
theorem Triple.overlap_pairs : Overlap (add (add (mul I J) (mul I K)) (mul J K)) (point e) :=
  have low := fun {T : RatioInterval} (o : Ordered T) =>
    (mem_iff_of_ordered o).mpr (And.intro (FiniteRatio.le_refl _) o)
  have high := fun {T : RatioInterval} (o : Ordered T) =>
    (mem_iff_of_ordered o).mpr (And.intro o (FiniteRatio.le_refl _))
  have l1 := low h.orderedFirst
  have l2 := low h.orderedSecond
  have l3 := low h.orderedThird
  have u1 := high h.orderedFirst
  have u2 := high h.orderedSecond
  have u3 := high h.orderedThird
  have p1 := h.risesFirst
  have p2 := h.fallsSecond
  have p3 := h.risesThird
  have mono := fun {a b c : FiniteRatio} (g : Le b c) => FiniteRatio.add_le_add_left g a
  have monoLeft := fun {a b c : FiniteRatio} (g : Le a b) => FiniteRatio.add_le_add_right g c
  have nn := fun {a s : FiniteRatio} (x : Le a zero) (y : Le s zero) =>
    FiniteRatio.le_congr (rationalRingLaws.mul_zero a) (equivalent_refl (a.mul s))
      (FiniteRatio.mul_le_mul_of_nonpos_left x y)
  have pn := fun {a s : FiniteRatio} (x : Le zero a) (y : Le s zero) =>
    FiniteRatio.le_congr (equivalent_refl (a.mul s)) (rationalRingLaws.mul_zero a)
      (FiniteRatio.mul_le_mul_of_nonneg_left x y)
  And.intro
    ((FiniteRatio.le_total zero (I.lower.add J.lower)).elim
      (fun a =>
        have b := FiniteRatio.le_trans a (mono (h.order l1 l2 l3).right.left)
        h.pairs_lower l1 l2 l3
          (mul_nonpos p1.left (FiniteRatio.le_trans b (monoLeft (h.order l1 l2 l3).left.left)))
          (mul_nonpos p2.left b) (mul_nonpos p3.left a))
      (fun a => (FiniteRatio.le_total (J.upper.add K.upper) zero).elim
        (fun b =>
          have c := FiniteRatio.le_trans (monoLeft (h.order u1 u2 u3).left.left) b
          h.pairs_lower u1 u2 u3 (pn p1.right b) (pn p2.right c)
            (pn p3.right (FiniteRatio.le_trans (mono (h.order u1 u2 u3).right.left) c)))
        (fun b => (FiniteRatio.le_total zero (I.lower.add K.upper)).elim
          (fun c => h.pairs_lower l1 l2 u3
            (mul_nonpos p1.left (FiniteRatio.le_trans c (monoLeft (h.order l1 l2 u3).left.left)))
            (mul_nonpos p2.left c) (pn p3.right a))
          (fun c => h.pairs_lower l1 u2 u3 (mul_nonpos p1.left b) (pn p2.right c)
            (pn p3.right (FiniteRatio.le_trans (mono (h.order l1 u2 u3).right.left) c))))))
    ((FiniteRatio.le_total zero (I.upper.add J.upper)).elim
      (fun a =>
        have b := FiniteRatio.le_trans a (mono (h.order u1 u2 u3).right.left)
        h.pairs_upper u1 u2 u3
          (FiniteRatio.mul_nonneg p1.right
            (FiniteRatio.le_trans b (monoLeft (h.order u1 u2 u3).left.left)))
          (FiniteRatio.mul_nonneg p2.right b) (FiniteRatio.mul_nonneg p3.right a))
      (fun a => (FiniteRatio.le_total (J.lower.add K.lower) zero).elim
        (fun b =>
          have c := FiniteRatio.le_trans (monoLeft (h.order l1 l2 l3).left.left) b
          h.pairs_upper l1 l2 l3 (nn p1.left b) (nn p2.left c)
            (nn p3.left (FiniteRatio.le_trans (mono (h.order l1 l2 l3).right.left) c)))
        (fun b => (FiniteRatio.le_total zero (I.upper.add K.lower)).elim
          (fun c => h.pairs_upper u1 u2 l3
            (FiniteRatio.mul_nonneg p1.right
              (FiniteRatio.le_trans c (monoLeft (h.order u1 u2 l3).left.left)))
            (FiniteRatio.mul_nonneg p2.right c) (nn p3.left a))
          (fun c => h.pairs_upper u1 l2 l3 (FiniteRatio.mul_nonneg p1.right b) (nn p2.left c)
            (nn p3.left (FiniteRatio.le_trans (mono (h.order u1 l2 l3).right.left) c))))))

/-- Bisecting the three enclosures, each to any level, gives three enclosures again. -/
theorem Triple.bisect (i j k : Nat) : Triple t e d (Sequence.bisect (value t e d) I i)
    (Sequence.bisect (fun x => (value t e d x).neg) J j) (Sequence.bisect (value t e d) K k) :=
  have a := Sequence.bisect_inside (value t e d) h.orderedFirst i
  have b := Sequence.bisect_inside (fun x => (value t e d x).neg) h.orderedSecond j
  have c := Sequence.bisect_inside (value t e d) h.orderedThird k
  Triple.mk (Sequence.ordered_bisect _ h.orderedFirst i)
    (Sequence.ordered_bisect _ h.orderedSecond j) (Sequence.ordered_bisect _ h.orderedThird k)
    (FiniteRatio.lt_of_le_of_lt a.right (FiniteRatio.lt_of_lt_of_le h.apartFirst b.left))
    (FiniteRatio.lt_of_le_of_lt b.right (FiniteRatio.lt_of_lt_of_le h.apartSecond c.left))
    (Sequence.rises_bisect h.risesFirst i) (Sequence.rises_bisect h.fallsSecond j)
    (Sequence.rises_bisect h.risesThird k)

omit h in
private theorem overlap_of_not {S T : RatioInterval} (a : Not (Lt S.upper T.lower))
    (b : Not (Lt T.upper S.lower)) : Overlap S T :=
  And.intro ((FiniteRatio.lt_or_le T.upper S.lower).elim (fun l => False.elim (b l)) (fun l => l))
    ((FiniteRatio.lt_or_le S.upper T.lower).elim (fun l => False.elim (a l)) (fun l => l))

/-- Two intervals inside the first enclosure across which the polynomial rises through zero
overlap. The second and the third enclosure replace a condition on the derivative. -/
theorem Triple.overlap_first {S T : RatioInterval} (oS : Ordered S) (oT : Ordered T)
    (iS : Inside S I) (iT : Inside T I) (rS : Rises (value t e d) S) (rT : Rises (value t e d) T) :
    Overlap S T :=
  have apart : ∀ {S T : RatioInterval}, Ordered T → Inside T I → Rises (value t e d) S →
      Rises (value t e d) T → Not (Lt S.upper T.lower) := fun oT iT rS rT l =>
    no_four_signs l (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans oT iT.right) h.apartFirst)
      (FiniteRatio.lt_of_le_of_lt h.orderedSecond h.apartSecond) rS.right rT.left
      (nonneg_of_neg h.fallsSecond.left) h.risesThird.left
  overlap_of_not (apart oT iT rS rT) (apart oS iS rT rS)

/-- Two intervals inside the second enclosure across which the polynomial falls through zero
overlap. -/
theorem Triple.overlap_second {S T : RatioInterval} (oS : Ordered S) (oT : Ordered T)
    (iS : Inside S J) (iT : Inside T J) (fS : Rises (fun x => (value t e d x).neg) S)
    (fT : Rises (fun x => (value t e d x).neg) T) : Overlap S T :=
  have apart : ∀ {S T : RatioInterval}, Ordered S → Ordered T → Inside S J → Inside T J →
      Rises (fun x => (value t e d x).neg) S → Rises (fun x => (value t e d x).neg) T →
      Not (Lt S.upper T.lower) := fun oS oT iS iT fS fT l =>
    no_four_signs (FiniteRatio.lt_of_lt_of_le h.apartFirst (FiniteRatio.le_trans iS.left oS)) l
      (FiniteRatio.lt_of_le_of_lt (FiniteRatio.le_trans oT iT.right) h.apartSecond)
      h.risesFirst.right (nonpos_of_neg fS.right) (nonneg_of_neg fT.left) h.risesThird.left
  overlap_of_not (apart oS oT iS iT fS fT) (apart oT oS iT iS fT fS)

/-- Two intervals inside the third enclosure across which the polynomial rises through zero
overlap. -/
theorem Triple.overlap_third {S T : RatioInterval} (oS : Ordered S) (oT : Ordered T)
    (iS : Inside S K) (iT : Inside T K) (rS : Rises (value t e d) S) (rT : Rises (value t e d) T) :
    Overlap S T :=
  have apart : ∀ {S T : RatioInterval}, Ordered S → Inside S K → Rises (value t e d) S →
      Rises (value t e d) T → Not (Lt S.upper T.lower) := fun oS iS rS rT l =>
    no_four_signs (FiniteRatio.lt_of_lt_of_le h.apartFirst h.orderedSecond)
      (FiniteRatio.lt_of_lt_of_le h.apartSecond (FiniteRatio.le_trans iS.left oS)) l
      h.risesFirst.right (nonpos_of_neg h.fallsSecond.right) rS.right rT.left
  overlap_of_not (apart oS iS rS rT) (apart oT iT rT rS)

end

end Omega.RatioInterval.Cubic
