/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Dichotomy
public import OmegaInit.Data.List.Lemmas

/-!
Omega original.

From a finite increasing sequence of rational points to the intervals that isolate the roots. On
each piece between neighbouring points a polynomial or its derivative keeps a positive distance from
zero. Points at which the polynomial is zero are left out, and a piece between the remaining
neighbours is kept when the polynomial has opposite strict signs at its ends. The kept intervals lie
strictly one after the other, the derivative keeps a positive distance from zero on each of them,
and outside of them the polynomial keeps a positive distance from zero.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one min max)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem Inside Ordered AvoidsZero StrictlyIncreasing StrictlyDecreasing
  mem_iff_of_ordered mem_lower mem_upper)

/-! ### Distance from zero -/

/-- On the rational points of `I`, `f` is at least some positive number, or at most the negative of
some positive number. -/
def Away (f : FiniteRatio → FiniteRatio) (I : RatioInterval) : Prop :=
  Exists (fun c => And (Lt zero c)
    (Or (∀ z, Mem z I → Le c (f z)) (∀ z, Mem z I → Le (f z) c.neg)))

/-- If the interval value of `p` avoids zero on `I`, then `p` keeps a positive distance from zero on
`I`. -/
theorem away_of_avoidsZero (p : List FiniteRatio) {I : RatioInterval}
    (h : AvoidsZero (horner p I)) : Away (value p) I :=
  have range := fun z (hz : Mem z I) =>
    (mem_iff_of_ordered (ordered_horner p I)).mp (value_mem_horner p hz)
  h.elim
    (fun g => Exists.intro _ (And.intro g.left (Or.inl (fun z hz => (range z hz).left))))
    (fun g => Exists.intro _ (And.intro (FiniteRatio.neg_pos_of_neg g.right)
      (Or.inr (fun z hz => FiniteRatio.le_congr (equivalent_refl _)
        (equivalent_symm (FiniteRatio.neg_neg _)) (range z hz).right))))

/-- A function at a positive distance from zero on `I` has absolute value at least some positive
number on `I`. -/
theorem Away.abs {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : Away f I) :
    Exists (fun c => And (Lt zero c) (∀ z, Mem z I → Le c (f z).abs)) :=
  h.elim (fun c hc => Exists.intro c (And.intro hc.left (fun z hz => hc.right.elim
    (fun g => FiniteRatio.le_trans (g z hz) (FiniteRatio.le_abs_self _))
    (fun g => FiniteRatio.le_trans (FiniteRatio.le_congr (FiniteRatio.neg_neg c)
      (equivalent_refl _) (FiniteRatio.neg_le_neg (g z hz))) (FiniteRatio.neg_le_abs _)))))

/-- At the rational points of `I`, `f` is positive everywhere or negative everywhere. -/
theorem Away.sign {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : Away f I) :
    Or (∀ z, Mem z I → Lt zero (f z)) (∀ z, Mem z I → Lt (f z) zero) :=
  h.elim (fun c hc => hc.right.elim
    (fun g => Or.inl (fun z hz => FiniteRatio.lt_of_lt_of_le hc.left (g z hz)))
    (fun g => Or.inr (fun z hz => FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_of_lt_of_le hc.left
      (FiniteRatio.le_congr (FiniteRatio.neg_neg c) (equivalent_refl _)
        (FiniteRatio.neg_le_neg (g z hz)))))))

/-- A strict change of sign excludes a positive distance from zero. -/
theorem Away.not_change {f : FiniteRatio → FiniteRatio} {I : RatioInterval} (h : Away f I)
    (g : StrictSignChange f I) : False :=
  have clash : ∀ {x}, Lt zero x → Lt x zero → False := fun p n => lt_iff_not_le.mp p n.left
  h.sign.elim
    (fun p => g.elim (fun s => clash (p _ (mem_lower I)) s.left)
      (fun s => clash (p _ (mem_upper I)) s.right))
    (fun n => g.elim (fun s => clash s.right (n _ (mem_upper I)))
      (fun s => clash s.left (n _ (mem_lower I))))

/-- Two intervals with a common point: a function at a positive distance from zero on both is so on
their union. -/
theorem Away.glue {f : FiniteRatio → FiniteRatio} {a b b' c : FiniteRatio}
    (h : Away f ⟨a, b⟩) (g : Away f ⟨b', c⟩) (ab : Le a b) (hb : Le b' b) (bc : Le b c) :
    Away f ⟨a, c⟩ :=
  have first := fun z => mem_iff_of_ordered (I := ⟨a, b⟩) (x := z) ab
  have second := fun z =>
    mem_iff_of_ordered (I := ⟨b', c⟩) (x := z) (FiniteRatio.le_trans hb bc)
  have common : And (Mem b ⟨a, b⟩) (Mem b ⟨b', c⟩) :=
    And.intro ((first b).mpr (And.intro ab (FiniteRatio.le_refl b)))
      ((second b).mpr (And.intro hb bc))
  have split : ∀ z, Mem z ⟨a, c⟩ → Or (Mem z ⟨a, b⟩) (Mem z ⟨b', c⟩) := fun z hz =>
    have m := (mem_iff_of_ordered (I := ⟨a, c⟩) (FiniteRatio.le_trans ab bc)).mp hz
    (FiniteRatio.le_total z b).elim (fun l => Or.inl ((first z).mpr (And.intro m.left l)))
      (fun l => Or.inr ((second z).mpr (And.intro (FiniteRatio.le_trans hb l) m.right)))
  have clash : ∀ {s t x : FiniteRatio}, Lt zero s → Lt zero t → Le s x → Le x t.neg → False :=
    fun hs ht l m => lt_iff_not_le.mp hs (FiniteRatio.le_trans l (FiniteRatio.le_trans m
      (FiniteRatio.neg_nonpos ht.left)))
  h.elim (fun s hs => g.elim (fun t ht =>
    Exists.intro (min s t) (And.intro
      (FiniteRatio.min_elim (fun m => Lt zero m) hs.left ht.left)
      (hs.right.elim
        (fun p => ht.right.elim
          (fun q => Or.inl (fun z hz => (split z hz).elim
            (fun m => FiniteRatio.le_trans (FiniteRatio.min_le_left s t) (p z m))
            (fun m => FiniteRatio.le_trans (FiniteRatio.min_le_right s t) (q z m))))
          (fun q => False.elim (clash hs.left ht.left (p b common.left) (q b common.right))))
        (fun p => ht.right.elim
          (fun q => False.elim (clash ht.left hs.left (q b common.right) (p b common.left)))
          (fun q => Or.inr (fun z hz => (split z hz).elim
            (fun m => FiniteRatio.le_trans (p z m)
              (FiniteRatio.neg_le_neg (FiniteRatio.min_le_left s t)))
            (fun m => FiniteRatio.le_trans (q z m)
              (FiniteRatio.neg_le_neg (FiniteRatio.min_le_right s t))))))))))

/-- Where the derivative keeps a positive distance from zero, the polynomial is strictly monotone at
the rational points. -/
theorem strictlyMonotone_of_away (q : List FiniteRatio) {I : RatioInterval}
    (h : Away (value (derivative q)) I) :
    Or (StrictlyIncreasing (value q) I) (StrictlyDecreasing (value q) I) :=
  h.sign.elim (fun g => Or.inl (strictlyIncreasing_of_derivativeAt_pos q g))
    (fun g => Or.inr (strictlyDecreasing_of_derivativeAt_neg q g))

/-- On `I` the polynomial or its derivative keeps a positive distance from zero. -/
def Tame (q : List FiniteRatio) (I : RatioInterval) : Prop :=
  Or (Away (value q) I) (Away (value (derivative q)) I)

/-- If the interval value of `q` or that of its derivative avoids zero, then `q` or its derivative
keeps a positive distance from zero. -/
theorem EitherAvoidsZero.tame {q : List FiniteRatio} {I : RatioInterval}
    (h : EitherAvoidsZero q I) : Tame q I :=
  h.elim (fun g => Or.inl (away_of_avoidsZero q g))
    (fun g => Or.inr (away_of_avoidsZero (derivative q) g))

/-! ### Signs at the ends -/

private theorem pos_or_neg {x : FiniteRatio} (h : Not (Equivalent x zero)) :
    Or (Lt zero x) (Lt x zero) :=
  (FiniteRatio.lt_or_le zero x).elim (fun l => Or.inl l)
    (fun l => Or.inr (And.intro l h))

/-- Both values are positive or both are negative. -/
private def SameSign (x y : FiniteRatio) : Prop :=
  Or (And (Lt zero x) (Lt zero y)) (And (Lt x zero) (Lt y zero))

private theorem mul_pos_of_neg {x y : FiniteRatio} (hx : Lt x zero) (hy : Lt y zero) :
    Lt zero (x.mul y) :=
  FiniteRatio.lt_congr (equivalent_refl _)
    (equivalent_trans (FiniteRatio.neg_mul x y.neg)
      (equivalent_trans (FiniteRatio.neg_congr (FiniteRatio.mul_neg x y)) (FiniteRatio.neg_neg _)))
    (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg hx) (FiniteRatio.neg_pos_of_neg hy))

private theorem neg_mul_pos {x y : FiniteRatio} (hx : Lt x zero) (hy : Lt zero y) :
    Lt zero (x.mul y).neg :=
  FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.neg_mul x y)
    (FiniteRatio.mul_pos (FiniteRatio.neg_pos_of_neg hx) hy)

private theorem change_elim {A : Type u} {f : FiniteRatio → FiniteRatio} {a b : FiniteRatio}
    (ha : Not (Equivalent (f a) zero)) (hb : Not (Equivalent (f b) zero)) {u v : A}
    (P : A → Prop) (h : StrictSignChange f ⟨a, b⟩ → P u) (g : SameSign (f a) (f b) → P v) :
    P (ifPos ((f a).mul (f b)).neg u v) :=
  have swap := FiniteRatio.neg_congr (FiniteRatio.mul_comm (f b) (f a))
  ifPos_elim _ P
    (fun pos =>
      have no : Not (Lt zero ((f a).mul (f b))) := fun l =>
        lt_iff_not_le.mp pos (FiniteRatio.neg_nonpos l.left)
      (pos_or_neg ha).elim
        (fun p => (pos_or_neg hb).elim (fun q => False.elim (no (FiniteRatio.mul_pos p q)))
          (fun q => h (Or.inr (And.intro p q))))
        (fun p => (pos_or_neg hb).elim (fun q => h (Or.inl (And.intro p q)))
          (fun q => False.elim (no (mul_pos_of_neg p q)))))
    (fun nonpos => (pos_or_neg ha).elim
      (fun p => (pos_or_neg hb).elim (fun q => g (Or.inl (And.intro p q)))
        (fun q => False.elim (lt_iff_not_le.mp (FiniteRatio.lt_congr (equivalent_refl _) swap
          (neg_mul_pos q p)) nonpos)))
      (fun p => (pos_or_neg hb).elim
        (fun q => False.elim (lt_iff_not_le.mp (neg_mul_pos p q) nonpos))
        (fun q => g (Or.inr (And.intro p q)))))

/-- With the same strict sign at both ends of a piece, the polynomial keeps a positive distance from
zero on the whole piece. -/
private theorem away_of_same_sign {q : List FiniteRatio} {a b : FiniteRatio} (ab : Le a b)
    (t : Tame q ⟨a, b⟩) (s : SameSign (value q a) (value q b)) : Away (value q) ⟨a, b⟩ :=
  t.elim (fun h => h) (fun h =>
    have ma : Mem a ⟨a, b⟩ := mem_lower ⟨a, b⟩
    have mb : Mem b ⟨a, b⟩ := mem_upper ⟨a, b⟩
    have between : ∀ z, Mem z ⟨a, b⟩ → Mem (value q z) ⟨value q a, value q b⟩ := fun z hz =>
      have m := (mem_iff_of_ordered (I := ⟨a, b⟩) ab).mp hz
      (strictlyMonotone_of_away q h).elim
        (fun inc => RatioInterval.mem_iff.mpr (Or.inl (And.intro ((inc a z ma hz).mp m.left)
          ((inc z b hz mb).mp m.right))))
        (fun dec => RatioInterval.mem_iff.mpr (Or.inr (And.intro ((dec z b hz mb).mp m.right)
          ((dec a z ma hz).mp m.left))))
    s.elim
      (fun p => Exists.intro _ (And.intro
        (FiniteRatio.min_elim (fun m => Lt zero m) p.left p.right)
        (Or.inl (fun z hz => (between z hz).left))))
      (fun n => Exists.intro (max (value q a) (value q b)).neg (And.intro
        (FiniteRatio.neg_pos_of_neg (FiniteRatio.max_elim (fun m => Lt m zero) n.left n.right))
        (Or.inr (fun z hz => FiniteRatio.le_congr (equivalent_refl _)
          (equivalent_symm (FiniteRatio.neg_neg _)) (between z hz).right)))))

private theorem no_turn {f : FiniteRatio → FiniteRatio} {K I J : RatioInterval}
    (inc : StrictlyIncreasing f K) (oI : Ordered I) (oJ : Ordered J) (i : Mem I.lower K)
    (i' : Mem I.upper K) (j : Mem J.lower K) (j' : Mem J.upper K)
    (meet : Equivalent (f I.upper) (f J.lower)) (hI : StrictSignChange f I)
    (hJ : StrictSignChange f J) : False :=
  have clash : ∀ {x y}, Le x y → Lt zero x → Lt y zero → False := fun l p n =>
    lt_iff_not_le.mp p (FiniteRatio.le_trans l n.left)
  hI.elim
    (fun s => hJ.elim
      (fun t => clash (FiniteRatio.le_of_equivalent meet) s.right t.left)
      (fun t => clash ((inc _ _ j j').mp oJ) t.left t.right))
    (fun s => clash ((inc _ _ i i').mp oI) s.left s.right)

private theorem StrictSignChange.neg {f : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (h : StrictSignChange f I) : StrictSignChange (fun x => (f x).neg) I :=
  have up : ∀ {x}, Lt zero x → Lt x.neg FiniteRatio.zero := fun {x} l =>
    FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _)
      (equivalent_symm (FiniteRatio.neg_neg x)) l)
  h.elim (fun s => Or.inr (And.intro (FiniteRatio.neg_pos_of_neg s.left) (up s.right)))
    (fun s => Or.inl (And.intro (up s.left) (FiniteRatio.neg_pos_of_neg s.right)))

/-! ### Crossings -/

/-- `I` is ordered, `q` changes sign strictly across `I`, and the derivative of `q` keeps a positive
distance from zero on `I`. -/
structure Crossing (q : List FiniteRatio) (I : RatioInterval) : Prop where
  ordered : Ordered I
  change : StrictSignChange (value q) I
  slope : Away (value (derivative q)) I

/-- Two crossings cannot share an endpoint. -/
theorem Crossing.not_adjacent {q : List FiniteRatio} {I J : RatioInterval} (hI : Crossing q I)
    (hJ : Crossing q J) (e : Equivalent I.upper J.lower) : False :=
  have le : Le I.upper J.upper := FiniteRatio.le_trans (FiniteRatio.le_of_equivalent e) hJ.ordered
  have slope : Away (value (derivative q)) ⟨I.lower, J.upper⟩ :=
    hI.slope.glue hJ.slope hI.ordered (FiniteRatio.ge_of_equivalent e) le
  have mem := fun z =>
    mem_iff_of_ordered (I := ⟨I.lower, J.upper⟩) (x := z) (FiniteRatio.le_trans hI.ordered le)
  have i : Mem I.lower ⟨I.lower, J.upper⟩ := mem_lower ⟨I.lower, J.upper⟩
  have j' : Mem J.upper ⟨I.lower, J.upper⟩ := mem_upper ⟨I.lower, J.upper⟩
  have i' : Mem I.upper ⟨I.lower, J.upper⟩ := (mem _).mpr (And.intro hI.ordered le)
  have j : Mem J.lower ⟨I.lower, J.upper⟩ := (mem _).mpr (And.intro
    (FiniteRatio.le_trans hI.ordered (FiniteRatio.le_of_equivalent e)) hJ.ordered)
  (strictlyMonotone_of_away q slope).elim
    (fun inc => no_turn inc hI.ordered hJ.ordered i i' j j' (value_congr q e) hI.change hJ.change)
    (fun dec => no_turn (RatioInterval.strictlyIncreasing_neg dec) hI.ordered hJ.ordered i i' j j'
      (FiniteRatio.neg_congr (value_congr q e)) hI.change.neg hJ.change.neg)

/-! ### The sweep -/

/-- Go through the points in order, starting at `a`. A point at which `f` is zero is skipped. The
piece from the last point that was not skipped to the next such point is kept when `f` has opposite
signs at its ends. -/
def sweep (f : FiniteRatio → FiniteRatio) (rest : List FiniteRatio) :
    FiniteRatio → List RatioInterval :=
  List.rec (motive := fun _ => FiniteRatio → List RatioInterval) (fun _ => List.nil)
    (fun b _ next a => ifZero (f b) (next a)
      (ifPos ((f a).mul (f b)).neg (List.cons ⟨a, b⟩ (next b)) (next b))) rest

/-- The points from `a` on are in order and end with a point equal to `e` at which `q` is not zero,
and on every piece between neighbours `q` or its derivative keeps a positive distance from
zero. -/
def Chain (q : List FiniteRatio) (e : FiniteRatio) (rest : List FiniteRatio) :
    FiniteRatio → Prop :=
  List.rec (motive := fun _ => FiniteRatio → Prop)
    (fun a => And (Equivalent a e) (Not (Equivalent (value q a) zero)))
    (fun b _ next a => And (Le a b) (And (Tame q ⟨a, b⟩) (next b))) rest

/-- The first point of a chain is at most the last. -/
theorem Chain.le {q : List FiniteRatio} {e : FiniteRatio} (rest : List FiniteRatio) :
    ∀ {a : FiniteRatio}, Chain q e rest a → Le a e :=
  List.rec (motive := fun rest => ∀ {a : FiniteRatio}, Chain q e rest a → Le a e)
    (fun h => FiniteRatio.le_of_equivalent h.left)
    (fun _ _ ih {_} h => FiniteRatio.le_trans h.left (ih h.right.right)) rest

/-- A point at which `q` is zero can be taken out of a chain: near it the derivative keeps a
positive distance from zero on both sides, with one sign. -/
private theorem chain_skip {q : List FiniteRatio} {e a b : FiniteRatio} (rest : List FiniteRatio)
    (ab : Le a b) (t : Tame q ⟨a, b⟩) (z : Equivalent (value q b) zero) (h : Chain q e rest b) :
    Chain q e rest a :=
  List.rec (motive := fun rest => Chain q e rest b → Chain q e rest a)
    (fun h => False.elim (h.right z))
    (fun c _ _ h =>
      have slope : ∀ {I : RatioInterval}, Mem b I → Tame q I → Away (value (derivative q)) I :=
        fun m g => g.elim (fun g => False.elim (g.sign.elim
          (fun p => FiniteRatio.ne_zero_of_pos (p b m) z) (fun n => (n b m).right z)))
          (fun g => g)
      And.intro (FiniteRatio.le_trans ab h.left) (And.intro
        (Or.inr ((slope (mem_upper ⟨a, b⟩) t).glue (slope (mem_lower ⟨b, c⟩) h.right.left) ab
          (FiniteRatio.le_refl b) h.left))
        h.right.right)) rest h

/-- Every interval of the list lies strictly to the left of all later ones. -/
def Ascending (L : List RatioInterval) : Prop :=
  List.Pairwise (fun I J => Lt I.upper J.lower) L

/-- The list isolates the zeros of `q` between `a` and `e`: its members are crossings of `q` inside
`[a, e]`, each strictly to the left of the next, and at the rational points of `[a, e]` that are not
strictly inside a member, `|q|` is at least some positive number. -/
structure Isolates (q : List FiniteRatio) (a e : FiniteRatio) (L : List RatioInterval) : Prop where
  crossing : ∀ I, List.Mem I L → Crossing q I
  inside : ∀ I, List.Mem I L → Inside I ⟨a, e⟩
  ascending : Ascending L
  cover : Exists (fun c => And (Lt zero c) (∀ y, Le a y → Le y e → Lt (value q y).abs c →
    Exists (fun I => And (List.Mem I L) (And (Lt I.lower y) (Lt y I.upper)))))

private theorem lt_min_left {w x y : FiniteRatio} (h : Lt w (min x y)) : Lt w x :=
  FiniteRatio.lt_of_lt_of_le h (FiniteRatio.min_le_left x y)

private theorem lt_min_right {w x y : FiniteRatio} (h : Lt w (min x y)) : Lt w y :=
  FiniteRatio.lt_of_lt_of_le h (FiniteRatio.min_le_right x y)

private theorem ne_of_abs_lt {q : List FiniteRatio} {y a : FiniteRatio}
    (h : Lt (value q y).abs (value q a).abs) : Not (Equivalent a y) := fun e =>
  h.right (FiniteRatio.abs_congr (value_congr q (equivalent_symm e)))

/-- Nothing remains to be isolated at the last point. -/
private theorem isolates_nil {q : List FiniteRatio} {a e : FiniteRatio}
    (ha : Not (Equivalent (value q a) zero)) (h : Equivalent a e) : Isolates q a e List.nil :=
  Isolates.mk (fun _ m => False.elim (List.not_mem_nil m))
    (fun _ m => False.elim (List.not_mem_nil m)) List.Pairwise.nil
    (Exists.intro _ (And.intro (FiniteRatio.abs_pos ha) (fun _ l g s => False.elim
      (ne_of_abs_lt s (FiniteRatio.le_antisymm l
        (FiniteRatio.le_trans g (FiniteRatio.ge_of_equivalent h)))))))

/-- A piece with the same sign at both ends is passed over. -/
private theorem isolates_skip {q : List FiniteRatio} {a b e : FiniteRatio}
    {L : List RatioInterval} (ab : Le a b) (h : Away (value q) ⟨a, b⟩) (g : Isolates q b e L) :
    Isolates q a e L :=
  Isolates.mk g.crossing
    (fun I m => And.intro (FiniteRatio.le_trans ab (g.inside I m).left) (g.inside I m).right)
    g.ascending
    (h.abs.elim (fun c hc => g.cover.elim (fun d hd => Exists.intro (min c d) (And.intro
      (FiniteRatio.min_elim (fun m => Lt zero m) hc.left hd.left)
      (fun y ly yu s => (FiniteRatio.le_total y b).elim
        (fun l => False.elim (lt_iff_not_le.mp (lt_min_left s)
          (hc.right y ((mem_iff_of_ordered (I := ⟨a, b⟩) ab).mpr (And.intro ly l)))))
        (fun l => hd.right y l yu (lt_min_right s)))))))

/-- A piece with opposite signs at its ends is put before the later intervals. -/
private theorem isolates_cons {q : List FiniteRatio} {a b e : FiniteRatio}
    {L : List RatioInterval} (be : Le b e) (ha : Not (Equivalent (value q a) zero))
    (hb : Not (Equivalent (value q b) zero)) (h : Crossing q ⟨a, b⟩) (g : Isolates q b e L) :
    Isolates q a e (List.cons ⟨a, b⟩ L) :=
  have ab : Le a b := h.ordered
  Isolates.mk
    (fun I m => (List.eq_or_mem_of_mem_cons m).elim
      (fun e => Eq.subst (motive := fun I => Crossing q I) e.symm h) (g.crossing I))
    (fun I m => (List.eq_or_mem_of_mem_cons m).elim
      (fun e' => Eq.subst (motive := fun I => Inside I ⟨a, e⟩) e'.symm
        (And.intro (FiniteRatio.le_refl a) be))
      (fun m => And.intro (FiniteRatio.le_trans ab (g.inside I m).left) (g.inside I m).right))
    (List.Pairwise.cons (fun J m => (FiniteRatio.equivalent_or_lt_of_le (g.inside J m).left).elim
      (fun t => False.elim (h.not_adjacent (g.crossing J m) t)) (fun l => l)) g.ascending)
    (g.cover.elim (fun d hd =>
      let c := min (value q a).abs (value q b).abs
      Exists.intro (min c d) (And.intro
        (FiniteRatio.min_elim (fun m => Lt zero m) (FiniteRatio.min_elim (fun m => Lt zero m)
          (FiniteRatio.abs_pos ha) (FiniteRatio.abs_pos hb)) hd.left)
        (fun y ly yu s => (FiniteRatio.le_total y b).elim
          (fun l => Exists.intro ⟨a, b⟩ (And.intro (List.Mem.head L) (And.intro
            (And.intro ly (ne_of_abs_lt (lt_min_left (lt_min_left s))))
            (And.intro l (fun t => ne_of_abs_lt (lt_min_right (lt_min_left s))
              (equivalent_symm t))))))
          (fun l => (hd.right y l yu (lt_min_right s)).elim (fun I hI =>
            Exists.intro I (And.intro (List.Mem.tail _ hI.left) hI.right)))))))

/-- The sweep along a chain isolates the zeros of `q` between its first and its last point. -/
theorem isolates_sweep {q : List FiniteRatio} {e : FiniteRatio} (rest : List FiniteRatio) :
    ∀ {a : FiniteRatio}, Not (Equivalent (value q a) zero) → Chain q e rest a →
      Isolates q a e (sweep (value q) rest a) :=
  List.rec (motive := fun rest => ∀ {a : FiniteRatio}, Not (Equivalent (value q a) zero) →
      Chain q e rest a → Isolates q a e (sweep (value q) rest a))
    (fun ha h => isolates_nil ha h.left)
    (fun b rest ih {a} ha h => ifZero_elim (value q b) (fun L => Isolates q a e L)
      (fun z => ih ha (chain_skip rest h.left h.right.left z h.right.right))
      (fun hb =>
        have g := ih hb h.right.right
        change_elim ha hb (fun L => Isolates q a e L)
          (fun s => isolates_cons (Chain.le rest h.right.right) ha hb
            (Crossing.mk h.left s (h.right.left.elim
              (fun t => False.elim (t.not_change s)) (fun t => t))) g)
          (fun s => isolates_skip h.left (away_of_same_sign h.left h.right.left s) g))) rest

end Omega.RatioPolynomial
