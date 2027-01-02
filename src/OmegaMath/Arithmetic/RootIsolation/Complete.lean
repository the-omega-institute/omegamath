/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Mesh

/-!
Omega original.

Let `q` be a polynomial with rational coefficients with `u q + v q' = 1`. The computed intervals lie
strictly one after the other, `q` changes sign strictly across each of them, and each contains
exactly one real root of `q`, found by bisection. The enclosures of every real root of `q` enter one
of the intervals and stay there, so every real root equals the root of exactly one interval. Two
real roots are equal or at least an explicit distance apart.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem Inside Ordered mem_iff_of_ordered mem_lower mem_upper)
open RatioInterval.Sequence (IsDyadic Overlap)

variable {q : List FiniteRatio}

/-! ### The list -/

/-- Two members of a list of intervals in increasing order are equal, or one lies strictly to the
left of the other. -/
theorem Ascending.cases {L : List RatioInterval} (h : Ascending L) : ∀ {I J : RatioInterval},
    List.Mem I L → List.Mem J L → Or (Eq I J) (Or (Lt I.upper J.lower) (Lt J.upper I.lower)) :=
  List.Pairwise.rec (motive := fun L _ => ∀ {I J : RatioInterval}, List.Mem I L → List.Mem J L →
      Or (Eq I J) (Or (Lt I.upper J.lower) (Lt J.upper I.lower)))
    (fun m _ => False.elim (List.not_mem_nil m))
    (fun {_ _} first _ ih {I J} m n => (List.eq_or_mem_of_mem_cons m).elim
      (fun e => (List.eq_or_mem_of_mem_cons n).elim (fun e' => Or.inl (e.trans e'.symm))
        (fun n => Or.inr (Or.inl (Eq.subst (motive := fun K => Lt K.upper J.lower) e.symm
          (first J n)))))
      (fun m => (List.eq_or_mem_of_mem_cons n).elim
        (fun e' => Or.inr (Or.inr (Eq.subst (motive := fun K => Lt K.upper I.lower) e'.symm
          (first I m))))
        (fun n => ih m n))) h

/-- The computed intervals are in increasing order, each strictly to the left of all later ones. -/
theorem isolate_ascending (q : List FiniteRatio) (s : Separation q) : Ascending (isolate q s) :=
  (isolates_isolate q s).ascending

/-- A crossing has its lower endpoint strictly below its upper endpoint. -/
theorem Crossing.lt {I : RatioInterval} (h : Crossing q I) : Lt I.lower I.upper :=
  (FiniteRatio.equivalent_or_lt_of_le h.ordered).elim
    (fun e =>
      have v := value_congr q e
      have clash : ∀ {x y}, Equivalent x y → Lt x FiniteRatio.zero → Lt FiniteRatio.zero y →
          False := fun e n p =>
        lt_iff_not_le.mp p (FiniteRatio.le_congr e (equivalent_refl _) n.left)
      False.elim (h.change.elim (fun g => clash v g.left g.right)
        (fun g => clash (equivalent_symm v) g.right g.left)))
    (fun l => l)

/-- Each computed interval lies between the two Cauchy bounds, its endpoints are in strict order,
and `q` has opposite strict signs at them. -/
theorem isolate_change (s : Separation q) {I : RatioInterval} (m : List.Mem I (isolate q s)) :
    And (Inside I (symmetric (rootBound q)))
      (And (Lt I.lower I.upper) (StrictSignChange (value q) I)) :=
  have h := (isolates_isolate q s).crossing I m
  And.intro ((isolates_isolate q s).inside I m) (And.intro h.lt h.change)

/-- On each computed interval the polynomial is strictly monotone at the rational points. -/
theorem isolate_strictlyMonotone (s : Separation q) {I : RatioInterval}
    (m : List.Mem I (isolate q s)) :
    Or (RatioInterval.StrictlyIncreasing (value q) I)
      (RatioInterval.StrictlyDecreasing (value q) I) :=
  strictlyMonotone_of_away q ((isolates_isolate q s).crossing I m).slope

/-! ### Locating a root -/

/-- From level `N` on, the intervals of `x` lie strictly inside `I`. -/
def Enters (x : Nat → RatioInterval) (I : RatioInterval) (N : Nat) : Prop :=
  ∀ k, Nat.le N k → And (Lt I.lower (x k).lower) (Lt (x k).upper I.upper)

/-- The enclosures of every real root of `q` enter one of the computed intervals and stay strictly
inside it. -/
theorem IsRoot.enters {x : Nat → RatioInterval} (h : IsRoot q x) (s : Separation q) :
    Exists (fun I => And (List.Mem I (isolate q s)) (Exists (Enters x I))) :=
  have i := isolates_isolate q s
  (h.abs_lt_rootBound s.ne_zero).elim (fun M hM => i.cover.elim (fun c hc =>
    (h.vanishes c.half (FiniteRatio.half_pos hc.left)).elim (fun P hP =>
      let N := Nat.max M P
      let l := (x N).lower
      let u := (x N).upper
      have small : ∀ y, Mem y (x N) → Lt (value q y).abs c := fun y hy =>
        FiniteRatio.lt_of_le_of_lt (hP N (Nat.le_max_right M P) y hy)
          (FiniteRatio.lt_congr (equivalent_refl _) (FiniteRatio.half_add_half c)
            (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos hc.left) c.half))
      have bound := FiniteRatio.abs_le_iff.mp (hM N (Nat.le_max_left M P) l (mem_lower _)).left
      (hc.right l bound.left bound.right (small l (mem_lower _))).elim (fun I hI =>
        have high : Lt u I.upper := (FiniteRatio.lt_or_le u I.upper).elim (fun g => g) (fun g =>
          have inside := i.inside I hI.left
          have m : Mem I.upper (x N) := (mem_iff_of_ordered (h.isDyadic.ordered N)).mpr
            (And.intro hI.right.right.left g)
          False.elim ((hc.right I.upper
            (FiniteRatio.le_trans inside.left (i.crossing I hI.left).ordered) inside.right
            (small _ m)).elim (fun _ hJ => (i.ascending.cases hI.left hJ.left).elim
              (fun e => FiniteRatio.lt_irrefl I.upper
                (Eq.subst (motive := fun K => Lt I.upper K.upper) e.symm hJ.right.right))
              (fun t => t.elim
                (fun t => lt_iff_not_le.mp t hJ.right.left.left)
                (fun t => lt_iff_not_le.mp (FiniteRatio.lt_of_lt_of_le t
                  (i.crossing I hI.left).ordered) hJ.right.right.left)))))
        Exists.intro I (And.intro hI.left (Exists.intro N (fun k hk =>
          have n := h.isDyadic.nested N k hk
          And.intro (FiniteRatio.lt_of_lt_of_le hI.right.left n.left)
            (FiniteRatio.lt_of_le_of_lt n.right high))))))))

private theorem Enters.inside {x : Nat → RatioInterval} {I : RatioInterval} {N : Nat}
    (h : Enters x I N) : Inside (x N) I :=
  And.intro (h N (Nat.le_refl N)).left.left (h N (Nat.le_refl N)).right.left

/-- **Exactly one root in each interval.** Bisection of a computed interval gives a real root of `q`
that stays inside the interval, and every real root of `q` in the closed interval equals it. -/
theorem isolate_root_unique (s : Separation q) {I : RatioInterval}
    (m : List.Mem I (isolate q s)) :
    And (And (IsRoot q (rootIn q I)) (∀ k, Inside (rootIn q I k) I))
      (∀ x, IsRoot q x → (∀ k, RatioInterval.Overlap (x k) I) → Overlap x (rootIn q I)) :=
  have i := isolates_isolate q s
  have c := i.crossing I m
  have r := isRoot_rootIn c.ordered c.change
  And.intro (And.intro r (rootIn_inside q c.ordered)) (fun x hx meet =>
    (hx.enters s).elim (fun J hJ => hJ.right.elim (fun N hN =>
      have same : Eq I J := (i.ascending.cases m hJ.left).elim (fun e => e) (fun t => False.elim
        (t.elim
          (fun t => lt_iff_not_le.mp (FiniteRatio.lt_of_lt_of_le t
            (hN N (Nat.le_refl N)).left.left) (meet N).left)
          (fun t => lt_iff_not_le.mp (FiniteRatio.lt_of_le_of_lt
            (hN N (Nat.le_refl N)).right.left t) (meet N).right)))
      hx.overlap_of_strictlyMonotone (strictlyMonotone_of_away q c.slope) r
        (Eq.subst (motive := fun K => Inside (x N) K) same.symm hN.inside)
        (rootIn_inside q c.ordered Nat.zero))))

/-- The roots of two computed intervals, one to the left of the other, are strictly apart at every
pair of levels. -/
theorem rootIn_apart (s : Separation q) {I J : RatioInterval} (m : List.Mem I (isolate q s))
    (n : List.Mem J (isolate q s)) (l : Lt I.upper J.lower) (j k : Nat) :
    Lt (rootIn q I j).upper (rootIn q J k).lower :=
  have a := (isolate_root_unique s m).left.right j
  have b := (isolate_root_unique s n).left.right k
  FiniteRatio.lt_of_le_of_lt a.right (FiniteRatio.lt_of_lt_of_le l b.left)

/-- **Every root in exactly one interval.** Every real root of `q` equals the root of exactly one
computed interval. -/
theorem IsRoot.exists_unique {x : Nat → RatioInterval} (h : IsRoot q x) (s : Separation q) :
    Exists (fun I => And (List.Mem I (isolate q s)) (And (Overlap x (rootIn q I))
      (∀ J, List.Mem J (isolate q s) → Overlap x (rootIn q J) → Eq J I))) :=
  (h.enters s).elim (fun I hI => hI.right.elim (fun _ hN =>
    have r := (isolate_root_unique s hI.left).left
    have same : Overlap x (rootIn q I) :=
      h.overlap_of_strictlyMonotone (isolate_strictlyMonotone s hI.left) r.left hN.inside
        (r.right Nat.zero)
    Exists.intro I (And.intro hI.left (And.intro same (fun J m g =>
      have t := (isolate_root_unique s m).left.left
      have o : Overlap (rootIn q J) (rootIn q I) :=
        RatioInterval.Sequence.overlap_trans t.isDyadic.nested h.isDyadic.rate
          r.left.isDyadic.nested (RatioInterval.Sequence.overlap_symm g) same
      ((isolate_ascending q s).cases m hI.left).elim (fun e => e) (fun l => False.elim (l.elim
        (fun l => lt_iff_not_le.mp (rootIn_apart s m hI.left l Nat.zero Nat.zero)
          (o Nat.zero).right)
        (fun l => lt_iff_not_le.mp (rootIn_apart s hI.left m l Nat.zero Nat.zero)
          (o Nat.zero).left))))))))

/-- The real roots of `q` are exactly the sequences at the dyadic rate that overlap the root of a
computed interval. -/
theorem isRoot_iff_exists (s : Separation q) {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Iff (IsRoot q x)
      (Exists (fun I => And (List.Mem I (isolate q s)) (Overlap x (rootIn q I)))) :=
  Iff.intro
    (fun h => (h.exists_unique s).elim (fun I hI =>
      Exists.intro I (And.intro hI.left hI.right.left)))
    (fun h => h.elim (fun _ hI => (isolate_root_unique s hI.left).left.left.congr hx
      (RatioInterval.Sequence.overlap_symm hI.right)))

/-! ### The distance between two roots -/

/-- An explicit positive number: two different real roots of `q` are at least this far apart. -/
def Separation.gap (s : Separation q) : FiniteRatio := (s.fineness (rootBound q)).inv

/-- The distance is positive. -/
theorem Separation.gap_pos (s : Separation q) : Lt zero s.gap :=
  FiniteRatio.inv_pos_iff.mpr (s.fineness_pos (rootBound_nonneg q))

private theorem gap_le {x y : Nat → RatioInterval} {I J : RatioInterval} {M N : Nat}
    (s : Separation q) (hx : IsRoot q x) (hy : IsRoot q y) (ix : Enters x I M) (iy : Enters y J N)
    (insideI : Inside I (symmetric (rootBound q))) (insideJ : Inside J (symmetric (rootBound q)))
    (l : Lt I.upper J.lower) (k : Nat) : Le ((x k).lower.add s.gap) (y k).upper :=
  (FiniteRatio.lt_or_le (y k).upper ((x k).lower.add s.gap)).elim
    (fun close => False.elim (
      let m := Nat.max k (Nat.max M N)
      let a := (x m).lower
      let b := (y m).upper
      have hk : Nat.le k m := Nat.le_max_left _ _
      have hM : Nat.le M m := Nat.le_trans (Nat.le_max_left M N) (Nat.le_max_right _ _)
      have hN : Nat.le N m := Nat.le_trans (Nat.le_max_right M N) (Nat.le_max_right _ _)
      have across : ∀ j, Nat.le M j → ∀ i, Nat.le N i → Lt (x j).upper (y i).lower :=
        fun j hj i hi => FiniteRatio.lt_of_le_of_lt (ix j hj).right.left
          (FiniteRatio.lt_of_lt_of_le l (iy i hi).left.left)
      have ox := hx.isDyadic.ordered
      have oy := hy.isDyadic.ordered
      have nx := hx.isDyadic.nested
      have ny := hy.isDyadic.nested
      have insideX : ∀ j, Nat.le m j → Inside (x j) ⟨a, b⟩ := fun j hj =>
        And.intro (nx m j hj).left (FiniteRatio.le_trans
          (across j (Nat.le_trans hM hj) m hN).left (oy m))
      have insideY : Inside (y m) ⟨a, b⟩ :=
        And.intro (FiniteRatio.le_trans (ox m) (across m hM m hN).left) (FiniteRatio.le_refl _)
      have order : Le a b := FiniteRatio.le_trans (ox m) (insideX m (Nat.le_refl m)).right
      have narrow : Le (b.sub a) s.gap := FiniteRatio.sub_le_iff_le_add.mpr
        (FiniteRatio.le_trans (ny k m hk).right (FiniteRatio.le_trans close.left
          (FiniteRatio.add_le_add_right (nx k m hk).left s.gap)))
      have pos := s.fineness_pos (rootBound_nonneg q)
      have simple : EitherAvoidsZero q ⟨a, b⟩ := s.avoids_of_narrow (J := ⟨a, b⟩) order
        (And.intro (FiniteRatio.le_trans insideI.left (ix m hM).left.left)
          (FiniteRatio.le_trans (iy m hN).right.left insideJ.right))
        (FiniteRatio.le_trans (FiniteRatio.mul_le_mul_of_nonneg_right pos.left narrow)
          (FiniteRatio.le_of_equivalent (equivalent_trans (FiniteRatio.mul_comm _ _)
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos pos)))))
      simple.tame.elim
        (fun away => away.abs.elim (fun c hc =>
          (hx.vanishes c.half (FiniteRatio.half_pos hc.left)).elim (fun P hP =>
            let j := Nat.max m P
            have hj : Nat.le m j := Nat.le_max_left m P
            lt_iff_not_le.mp (FiniteRatio.lt_congr (equivalent_refl _)
                (FiniteRatio.half_add_half c)
                (FiniteRatio.lt_add_of_pos (FiniteRatio.half_pos hc.left) c.half))
              (FiniteRatio.le_trans
                (hc.right _ (RatioInterval.mem_of_inside (ox j) (insideX j hj) (mem_lower _)))
                (hP j (Nat.le_max_right m P) _ (mem_lower _))))))
        (fun slope => lt_iff_not_le.mp (across m hM m hN)
          (hx.overlap_of_strictlyMonotone (strictlyMonotone_of_away q slope) hy
            (insideX m (Nat.le_refl m)) insideY m).right)))
    (fun h => h)

/-- **Separation of the roots.** Two real roots of `q` are equal, or the second is at least the
computed distance to the right of the first, or at least that distance to its left. -/
theorem IsRoot.overlap_or_gap {x y : Nat → RatioInterval} (hx : IsRoot q x) (hy : IsRoot q y)
    (s : Separation q) : Or (Overlap x y)
      (Or (∀ k, Le ((x k).lower.add s.gap) (y k).upper)
        (∀ k, Le ((y k).lower.add s.gap) (x k).upper)) :=
  have i := isolates_isolate q s
  (hx.enters s).elim (fun I hI => hI.right.elim (fun _ hM =>
    (hy.enters s).elim (fun J hJ => hJ.right.elim (fun _ hN =>
      (i.ascending.cases hI.left hJ.left).elim
        (fun e => Or.inl (hx.overlap_of_strictlyMonotone (isolate_strictlyMonotone s hJ.left) hy
          (Eq.subst (motive := fun K => Inside (x _) K) e hM.inside) hN.inside))
        (fun t => Or.inr (t.elim
          (fun l => Or.inl (gap_le s hx hy hM hN (i.inside I hI.left) (i.inside J hJ.left) l))
          (fun l => Or.inr
            (gap_le s hy hx hN hM (i.inside J hJ.left) (i.inside I hI.left) l))))))))

end Omega.RatioPolynomial
