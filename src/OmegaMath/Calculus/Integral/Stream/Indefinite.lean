/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Calculus.Integral.Stream.Portion
public import OmegaMath.Calculus.Integral.Stream.Operations
public import OmegaMath.Calculus.Integral.Stream.Primitive

/-!
Omega original.

The indefinite integral of a stream extension `F` from the left end of its domain is again a stream
extension. Its map number `n` cuts the whole domain into `2 ^ n` equal pieces and weights the value
of `F` on a piece with the length of the part of the piece to the left of the argument. The mesh
does not depend on the argument, so smaller arguments have smaller values, and a finer mesh has
smaller values. The indefinite integral is a primitive of `F` with the explicit rate of `F`.
-/

noncomputable section

@[expose] public section

namespace Omega.Integral

open Omega.Polynomial (Expr Variables prove e0 e1 e2 e3 e4 e5 e6 e7)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans)
open RatioInterval (Same Inside Ordered point sum inside_trans inside_refl inside_of_same)
open RatioInterval (same_refl same_symm same_trans)
open RatioInterval.Sequence (Convergent IsDyadic abs_width_of_ordered overlap_mono point_congr)
open RatioPolynomial (ratios ratiosLaws)

variable {D : RatioInterval}

/-- The sum over the first `N` pieces of length `ℓ` that start at `a` of the portions of the piece
at the points of `J` times the value of `f` at the piece. -/
def portionSum (f : RatioInterval → RatioInterval) (a ℓ : FiniteRatio) (N : Nat)
    (J : RatioInterval) : RatioInterval :=
  sum (fun i => (share (cell a ℓ i) J).mul (f (cell a ℓ i))) N

/-! ### Refinement -/

private theorem share_halves {a ℓ d : FiniteRatio} (hd : Le zero d)
    (h : Equivalent ℓ (ratios.nsmul Nat.one.succ d)) (N : Nat) (J : RatioInterval) :
    Same (share (cell a ℓ N) J) ((share (cell a d (Nat.one.succ.mul N)) J).add
      (share (cell a d (Nat.one.succ.mul N).succ) J)) :=
  let M := Nat.one.succ.mul N
  have whole : Same (cell a ℓ N) ⟨node a d M, node a d M.succ.succ⟩ :=
    And.intro (equivalent_symm (node_mul h N)) (equivalent_symm (node_mul h N.succ))
  have part (x : FiniteRatio) : Equivalent (portion (cell a ℓ N) x)
      ((portion (cell a d M) x).add (portion (cell a d M.succ) x)) :=
    equivalent_trans (portion_congr whole (equivalent_refl x))
      (portion_add (node_le hd (Nat.le_succ M)) (node_le hd (Nat.le_succ M.succ)) x)
  And.intro (part J.lower) (part J.upper)

namespace StreamExtension

/-- Halving the pieces and taking the next map makes the weighted sum smaller. -/
private theorem portionSum_refine (F : StreamExtension D) {a ℓ d : FiniteRatio} (hd : Le zero d)
    (h : Equivalent ℓ (ratios.nsmul Nat.one.succ d)) {J : RatioInterval} (oJ : Ordered J)
    (n N : Nat) (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D) :
    Inside (portionSum (F.map n.succ).toFun a d (Nat.one.succ.mul N) J)
      (portionSum (F.map n).toFun a ℓ N J) :=
  have hℓ : Le zero ℓ := FiniteRatio.le_congr (equivalent_refl zero) (equivalent_symm h)
    (nsmul_nonneg Nat.one.succ hd)
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      Inside (portionSum (F.map n.succ).toFun a d (Nat.one.succ.mul N) J)
        (portionSum (F.map n).toFun a ℓ N J))
    (fun _ => inside_refl _)
    (fun N ih hD =>
      let M := Nat.one.succ.mul N
      let K := cell a ℓ N
      have oK : Ordered K := ordered_cell hℓ N
      have hK : Inside K D := hD N (Nat.lt_succ_self N)
      have first : Inside (cell a d M) K := And.intro
        (FiniteRatio.ge_of_equivalent (node_mul h N))
        (FiniteRatio.le_trans (node_le hd (Nat.le_succ M.succ))
          (FiniteRatio.le_of_equivalent (node_mul h N.succ)))
      have second : Inside (cell a d M.succ) K := And.intro
        (FiniteRatio.le_trans (FiniteRatio.ge_of_equivalent (node_mul h N))
          (node_le hd (Nat.le_succ M)))
        (FiniteRatio.le_of_equivalent (node_mul h N.succ))
      have term (i : Nat) (c : Inside (cell a d i) K) :
          Inside ((share (cell a d i) J).mul ((F.map n.succ).toFun (cell a d i)))
            ((share (cell a d i) J).mul ((F.map n).toFun K)) :=
        RatioInterval.mul_inside (ordered_share _ oJ)
          ((F.map n.succ).ordered _ (ordered_cell hd i) (inside_trans c hK)) (inside_refl _)
          (F.inside_map (Nat.le_succ n) (ordered_cell hd i) c hK)
      have last : Same (((share (cell a d M) J).mul ((F.map n).toFun K)).add
          ((share (cell a d M.succ) J).mul ((F.map n).toFun K)))
          ((share K J).mul ((F.map n).toFun K)) :=
        same_symm (same_trans
          (RatioInterval.mul_congr (share_halves hd h N J) (same_refl _))
          (add_mul_of_nonneg (portion_nonneg _ _) (ordered_share _ oJ) (portion_nonneg _ _)
            (ordered_share _ oJ) ((F.map n).ordered K oK hK)))
      inside_trans (inside_of_same (RatioInterval.add_assoc _ _ _))
        (RatioInterval.inside_add (ih (fun i l => hD i (Nat.le_succ_of_le l)))
          (inside_trans (RatioInterval.inside_add (term M first) (term M.succ second))
            (inside_of_same last)))) N hD

/-! ### Width -/

private theorem width_form (S w l B p q r s : FiniteRatio) :
    Equivalent (((S.mul w).add (B.mul (p.sub q))).add ((l.mul w).add (B.mul (r.sub s))))
      (((S.add l).mul w).add (B.mul ((p.add r).sub (q.add s)))) :=
  prove rationalRing rationalRingLaws (.cons S (.cons w (.cons l (.cons B (.cons p (.cons q
    (.cons r (.cons s (Variables.nil rationalRing)))))))))
    (.add (.add (.mul e0 e1) (.mul e3 (.sub e4 e5))) (.add (.mul e2 e1) (.mul e3 (.sub e6 e7))))
    (.add (.mul (.add e0 e2) e1) (.mul e3 (.sub (.add e4 e6) (.add e5 e7)))) rfl

/-- If the values on the pieces have width at most `w` and magnitude at most `B`, the weighted sum
is at most as wide as the total length times `w` plus `B` times the width of the portions at `J`.
-/
private theorem width_portionSum_le (F : StreamExtension D) {a ℓ w B : FiniteRatio}
    (hℓ : Le zero ℓ) (hB : Le zero B) {J : RatioInterval} (oJ : Ordered J) (n N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D)
    (hw : ∀ i, Nat.lt i N → Le ((F.map n).toFun (cell a ℓ i)).width w)
    (hM : ∀ i, Nat.lt i N → Le ((F.map n).toFun (cell a ℓ i)).magnitude B) :
    Le (portionSum (F.map n).toFun a ℓ N J).width (((ratios.nsmul N ℓ).mul w).add
      (B.mul ((portion ⟨a, node a ℓ N⟩ J.upper).sub (portion ⟨a, node a ℓ N⟩ J.lower)))) :=
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      (∀ i, Nat.lt i N → Le ((F.map n).toFun (cell a ℓ i)).width w) →
      (∀ i, Nat.lt i N → Le ((F.map n).toFun (cell a ℓ i)).magnitude B) →
      Le (portionSum (F.map n).toFun a ℓ N J).width (((ratios.nsmul N ℓ).mul w).add
        (B.mul ((portion ⟨a, node a ℓ N⟩ J.upper).sub (portion ⟨a, node a ℓ N⟩ J.lower)))))
    (fun _ _ _ => FiniteRatio.le_congr (equivalent_trans (rationalRingLaws.add_zero zero)
        (equivalent_symm (FiniteRatio.sub_self zero))) (equivalent_refl _)
      (FiniteRatio.add_le_add (FiniteRatio.ge_of_equivalent (FiniteRatio.zero_mul w))
        (FiniteRatio.mul_nonneg hB (FiniteRatio.sub_nonneg_iff.mpr (portion_mono _ oJ)))))
    (fun N ih hD hw hM =>
      have now := Nat.lt_succ_self N
      let C := cell a ℓ N
      let K := (F.map n).toFun C
      have oC : Ordered C := ordered_cell hℓ N
      have oK : Ordered K := (F.map n).ordered C oC (hD N now)
      have last : Le ((share C J).mul K).width
          ((ℓ.mul w).add (B.mul ((portion C J.upper).sub (portion C J.lower)))) :=
        FiniteRatio.le_trans (FiniteRatio.le_abs_self _) (FiniteRatio.le_trans
          (RatioInterval.abs_width_mul_le (share C J) K) (FiniteRatio.add_le_add
            (FiniteRatio.mul_le_mul
              (FiniteRatio.le_trans (magnitude_share_le oC J)
                (FiniteRatio.le_of_equivalent (width_cell a ℓ N)))
              (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (abs_width_of_ordered oK))
                (hw N now)) (FiniteRatio.abs_nonneg _) hℓ)
            (FiniteRatio.mul_le_mul (hM N now)
              (FiniteRatio.le_of_equivalent (abs_width_of_ordered (ordered_share C oJ)))
              (FiniteRatio.abs_nonneg _) hB)))
      have cut (x : FiniteRatio) : Equivalent (portion ⟨a, node a ℓ N.succ⟩ x)
          ((portion ⟨a, node a ℓ N⟩ x).add (portion C x)) :=
        portion_add (FiniteRatio.le_congr (node_zero a ℓ) (equivalent_refl _)
          (node_le hℓ (Nat.zero_le N))) oC x
      FiniteRatio.le_congr (equivalent_symm (RatioInterval.width_add _ _))
        (equivalent_trans (width_form _ w ℓ B _ _ _ _)
          (FiniteRatio.add_congr (equivalent_refl _) (FiniteRatio.mul_congr (equivalent_refl B)
            (rationalRingLaws.sub_congr (equivalent_symm (cut J.upper))
              (equivalent_symm (cut J.lower))))))
        (FiniteRatio.add_le_add (ih (fun i l => hD i (Nat.le_succ_of_le l))
          (fun i l => hw i (Nat.le_succ_of_le l)) (fun i l => hM i (Nat.le_succ_of_le l)))
          last)) N hD hw hM

/-! ### The indefinite integral -/

/-- A domain that contains an ordered interval has its own endpoints in order. -/
theorem domain_ordered {I : RatioInterval} (o : Ordered I) (h : Inside I D) :
    Le D.lower D.upper := FiniteRatio.le_trans h.left (FiniteRatio.le_trans o h.right)

/-- The value of the map number `n` of the indefinite integral at the interval `J`. -/
def accumulated (F : StreamExtension D) (n : Nat) (J : RatioInterval) : RatioInterval :=
  portionSum (F.map n).toFun D.lower (pieceLength D.lower D.upper n) (Nat.one.succ.pow n) J

/-- The maps of the indefinite integral are monotone interval maps. -/
def accumulatedMap (F : StreamExtension D) (n : Nat) : IntervalMap D where
  toFun := F.accumulated n
  ordered _ _ _ := RatioInterval.ordered_sum _ (fun _ _ => RatioInterval.ordered_mul _ _)
  inside _ _ o h g :=
    have oD := domain_ordered o (inside_trans h g)
    RatioInterval.sum_inside _ (fun i l => RatioInterval.mul_inside (ordered_share _ o)
      ((F.map n).ordered _ (ordered_cell (pieceLength_nonneg oD n) i)
        (cell_pieceLength_inside oD n l)) (share_inside _ h) (inside_refl _))

/-- Later maps of the indefinite integral have smaller values. -/
theorem accumulated_nested (F : StreamExtension D) (n : Nat) {J : RatioInterval} (o : Ordered J)
    (h : Inside J D) : Inside (F.accumulated n.succ J) (F.accumulated n J) :=
  have oD := domain_ordered o h
  Eq.subst (motive := fun N => Inside (portionSum (F.map n.succ).toFun D.lower
      (pieceLength D.lower D.upper n.succ) N J) (F.accumulated n J))
    (Nat.mul_comm Nat.one.succ (Nat.one.succ.pow n))
    (F.portionSum_refine (pieceLength_nonneg oD n.succ) (pieceLength_succ D.lower D.upper n) o n _
      (fun _ l => cell_pieceLength_inside oD n l))

private theorem portion_domain {n : Nat} {x : FiniteRatio} (h : Inside (point x) D) :
    Equivalent (portion ⟨D.lower, node D.lower (pieceLength D.lower D.upper n)
      (Nat.one.succ.pow n)⟩ x) (x.sub D.lower) :=
  portion_of_inside (I := ⟨D.lower, _⟩) (And.intro h.left (FiniteRatio.le_trans h.right
    (FiniteRatio.ge_of_equivalent (node_pieceLength D.lower D.upper n))))

/-- From the level computed for `ε / 2` on, the value of the indefinite integral at an interval of
width at most `ε / (2 (B + 1))` has width at most `ε`, where `B` bounds the absolute values of
`F`. -/
theorem accumulated_narrow (F : StreamExtension D) {ε : FiniteRatio} {J : RatioInterval} {n : Nat}
    (hε : Lt zero ε) (o : Ordered J) (h : Inside J D)
    (w : Le J.width (ε.half.mul (F.bound.add one).inv))
    (s : Nat.le (F.level D.lower D.upper ε.half) n) : Le (F.accumulated n J).width ε :=
  have oD := domain_ordered o h
  let ℓ := pieceLength D.lower D.upper n
  let N := Nat.one.succ.pow n
  have hℓ : Le zero ℓ := pieceLength_nonneg oD n
  have inD : ∀ i, Nat.lt i N → Inside (cell D.lower ℓ i) D :=
    fun _ l => cell_pieceLength_inside oD n l
  have hh := FiniteRatio.half_pos hε
  have len : Le zero (D.upper.sub D.lower) := FiniteRatio.sub_nonneg_iff.mpr oD
  let δ := ε.half.mul ((D.upper.sub D.lower).add one).inv
  have hδ : Lt zero δ := Extension.share_pos len hh
  have short : Le ℓ (F.precision δ) := (meshLevel_le_iff oD (F.precision_pos δ hδ)).mp
    (Nat.le_trans (Nat.le_max_left _ _) s)
  have pieceWidth : ∀ i, Nat.lt i N → Le ((F.map n).toFun (cell D.lower ℓ i)).width δ :=
    fun i l => F.narrow δ _ n hδ (ordered_cell hℓ i) (inD i l)
      (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (width_cell D.lower ℓ i)) short)
      (Nat.le_trans (Nat.le_max_right _ _) s)
  have hl : Inside (point J.lower) D := And.intro h.left (FiniteRatio.le_trans o h.right)
  have hu : Inside (point J.upper) D := And.intro (FiniteRatio.le_trans h.left o) h.right
  have moved : Equivalent
      ((portion ⟨D.lower, node D.lower ℓ N⟩ J.upper).sub
        (portion ⟨D.lower, node D.lower ℓ N⟩ J.lower)) J.width :=
    equivalent_trans (rationalRingLaws.sub_congr (portion_domain hu) (portion_domain hl))
      (prove rationalRing rationalRingLaws
        (.cons J.upper (.cons J.lower (.cons D.lower (Variables.nil rationalRing))))
        (.sub (.sub e0 e2) (.sub e1 e2)) (.sub e0 e1) rfl)
  FiniteRatio.le_trans
    (F.width_portionSum_le hℓ F.bound_nonneg o n N inD pieceWidth
      (fun i l => F.magnitude_le_bound (ordered_cell hℓ i) (inD i l) n))
    (FiniteRatio.le_trans (FiniteRatio.add_le_add
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
            (FiniteRatio.mul_congr (nsmul_twoPow (D.upper.sub D.lower) n) (equivalent_refl δ)))
          (Extension.mul_share_le len hh (FiniteRatio.le_refl δ)))
        (FiniteRatio.le_trans (FiniteRatio.le_of_equivalent
            (FiniteRatio.mul_congr (equivalent_refl F.bound) moved))
          (Extension.mul_share_le F.bound_nonneg hh w)))
      (FiniteRatio.le_of_equivalent (FiniteRatio.half_add_half ε)))

/-- The indefinite integral of a stream extension on `D`, from the lower end of `D`, as a stream
extension on `D`. Its rate at `ε` is `ε / (2 (B + 1))`, where `B` bounds the absolute values of the
integrand. -/
def indefinite (F : StreamExtension D) : StreamExtension D where
  map := F.accumulatedMap
  nested n _ o h := F.accumulated_nested n o h
  precision ε := ε.half.mul (F.bound.add one).inv
  precision_pos _ hε := Extension.share_pos F.bound_nonneg (FiniteRatio.half_pos hε)
  stage ε := F.level D.lower D.upper ε.half
  narrow _ _ _ hε o h w s := F.accumulated_narrow hε o h w s

/-! ### The indefinite integral as a primitive -/

private theorem rearrange (a b c d : FiniteRatio) : Equivalent ((a.add b).add (c.add d).neg)
    ((a.add c.neg).add (b.add d.neg)) :=
  prove rationalRing rationalRingLaws (.cons a (.cons b (.cons c (.cons d
    (Variables.nil rationalRing))))) (.sub (.add e0 e1) (.add e2 e3))
    (.add (.sub e0 e2) (.sub e1 e3)) rfl

/-- The difference of two sums of intervals is the sum of the differences. -/
theorem difference_add (I J K L : RatioInterval) : Same ((I.add J).add (K.add L).neg)
    ((I.add K.neg).add (J.add L.neg)) :=
  And.intro (rearrange _ _ _ _) (rearrange _ _ _ _)

/-- The product of `c ≥ 0` with a number `k` of `J` lies in `c J`. -/
private theorem point_mul_inside {c k : FiniteRatio} (hc : Le zero c) {J : RatioInterval}
    (h : Inside (point k) J) : Inside (point (c.mul k)) ((point c).mul J) :=
  inside_trans (inside_of_same (same_symm
      (RatioInterval.point_mul_of_nonneg hc (RatioInterval.ordered_point k))))
    (RatioInterval.mul_inside (RatioInterval.ordered_point c) (RatioInterval.ordered_point k)
      (inside_refl _) h)

/-- On one piece `C` the change of the weighted value between `x` and `y` overlaps the change of the
portion times the value of `F` at `[x, y]`. -/
private theorem overlap_piece (F : StreamExtension D) (n : Nat) {C : RatioInterval}
    (oC : Ordered C) (hC : Inside C D) {x y : FiniteRatio} (hxy : Le x y)
    (hI : Inside ⟨x, y⟩ D) :
    RatioInterval.Overlap (((share C (point y)).mul ((F.map n).toFun C)).add
        ((share C (point x)).mul ((F.map n).toFun C)).neg)
      ((point ((portion C y).sub (portion C x))).mul ((F.map n).toFun ⟨x, y⟩)) :=
  let J := (F.map n).toFun C
  let K := (F.map n).toFun ⟨x, y⟩
  let p := portion C x
  let q := portion C y
  have step : Le zero (q.sub p) := FiniteRatio.sub_nonneg_iff.mpr (portion_mono C hxy)
  (portion_eq_or_meets oC hxy).elim
    (fun e =>
      have flat : Equivalent (q.sub p) zero := equivalent_trans
        (FiniteRatio.add_congr (equivalent_symm e) (equivalent_refl _)) (FiniteRatio.sub_self p)
      RatioInterval.overlap_congr (same_refl _)
        (same_symm (same_trans (RatioInterval.mul_congr (point_congr flat) (same_refl K))
          (RatioInterval.zero_mul K)))
        (overlap_sub_zero_iff.mpr (RatioInterval.overlap_congr (same_refl _)
          (RatioInterval.mul_congr (point_congr e) (same_refl J))
          ((RatioInterval.overlap_self_iff _).mpr (RatioInterval.ordered_mul (point p) J)))))
    (fun h => h.elim (fun z hz =>
      let V := (F.map n).toFun (point z)
      let k := V.lower
      have oz : Ordered (point z) := RatioInterval.ordered_point z
      have hk : Inside (point k) V :=
        RatioInterval.Sequence.left_inside ((F.map n).ordered _ oz (inside_trans hz.left hC))
      have inJ : Inside (point k) J := inside_trans hk ((F.map n).inside _ _ oz hz.left hC)
      have inK : Inside (point k) K := inside_trans hk ((F.map n).inside _ _ oz hz.right hI)
      have split := FiniteRatio.sub_mul q p k
      RatioInterval.overlap_of_inside (RatioInterval.ordered_point ((q.sub p).mul k))
        (inside_trans (inside_of_same (point_congr split))
          (RatioInterval.inside_add (point_mul_inside (portion_nonneg C y) inJ)
            (RatioInterval.inside_neg_iff.mpr (point_mul_inside (portion_nonneg C x) inJ))))
        (point_mul_inside step inK)))

private theorem overlap_portionSum (F : StreamExtension D) {a ℓ : FiniteRatio} (hℓ : Le zero ℓ)
    {x y : FiniteRatio} (hxy : Le x y) (hI : Inside ⟨x, y⟩ D) (n N : Nat)
    (hD : ∀ i, Nat.lt i N → Inside (cell a ℓ i) D) :
    RatioInterval.Overlap ((portionSum (F.map n).toFun a ℓ N (point y)).add
        (portionSum (F.map n).toFun a ℓ N (point x)).neg)
      ((point ((portion ⟨a, node a ℓ N⟩ y).sub (portion ⟨a, node a ℓ N⟩ x))).mul
        ((F.map n).toFun ⟨x, y⟩)) :=
  let K := (F.map n).toFun ⟨x, y⟩
  have oK : Ordered K := (F.map n).ordered _ hxy hI
  Nat.rec (motive := fun N => (∀ i, Nat.lt i N → Inside (cell a ℓ i) D) →
      RatioInterval.Overlap ((portionSum (F.map n).toFun a ℓ N (point y)).add
          (portionSum (F.map n).toFun a ℓ N (point x)).neg)
        ((point ((portion ⟨a, node a ℓ N⟩ y).sub (portion ⟨a, node a ℓ N⟩ x))).mul K))
    (fun _ =>
      have o : Ordered ⟨a, node a ℓ Nat.zero⟩ := FiniteRatio.ge_of_equivalent (node_zero a ℓ)
      have none (t : FiniteRatio) : Equivalent (portion ⟨a, node a ℓ Nat.zero⟩ t) zero :=
        FiniteRatio.le_antisymm (FiniteRatio.le_trans (portion_le_width o t)
          (FiniteRatio.le_of_equivalent (equivalent_trans
            (FiniteRatio.add_congr (node_zero a ℓ) (equivalent_refl _))
            (FiniteRatio.sub_self a)))) (portion_nonneg _ t)
      have flat := equivalent_trans (rationalRingLaws.sub_congr (none y) (none x))
        (FiniteRatio.sub_self zero)
      RatioInterval.overlap_congr (same_refl _)
        (same_symm (same_trans (RatioInterval.mul_congr (point_congr flat) (same_refl K))
          (RatioInterval.zero_mul K)))
        (overlap_sub_zero_iff.mpr ((RatioInterval.overlap_self_iff (point zero)).mpr
          (FiniteRatio.le_refl zero))))
    (fun N ih hD =>
      let C := cell a ℓ N
      let W : RatioInterval := ⟨a, node a ℓ N⟩
      have oC : Ordered C := ordered_cell hℓ N
      have cut (t : FiniteRatio) : Equivalent (portion ⟨a, node a ℓ N.succ⟩ t)
          ((portion W t).add (portion C t)) :=
        portion_add (FiniteRatio.le_congr (node_zero a ℓ) (equivalent_refl _)
          (node_le hℓ (Nat.zero_le N))) oC t
      have whole : Equivalent
          (((portion W y).sub (portion W x)).add ((portion C y).sub (portion C x)))
          ((portion ⟨a, node a ℓ N.succ⟩ y).sub (portion ⟨a, node a ℓ N.succ⟩ x)) :=
        equivalent_symm (equivalent_trans (rationalRingLaws.sub_congr (cut y) (cut x))
          (rearrange _ _ _ _))
      have grow (I : RatioInterval) : Le zero ((portion I y).sub (portion I x)) :=
        FiniteRatio.sub_nonneg_iff.mpr (portion_mono I hxy)
      RatioInterval.overlap_congr
        (same_symm (difference_add _ _ _ _))
        (same_trans (same_symm (RatioInterval.add_point_mul (grow W) (grow C) oK))
          (RatioInterval.mul_congr (point_congr whole) (same_refl K)))
        (RatioInterval.overlap_add (ih (fun i l => hD i (Nat.le_succ_of_le l)))
          (F.overlap_piece n oC (hD N (Nat.lt_succ_self N)) hxy hI))) N hD

/-- The indefinite integral of `F` is a primitive of `F` on the whole domain: for rational `x ≤ y`
in `D` the difference of its values at `y` and `x` overlaps `(y - x) F([x, y])` at every level. -/
theorem primitive_indefinite (F : StreamExtension D) : F.Primitive F.indefinite.value D :=
  fun x y l h n =>
    have oD := domain_ordered (I := ⟨x, y⟩) l h
    have hx : Inside (point x) D := And.intro h.left (FiniteRatio.le_trans l h.right)
    have hy : Inside (point y) D := And.intro (FiniteRatio.le_trans h.left l) h.right
    have moved := equivalent_trans
      (rationalRingLaws.sub_congr (portion_domain (n := n) hy) (portion_domain (n := n) hx))
      (prove rationalRing rationalRingLaws
        (.cons y (.cons x (.cons D.lower (Variables.nil rationalRing))))
        (.sub (.sub e0 e2) (.sub e1 e2)) (.sub e0 e1) rfl)
    RatioInterval.overlap_congr (same_refl _)
      (RatioInterval.mul_congr (point_congr moved) (same_refl _))
      (F.overlap_portionSum (pieceLength_nonneg oD n) l h n _
        (fun _ g => cell_pieceLength_inside oD n g))

/-- The indefinite integral is zero at the lower end of the domain. -/
theorem indefinite_lower (F : StreamExtension D) (oD : Ordered D) :
    RatioInterval.Sequence.Same (F.indefinite.value D.lower) (RatioInterval.Sequence.const zero) :=
  fun n => RatioInterval.sum_ind (fun I => Same I (point zero)) (same_refl _)
    (fun _ _ h g => same_trans (RatioInterval.add_congr h g) (RatioInterval.zero_add _)) _
    (fun _ l => same_trans (RatioInterval.mul_congr (point_congr
        (portion_of_le (cell_pieceLength_inside oD n l).left)) (same_refl _))
      (RatioInterval.zero_mul _))

/-- For rational `x ≤ y` in `D` the integral of `F` from `x` to `y` overlaps the difference of the
values of the indefinite integral at `y` and `x`, at every level. -/
theorem overlap_enclosure_indefinite (F : StreamExtension D) {x y : FiniteRatio} (l : Le x y)
    (h : Inside ⟨x, y⟩ D) : RatioInterval.Sequence.Overlap (F.enclosure x y)
      (RatioInterval.Sequence.add (F.indefinite.value y)
        (RatioInterval.Sequence.neg (F.indefinite.value x))) :=
  (F.primitive_iff (inside_refl D) (fun _ hz => F.indefinite.convergent_value hz)).mp
    F.primitive_indefinite x y l h

/-- The value of the indefinite integral at a rational point `x` of `D` overlaps the integral of `F`
from the lower end of `D` to `x`, at every level. -/
theorem overlap_indefinite (F : StreamExtension D) {x : FiniteRatio} (h : Inside (point x) D) :
    RatioInterval.Sequence.Overlap (F.enclosure D.lower x) (F.indefinite.value x) :=
  have oD : Ordered D := FiniteRatio.le_trans h.left h.right
  RatioInterval.Sequence.overlap_congr (fun _ => same_refl _)
    (fun n => same_trans (RatioInterval.add_congr (same_refl _)
        (RatioInterval.neg_congr (F.indefinite_lower oD n)))
      (RatioInterval.Sequence.sub_zero_same _))
    (F.overlap_enclosure_indefinite h.left (And.intro (FiniteRatio.le_refl _) h.right))

end StreamExtension

end Omega.Integral
