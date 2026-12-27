/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaMath.Arithmetic.Euclidean.EuclidLemma
public import OmegaMath.Combinatorics.ClosedWalks
public import OmegaMath.Geometry.FiniteGeometry.Count

/-!
Omega original.

Order-reversing bijections of the subspaces of `K ^ d` for a finite division ring `K` and `d ≥ 3`
have a one-dimensional subspace inside its own image. The proof counts closed walks on vectors,
where `x` is related to `y` when `x` lies in the image of the span of `y`. Two such steps from
`x` to `y` pass through the vectors of the intersection of two subspaces, which is not zero when
`d ≥ 3`, so their number is divisible by `q = |K|`. For a prime `l` that divides `q` the number of
closed walks of length `l` is therefore divisible by `l`, and so is the number of vectors in the
image of their own span. Zero is one of these vectors, and it cannot be the only one.
-/

noncomputable section

@[expose] public section

namespace Omega.FiniteGeometry

open Omega Omega.FiniteCount Omega.Arithmetic Subspace

variable {A : Type u} {relation : A → A → Prop} {R : RingOps A relation} {d q : Nat}

/-! ### Images of lines under order isomorphisms -/

/-- A subspace has a nonzero vector, or it lies in every subspace. -/
theorem nonzero_or_least (law : R.Laws) (hK : HasNumbering R.eqv q) (U : Subspace R d) :
    Or (Exists fun v => And (U.Has v) (Not (VecEq R v (zero R)))) (∀ W, Le U W) :=
  match HasCount.exists_or_forall (vecEquivalence law) (hasCard_vectors law hK d)
      (Q := fun v => And (U.Has v) (Not (VecEq R v (zero R))))
      (S := fun v => U.Has v → VecEq R v (zero R))
      (fun _ _ e h u => (vecEquivalence law).trans ((vecEquivalence law).symm e)
        (h (has_congr ((vecEquivalence law).symm e) u)))
      (fun v _ => match U.has_or_not v, vecEq_or_not law hK v (zero R) with
        | .inr n, _ => .inr (fun h => False.elim (n h))
        | _, .inl z => .inr (fun _ => z)
        | .inl h, .inr n => .inl ⟨h, n⟩) with
  | .inl ⟨v, _, h⟩ => .inl ⟨v, h⟩
  | .inr all => .inr (fun W v h =>
      has_congr ((vecEquivalence law).symm (all v True.intro h)) W.has_zero)

/-- An order isomorphism of the subspaces sends the span of a vector into the span of a vector. -/
theorem exists_image_span (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    {f g : Subspace R d → Subspace R d} (hf : ∀ U W, Le U W → Le (f U) (f W))
    (hg : ∀ U W, Le U W → Le (g U) (g W)) (gf : ∀ U, Same (g (f U)) U)
    (fg : ∀ U, Same (f (g U)) U) {L : Subspace R d} {x : Vec A d} (hL : L.IsSpan x) :
    Exists fun u => Exists fun M : Subspace R d => And (M.IsSpan u) (Le (f L) M) :=
  match nonzero_or_least law hK (f L) with
  | .inr least =>
    let ⟨M, hM⟩ := exists_span law hK (zero R)
    ⟨zero R, M, hM, least M⟩
  | .inl ⟨u, hu, nonzero⟩ =>
    let ⟨M, hM⟩ := exists_span law hK u
    match nonzero_or_least law hK (g M) with
    | .inr least =>
      let ⟨Z, hZ⟩ := exists_span law hK (zero R)
      have small : Le M Z := fun v h =>
        (fg Z v).mp (hf (g M) (g Z) (least (g Z)) v ((fg M v).mpr h))
      let ⟨a, e⟩ := (hZ u).mp (small u (hM.self law))
      False.elim (nonzero (fun i => law.trans (e i) (law.mul_zero a)))
    | .inl ⟨y, hy, ny⟩ =>
      have inL : L.Has y := (gf L y).mp (hg M (f L) ((hM.le_iff law).mpr hu) y hy)
      let ⟨a, e⟩ := hL.exchange law div hK inL ny
      have back : Le L (g M) := (hL.le_iff law).mpr
        (has_congr (fun i => law.symm (e i)) (has_smul a hy))
      ⟨u, M, hM, fun v h => (fg M v).mp (hf L (g M) back v h)⟩

/-- **Two images meet.** For `d ≥ 3` let `f` be an order-reversing bijection of the subspaces and
`g` its order-reversing inverse. The image under `g` of the span of one vector and the image
under `f` of the span of another have a common nonzero vector. -/
theorem exists_common_vector (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (three : Nat.le Nat.zero.succ.succ.succ d) {f g : Subspace R d → Subspace R d}
    (hf : Reversing f) (hg : Reversing g) (gf : ∀ U, Same (g (f U)) U)
    (fg : ∀ U, Same (f (g U)) U) {L M : Subspace R d} {x y : Vec A d} (hL : L.IsSpan x)
    (hM : M.IsSpan y) :
    Exists fun z => And (And ((g L).Has z) ((f M).Has z)) (Not (VecEq R z (zero R))) :=
  let same := sameEquivalence (R := R) (d := d)
  let ⟨u, N, hN, le⟩ := exists_image_span law div hK (f := fun U => g (g U)) (g := fun U => f (f U))
    (fun _ _ h => hg _ _ (hg _ _ h)) (fun _ _ h => hf _ _ (hf _ _ h))
    (fun U => same.trans (hf.congr (fg (g U))) (fg U))
    (fun U => same.trans (hg.congr (gf (f U))) (gf U)) hL
  let ⟨X, hX⟩ := exists_span_pair law hK u y
  have hu : Le N X := (hN.le_iff law).mpr ((hX u).mpr ⟨R.one, R.zero, fun i => law.symm (law.trans
    (law.add_congr (law.one_mul (u i)) (law.zero_mul (y i))) (law.add_zero (u i)))⟩)
  have hy : Le M X := (hM.le_iff law).mpr ((hX y).mpr ⟨R.zero, R.one, fun i => law.symm (law.trans
    (law.add_congr (law.zero_mul (u i)) (law.one_mul (y i))) (law.zero_add (y i)))⟩)
  match nonzero_or_least law hK (f X) with
  | .inl ⟨z, hz, n⟩ => ⟨z, ⟨(fg (g L) z).mp (hf _ _ le z (hf _ _ hu z hz)), hf _ _ hy z hz⟩, n⟩
  | .inr least =>
    let ⟨v, no⟩ := exists_not_combination law div hK three u y
    False.elim (no ((hX v).mp ((gf X v).mp (hg _ _ (least (f (top R d))) v
      ((gf (top R d) v).mpr (has_top v))))))

/-! ### Self-orthogonal vectors -/

/-- The vector `x` lies in the image under `f` of the span of `y`. -/
def Orthogonal (f : Subspace R d → Subspace R d) (x y : Vec A d) : Prop :=
  Exists fun L : Subspace R d => And (L.IsSpan y) ((f L).Has x)

/-- Orthogonality can be tested on any span of the second vector. -/
theorem orthogonal_iff (law : R.Laws) {f : Subspace R d → Subspace R d} (hf : Reversing f)
    {x y : Vec A d} {L : Subspace R d} (hL : L.IsSpan y) :
    Iff (Orthogonal f x y) ((f L).Has x) :=
  ⟨fun ⟨M, hM, h⟩ => hf L M ((hL.le_iff law).mpr (hM.self law)) x h, fun h => ⟨L, hL, h⟩⟩

/-- Orthogonality can be read from the inverse map on a span of the first vector. -/
theorem orthogonal_iff_inverse (law : R.Laws) (hK : HasNumbering R.eqv q)
    {f g : Subspace R d → Subspace R d} (hf : Reversing f) (hg : Reversing g)
    (gf : ∀ U, Same (g (f U)) U) (fg : ∀ U, Same (f (g U)) U) {x y : Vec A d} {L : Subspace R d}
    (hL : L.IsSpan x) : Iff (Orthogonal f x y) ((g L).Has y) :=
  let ⟨M, hM⟩ := exists_span law hK y
  Iff.trans (orthogonal_iff law hf hM)
    ⟨fun h => hg L (f M) ((hL.le_iff law).mpr h) y ((gf M y).mpr (hM.self law)),
      fun h => hf M (g L) ((hM.le_iff law).mpr h) x ((fg L x).mpr (hL.self law))⟩

/-- Orthogonality respects the comparison of vectors. -/
theorem orthogonal_congr (law : R.Laws) {f : Subspace R d → Subspace R d}
    {x x' y y' : Vec A d} (hx : VecEq R x x') (hy : VecEq R y y') (h : Orthogonal f x y) :
    Orthogonal f x' y' :=
  let ⟨L, hL, m⟩ := h
  ⟨L, fun v => Iff.trans (hL v) ⟨fun ⟨a, e⟩ => ⟨a, fun i => law.trans (e i) (law.mul_left a (hy i))⟩,
    fun ⟨a, e⟩ => ⟨a, fun i => law.trans (e i) (law.mul_left a (law.symm (hy i)))⟩⟩, has_congr hx m⟩

/-- **The number of self-orthogonal vectors is divisible by every prime factor of `|K|`.** Let
`d ≥ 3` and let `f` be an order-reversing bijection of the subspaces of `K ^ d` whose inverse also
reverses order. Then the number of vectors that lie in the image of their own span, zero
included, is divisible by every prime `l` that divides the number of scalars. -/
theorem dvd_card_self_orthogonal (law : R.Laws) (div : R.IsDivision)
    (hK : HasNumbering R.eqv q) (three : Nat.le Nat.zero.succ.succ.succ d)
    {f g : Subspace R d → Subspace R d} (hf : Reversing f) (hg : Reversing g)
    (gf : ∀ U, Same (g (f U)) U) (fg : ∀ U, Same (f (g U)) U) {l : Nat} (prime : IsPrime l)
    (factor : Arithmetic.Dvd l q) {t : Nat}
    (count : HasCount (VecEq R) (fun v => Orthogonal f v v) t) : Arithmetic.Dvd l t :=
  have hV := vecEquivalence (d := d) law
  let ⟨enter, back, congr, be, eb⟩ := HasNumbering.functions (scalarEquivalence law) hK d
  let T (i j : FiniteIndex (Nat.pow q d)) : Prop := Orthogonal f (back i) (back j)
  have number {P : Vec A d → Prop} (hP : Respects (VecEq R) P) {n : Nat}
      (h : HasCount (VecEq R) P n) : HasCount Eq (fun i => P (back i)) n :=
    HasCount.image eqEquivalence h enter (fun v p => hP _ _ (hV.symm (be v)) p)
      (fun a b _ _ e => congr a b e)
      (fun a b _ _ e => hV.trans (hV.symm (be a))
        (Eq.subst (motive := fun i => VecEq R (back i) b) e.symm (be b)))
      (fun i p => ⟨back i, p, (eb i).symm⟩)
  have decided (i j) : Or (T i j) (Not (T i j)) :=
    let ⟨L, hL⟩ := exists_span law hK (back j)
    match (f L).has_or_not (back i) with
    | .inl h => .inl ((orthogonal_iff law hf hL).mpr h)
    | .inr n => .inr (fun h => n ((orthogonal_iff law hf hL).mp h))
  let ⟨n, walks⟩ := ClosedWalks.exists_count (hasCard_index _) decided l
  let ⟨c, sum⟩ := ClosedWalks.count_congruent prime walks
    (number (fun _ _ e h => orthogonal_congr law e e h) count)
  let ⟨a, whole⟩ : Arithmetic.Dvd l n := ClosedWalks.dvd_count
    (fun _ _ => HasCount.rel_or_not eqEquivalence (hasCard_index _) True.intro True.intro)
    (fun i j =>
      let ⟨L, hL⟩ := exists_span law hK (back i)
      let ⟨M, hM⟩ := exists_span law hK (back j)
      let P (v : Vec A d) : Prop := And ((g L).Has v) ((f M).Has v)
      have linear : IsLinear R P := ⟨fun _ _ e h => ⟨has_congr e h.left, has_congr e h.right⟩,
        ⟨(g L).has_zero, (f M).has_zero⟩,
        fun _ _ h k => ⟨has_add h.left k.left, has_add h.right k.right⟩,
        fun a _ h => ⟨has_smul a h.left, has_smul a h.right⟩⟩
      let ⟨_, hz, nonzero⟩ := exists_common_vector law div hK three hf hg gf fg hL hM
      let ⟨_, _, hm⟩ := HasCard.count hV (hasCard_vectors law hK d) (Q := P) linear.left
        (fun v => match (g L).has_or_not v, (f M).has_or_not v with
          | .inl p, .inl r => .inl ⟨p, r⟩
          | .inr no, _ => .inr (fun h => no h.left)
          | _, .inr no => .inr (fun h => no h.right))
      let ⟨b, e⟩ := dvd_count law div hK linear hz nonzero hm
      let ⟨k, e'⟩ := factor
      ⟨Nat.mul k b, HasCount.congr (Eq.subst (motive := HasCount Eq _)
          (e.trans ((congrArg (fun t => Nat.mul t b) e').trans (Nat.mul_assoc l k b)))
          (number linear.left hm))
        (fun _ => ⟨fun h => ⟨(orthogonal_iff_inverse law hK hf hg gf fg hL).mpr h.left,
            (orthogonal_iff law hf hM).mpr h.right⟩,
          fun h => ⟨(orthogonal_iff_inverse law hK hf hg gf fg hL).mp h.left,
            (orthogonal_iff law hf hM).mp h.right⟩⟩)⟩)
    prime.left walks
  ⟨Nat.sub a c, (Nat.add_sub_cancel t (Nat.mul l c)).symm.trans
    ((congrArg (fun s => Nat.sub s (Nat.mul l c)) (sum.symm.trans whole)).trans
      (Nat.mul_sub l a c).symm)⟩

/-- **Every anti-automorphism of the subspaces has a self-orthogonal line in dimension at least
three.** Let `K` be a finite division ring and `d ≥ 3`. For every order-reversing bijection `perp`
of the subspaces of `K ^ d` whose inverse also reverses order, some one-dimensional subspace `U` is
contained in `perp U`. Neither involutivity nor a complement law is assumed. The space is
`K ^ d` and subspaces have a Boolean membership function; both restrict the classical statement
for spaces of any dimension above two and arbitrary subspaces. -/
theorem exists_self_orthogonal (law : R.Laws) (div : R.IsDivision) (hK : HasNumbering R.eqv q)
    (three : Nat.le Nat.zero.succ.succ.succ d) (perp inv : Subspace R d → Subspace R d)
    (hp : Reversing perp) (hi : Reversing inv) (left : ∀ U, Same (inv (perp U)) U)
    (right : ∀ U, Same (perp (inv U)) U) :
    Exists fun U : Subspace R d => And U.IsLine (Le U (perp U)) :=
  have hV := vecEquivalence (d := d) law
  have hcard := one_lt_card law div (hK.hasCard (scalarEquivalence law))
  have decided (v : Vec A d) : Or (Orthogonal perp v v) (Not (Orthogonal perp v v)) :=
    let ⟨L, hL⟩ := exists_span law hK v
    match (perp L).has_or_not v with
    | .inl h => .inl ((orthogonal_iff law hp hL).mpr h)
    | .inr n => .inr (fun h => n ((orthogonal_iff law hp hL).mp h))
  match HasCount.exists_or_forall hV (hasCard_vectors law hK d)
      (Q := fun v => And (Orthogonal perp v v) (Not (VecEq R v (zero R))))
      (S := fun v => Orthogonal perp v v → VecEq R v (zero R))
      (fun _ _ e h o => hV.trans (hV.symm e) (h (orthogonal_congr law (hV.symm e) (hV.symm e) o)))
      (fun v _ => match decided v, vecEq_or_not law hK v (zero R) with
        | .inr n, _ => .inr (fun h => False.elim (n h))
        | _, .inl z => .inr (fun _ => z)
        | .inl h, .inr n => .inl ⟨h, n⟩) with
  | .inl ⟨v, _, ⟨L, hL, h⟩, nonzero⟩ => ⟨L, ⟨v, nonzero, hL⟩, (hL.le_iff law).mpr h⟩
  | .inr all =>
    let ⟨_, prime, factor⟩ := exists_prime_dvd q
      (fun e => Nat.lt_irrefl _ (Eq.subst (motive := Nat.lt Nat.zero.succ) e hcard))
    let ⟨Z, hZ⟩ := exists_span law hK (zero (d := d) R)
    False.elim (prime.not_dvd_one (dvd_card_self_orthogonal law div hK three hp hi left right prime
      factor (hasCount_one (zero R) ⟨Z, hZ, (perp Z).has_zero⟩ (fun v => all v True.intro))))

end Omega.FiniteGeometry
