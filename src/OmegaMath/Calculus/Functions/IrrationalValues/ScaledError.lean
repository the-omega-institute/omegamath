/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.Euclidean.Coprime
public import OmegaMath.Calculus.Functions.Exponential.Series
public import OmegaMath.Calculus.Functions.IrrationalValues.LinearForms

/-!
Omega original.

The scaled errors `q d ^ m (2 m)! (p / q - Σ_{k ≤ m} (c / d) ^ k / (2 k)!)` exceed every geometric
sequence when `c`, `d` and `q` are not zero. If one of them were small, all earlier ones would be
small as well. Then a difference of order `2 m + 1` would be smaller than `(2 m)!`. For a suitable
`m` this difference is a multiple of `(2 m)!` by a factor that is not divisible by `2 m + 1`, so it
is at least `(2 m)!`. For `p = 0` the differences of order `n` are multiples of `n!`, so they vanish
for all large `n`, and a recurrence of order two carries this down to `q = 0`.
-/

noncomputable section

@[expose] public section

namespace Omega.LinearForms

open Omega.Polynomial (Expr proveOf₂ e0 e1 e2 e3 e4 e5 e6 e7)
open JetSeq (factorial factorial_succ)
open Arithmetic (gcd)

/-! ### Factorials grow faster than powers -/

/-- For all natural numbers `K` and `G` the inequality `K G ^ n < n!` holds from some `n` on. -/
theorem eventually_lt_factorial (K G : Nat) :
    Exists fun N : Nat => ∀ n, Nat.le N n → Nat.lt (K.mul (G.pow n)) (factorial n) :=
  let two := Nat.one.succ
  let c := two.mul G
  let T := c.pow c
  (Arithmetic.eq_zero_or_pos G).elim
    (fun e => Exists.intro Nat.one (fun n l =>
      Nat.casesOn (motive := fun n => Nat.le Nat.one n → Nat.lt (K.mul (G.pow n)) (factorial n)) n
        (fun l => (Nat.not_succ_le_zero _ l).elim)
        (fun n _ => Eq.subst (motive := fun t => Nat.lt t (factorial n.succ))
          ((congrArg (fun g => K.mul ((G.pow n).mul g)) e).symm) (Nat.zero_lt_succ _)) l))
    (fun hG =>
      have hc : Nat.lt Nat.zero c := Arithmetic.mul_pos (Nat.zero_lt_succ _) hG
      Exists.intro ((K.mul T).add c) (fun n l =>
        have below : Nat.lt (K.mul T) (two.pow n) :=
          Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ c) l) (FiniteRatio.lt_two_pow n)
        have up : Nat.le (c.pow n) (T.mul (factorial n)) :=
          Nat.le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hc))
            (PowerSeries.pow_mul_pow_sub_le c n)
        have scaled : Nat.lt ((K.mul T).mul (G.pow n)) ((two.pow n).mul (G.pow n)) :=
          Nat.mul_lt_mul_of_pos_right below (Nat.pow_pos hG)
        have total : Nat.lt (T.mul (K.mul (G.pow n))) (T.mul (factorial n)) :=
          Nat.lt_of_lt_of_le (Eq.subst (motive := fun t => Nat.lt t ((two.pow n).mul (G.pow n)))
              (((congrArg (fun t => Nat.mul t (G.pow n)) (Nat.mul_comm K T))).trans
                (Nat.mul_assoc T K (G.pow n))) scaled)
            (Eq.subst (motive := fun t => Nat.le t (T.mul (factorial n))) (Nat.mul_pow two G n) up)
        (Nat.lt_or_ge (K.mul (G.pow n)) (factorial n)).elim (fun l => l)
          (fun l => (Nat.not_lt_of_le (Nat.mul_le_mul_left T l) total).elim)))

/-! ### A difference that is not zero -/

/-- The absolute value of a power is the power of the absolute value. -/
theorem natAbs_powNat (a : Int) (n : Nat) :
    Eq (intRing.powNat a n).natAbs (a.natAbs.pow n) :=
  Nat.rec (motive := fun n => Eq (intRing.powNat a n).natAbs (a.natAbs.pow n)) rfl
    (fun n ih => (Int.natAbs_mul a (intRing.powNat a n)).trans
      ((congrArg a.natAbs.mul ih).trans (Nat.mul_comm a.natAbs (a.natAbs.pow n)))) n

private theorem gcd_odd {a m : Nat} (h : Arithmetic.Dvd a m) : Eq (gcd (m.add m).succ a) Nat.one :=
  (Arithmetic.gcd_eq_one_iff _ _).mpr (fun _ hd ha =>
    have hm := Arithmetic.dvd_trans ha h
    Arithmetic.dvd_one (Arithmetic.dvd_of_dvd_add_right (Arithmetic.dvd_add hm hm) hd))

/-- If `c`, `d` and `p` divide `m > 0`, the difference of order `2 m + 1` at `m` of the scaled
errors has absolute value at least `(2 m)!`. -/
theorem evenFactorial_le_natAbs (c d p q : Int) {m : Nat} (hm : Nat.lt Nat.zero m)
    (hc : Arithmetic.Dvd c.natAbs m) (hd : Arithmetic.Dvd d.natAbs m)
    (hp : Arithmetic.Dvd p.natAbs m) :
    Nat.le (evenFactorial m)
      (difference c (scaledError c d p q) (m.add m).succ m).natAbs :=
  let N := (m.add m).succ
  let E := evenFactorial m
  let X := (intRing.powNat d m).mul (intRing.powNat c N)
  let R := difference c (scaledError c d p q) N m
  (fits_difference c d p q N m).elim fun A hA => hA.elim fun B hB =>
    let W := (p.mul X).add ((Int.ofNat N).mul ((p.mul A).add B))
    have factor : Eq R ((Int.ofNat E).mul W) :=
      proveOf₂ intRingLaws (.cons (Int.ofNat E) (.cons p (.cons X (.cons (Int.ofNat N)
          (.cons (Int.ofNat (factorial N)) (.cons A (.cons B (.cons R (.nil intRing)))))))))
        e7 (e0.mul ((e1.mul e2).add (e3.mul ((e1.mul e5).add e6))))
        .one e7 (((e0.mul e1).mul (e2.add (e3.mul e5))).add (e4.mul e6))
        e6 e4 (e3.mul e0) hB (congrArg Int.ofNat (factorial_succ (m.add m))) rfl
    have size : Eq (p.mul X).natAbs
        (p.natAbs.mul ((d.natAbs.pow m).mul (c.natAbs.pow N))) :=
      (Int.natAbs_mul p X).trans (congrArg p.natAbs.mul
        ((Int.natAbs_mul (intRing.powNat d m) (intRing.powNat c N)).trans
          (Eq.map₂ Nat.mul (natAbs_powNat d m) (natAbs_powNat c N))))
    have coprime : Eq (gcd N (p.natAbs.mul ((d.natAbs.pow m).mul (c.natAbs.pow N)))) Nat.one :=
      (Arithmetic.gcd_mul_eq_one_iff _ _ _).mpr (And.intro (gcd_odd hp)
        ((Arithmetic.gcd_mul_eq_one_iff _ _ _).mpr (And.intro
          (Arithmetic.gcd_pow_eq_one (gcd_odd hd) m) (Arithmetic.gcd_pow_eq_one (gcd_odd hc) N))))
    have ne : Not (Eq W Int.zero) := fun z =>
      have back : Eq (p.mul X) ((Int.ofNat N).mul ((p.mul A).add B).neg) :=
        Polynomial.proveOf intRingLaws (.cons (p.mul X) (.cons (Int.ofNat N)
          (.cons ((p.mul A).add B) (.nil intRing)))) e0 (e1.mul e2.neg) .one
          (e0.add (e1.mul e2)) .zero z rfl
      have divides : Arithmetic.Dvd N (p.natAbs.mul ((d.natAbs.pow m).mul (c.natAbs.pow N))) :=
        Exists.intro ((p.mul A).add B).neg.natAbs
          (size.symm.trans ((congrArg Int.natAbs back).trans (Int.natAbs_mul _ _)))
      have one : Eq N Nat.one :=
        (Arithmetic.gcd_eq_one_iff _ _).mp coprime N (Arithmetic.dvd_refl N) divides
      Nat.lt_irrefl Nat.zero (Eq.subst (motive := Nat.lt Nat.zero)
        (Nat.eq_zero_of_add_eq_zero (Nat.succ.inj one)).left hm)
    Nat.le_trans (Nat.le_mul_of_pos_right E
      (Nat.pos_of_ne_zero (fun z => ne (Int.natAbs_eq_zero.mp z))))
      (Nat.le_of_eq ((congrArg Int.natAbs factor).trans (Int.natAbs_mul (Int.ofNat E) W)).symm)

/-! ### Upper bounds -/

/-- If `|s j| ≤ K g ^ j` for `m ≤ j ≤ m + n` and `|c| ≤ g`, the difference of order `n` at `m` is at
most `K g ^ m (2 g) ^ n` in absolute value. -/
theorem natAbs_difference_le {c : Int} {s : Nat → Int} {K g : Nat} (hc : Nat.le c.natAbs g)
    (n : Nat) : ∀ m : Nat,
      (∀ j, Nat.le j n → Nat.le (s (m.add j)).natAbs (K.mul (g.pow (m.add j)))) →
      Nat.le (difference c s n m).natAbs (K.mul ((g.pow m).mul ((g.add g).pow n))) :=
  Nat.rec (motive := fun n => ∀ m : Nat,
      (∀ j, Nat.le j n → Nat.le (s (m.add j)).natAbs (K.mul (g.pow (m.add j)))) →
      Nat.le (difference c s n m).natAbs (K.mul ((g.pow m).mul ((g.add g).pow n))))
    (fun m h => Nat.le_trans (h Nat.zero (Nat.le_refl _))
      (Nat.le_of_eq (congrArg K.mul (Nat.mul_one (g.pow m)).symm)))
    (fun n ih m h =>
      let P := (g.add g).pow n
      have first := ih m (fun j l => h j (Nat.le_succ_of_le l))
      have second := ih m.succ (fun j l => Eq.subst (motive := fun t =>
          Nat.le (s t).natAbs (K.mul (g.pow t))) (Nat.succ_add_eq_add_succ m j).symm
        (h j.succ (Nat.succ_le_succ l)))
      have sum : Eq ((g.mul (K.mul ((g.pow m).mul P))).add (K.mul (((g.pow m).mul g).mul P)))
          (K.mul ((g.pow m).mul (P.mul (g.add g)))) :=
        Int.ofNat_inj.mp (Polynomial.prove intRing intRingLaws (.cons (Int.ofNat g)
            (.cons (Int.ofNat K) (.cons (Int.ofNat (g.pow m)) (.cons (Int.ofNat P)
              (.nil intRing)))))
          ((e0.mul (e1.mul (e2.mul e3))).add (e1.mul ((e2.mul e0).mul e3)))
          (e1.mul (e2.mul (e3.mul (e0.add e0)))) rfl)
      Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans (Nat.add_le_add
        (Nat.le_trans (Nat.le_of_eq (Int.natAbs_mul _ _)) (Nat.mul_le_mul hc first))
        (Nat.le_trans (Nat.le_of_eq (Int.natAbs_neg _)) second)) (Nat.le_of_eq sum))) n

/-- A bound `K G ^ (m + 1)` for the scaled error at `m + 1` gives the bound `K G ^ m` at `m`, if
`G ≤ m + 1`. -/
theorem natAbs_scaledError_le_of_succ {c d q : Int} (p : Int) {K G : Nat}
    (hd : Not (Eq d Int.zero)) (hG : Nat.lt Nat.zero G) (hc : Nat.le c.natAbs G)
    (hq : Nat.le q.natAbs K) {m : Nat} (hm : Nat.le G m.succ)
    (h : Nat.le (scaledError c d p q m.succ).natAbs (K.mul (G.pow m.succ))) :
    Nat.le (scaledError c d p q m).natAbs (K.mul (G.pow m)) :=
  let s := scaledError c d p q
  let D := (Int.ofNat (weight m)).mul d
  let g := G.pow m
  have split : Eq (D.mul (s m)) ((s m.succ).add ((intRing.powNat c m.succ).mul q)) :=
    Polynomial.prove intRing intRingLaws (.cons (D.mul (s m))
      (.cons ((intRing.powNat c m.succ).mul q) (.nil intRing))) e0 ((e0.add e1.neg).add e1) rfl
  have small : Nat.le ((intRing.powNat c m.succ).mul q).natAbs ((G.pow m.succ).mul K) :=
    Nat.le_trans (Nat.le_of_eq ((Int.natAbs_mul _ _).trans
      (congrArg (fun t => Nat.mul t q.natAbs) (natAbs_powNat c m.succ))))
      (Nat.mul_le_mul (Nat.pow_le_pow_left hc m.succ) hq)
  have upper : Nat.le (D.natAbs.mul (s m).natAbs) ((G.add G).mul (K.mul g)) :=
    Nat.le_trans (Nat.le_of_eq ((Int.natAbs_mul D (s m)).symm.trans (congrArg Int.natAbs split)))
      (Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans (Nat.add_le_add h small)
        (Nat.le_of_eq (Int.ofNat_inj.mp (Polynomial.prove intRing intRingLaws
          (.cons (Int.ofNat G) (.cons (Int.ofNat K) (.cons (Int.ofNat g) (.nil intRing))))
          ((e1.mul (e2.mul e0)).add ((e2.mul e0).mul e1)) ((e0.add e0).mul (e1.mul e2)) rfl)))))
  have factor : Nat.le (G.add G) D.natAbs :=
    Nat.le_trans (Nat.add_le_add hm hm) (Nat.le_trans (Nat.le_mul_of_pos_right (m.succ.add m.succ)
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ m) (Nat.le_add_right m.succ m)))
      (Nat.le_trans (Nat.le_mul_of_pos_right (weight m)
        (Nat.pos_of_ne_zero (fun z => hd (Int.natAbs_eq_zero.mp z))))
        (Nat.le_of_eq (Int.natAbs_mul (Int.ofNat (weight m)) d).symm)))
  Nat.le_of_mul_le_mul_left (Nat.le_trans (Nat.mul_le_mul_right (s m).natAbs factor) upper)
    (Nat.lt_of_lt_of_le hG (Nat.le_add_right G G))

private theorem natAbs_scaledError_le_of_add {c d q : Int} (p : Int) {K G : Nat}
    (hd : Not (Eq d Int.zero)) (hG : Nat.lt Nat.zero G) (hc : Nat.le c.natAbs G)
    (hq : Nat.le q.natAbs K) (k : Nat) : ∀ m : Nat, Nat.le G m.succ →
      Nat.le (scaledError c d p q (m.add k)).natAbs (K.mul (G.pow (m.add k))) →
      Nat.le (scaledError c d p q m).natAbs (K.mul (G.pow m)) :=
  Nat.rec (motive := fun k => ∀ m : Nat, Nat.le G m.succ →
      Nat.le (scaledError c d p q (m.add k)).natAbs (K.mul (G.pow (m.add k))) →
      Nat.le (scaledError c d p q m).natAbs (K.mul (G.pow m)))
    (fun _ _ h => h)
    (fun k ih m l h => natAbs_scaledError_le_of_succ p hd hG hc hq l
      (ih m.succ (Nat.le_succ_of_le l) (Eq.subst (motive := fun t =>
          Nat.le (scaledError c d p q t).natAbs (K.mul (G.pow t)))
        (Nat.succ_add_eq_add_succ m k).symm h))) k

/-! ### The scaled errors are large -/

private theorem eventually_lt_of_ne_zero {c d p : Int} (hc : Not (Eq c Int.zero))
    (hd : Not (Eq d Int.zero)) (hp : Not (Eq p Int.zero)) (q : Int) (K g : Nat) :
    Exists fun N : Nat => ∀ m, Nat.le N m →
      Nat.lt (K.mul (g.pow m)) (scaledError c d p q m).natAbs :=
  let L := K.add q.natAbs
  let G := (g.add c.natAbs).succ
  let H := G.add G
  have pos {a : Int} (h : Not (Eq a Int.zero)) : Nat.lt Nat.zero a.natAbs :=
    Nat.pos_of_ne_zero (fun z => h (Int.natAbs_eq_zero.mp z))
  have hG : Nat.lt Nat.zero G := Nat.zero_lt_succ _
  have gG : Nat.le g G := Nat.le_succ_of_le (Nat.le_add_right g c.natAbs)
  have cG : Nat.le c.natAbs G := Nat.le_succ_of_le (Nat.le_add_left c.natAbs g)
  (eventually_lt_factorial (L.mul H) (G.mul H)).elim fun n₀ hn =>
    let P := p.natAbs.mul (c.natAbs.mul d.natAbs)
    let t := (n₀.add G).succ
    let m := P.mul t
    let n := (m.add m).succ
    have hP : Nat.lt Nat.zero P :=
      Arithmetic.mul_pos (pos hp) (Arithmetic.mul_pos (pos hc) (pos hd))
    have hm : Nat.le t m := Nat.le_mul_of_pos_left t hP
    have m₀ : Nat.le n₀ m := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_right n₀ G)) hm
    have mG : Nat.le G m := Nat.le_trans (Nat.le_succ_of_le (Nat.le_add_left G n₀)) hm
    have toP {a : Nat} (h : Arithmetic.Dvd a P) : Arithmetic.Dvd a m :=
      Arithmetic.dvd_trans h (Arithmetic.dvd_mul_right P t)
    have pP : Arithmetic.Dvd p.natAbs m := toP (Arithmetic.dvd_mul_right _ _)
    have cP : Arithmetic.Dvd c.natAbs m := toP (Arithmetic.dvd_trans
      (Arithmetic.dvd_mul_right _ d.natAbs) (Arithmetic.dvd_mul_left _ p.natAbs))
    have dP : Arithmetic.Dvd d.natAbs m := toP (Arithmetic.dvd_trans
      (Arithmetic.dvd_mul_left _ c.natAbs) (Arithmetic.dvd_mul_left _ p.natAbs))
    Exists.intro (m.add n) (fun M l => (Nat.lt_or_ge (K.mul (g.pow M))
        (scaledError c d p q M).natAbs).elim (fun h => h) (fun h =>
      have start : Nat.le (scaledError c d p q M).natAbs (L.mul (G.pow M)) :=
        Nat.le_trans h (Nat.mul_le_mul (Nat.le_add_right K q.natAbs) (Nat.pow_le_pow_left gG M))
      have all (j : Nat) (hj : Nat.le j n) :
          Nat.le (scaledError c d p q (m.add j)).natAbs (L.mul (G.pow (m.add j))) :=
        (Nat.le.dest (Nat.le_trans (Nat.add_le_add_left hj m) l)).elim fun k e =>
          natAbs_scaledError_le_of_add p hd hG cG (Nat.le_add_left q.natAbs K) k (m.add j)
            (Nat.le_succ_of_le (Nat.le_trans mG (Nat.le_add_right m j)))
            (Eq.subst (motive := fun i =>
              Nat.le (scaledError c d p q i).natAbs (L.mul (G.pow i))) e.symm start)
      have upper := natAbs_difference_le cG n m all
      have lower := evenFactorial_le_natAbs c d p q
        (Nat.lt_of_lt_of_le (Nat.zero_lt_succ _) hm) cP dP pP
      have arrange : Nat.le (L.mul ((G.pow m).mul (H.pow n)))
          ((L.mul H).mul ((G.mul H).pow (m.add m))) :=
        Nat.le_trans (Nat.mul_le_mul_left L (Nat.mul_le_mul_right (H.pow n)
            (Nat.pow_le_pow_right hG (Nat.le_add_right m m))))
          (Nat.le_of_eq ((Int.ofNat_inj.mp (Polynomial.prove intRing intRingLaws
            (.cons (Int.ofNat L) (.cons (Int.ofNat H) (.cons (Int.ofNat (G.pow (m.add m)))
              (.cons (Int.ofNat (H.pow (m.add m))) (.nil intRing)))))
            (e0.mul (e2.mul (e3.mul e1))) ((e0.mul e1).mul (e2.mul e3)) rfl)).trans
            (congrArg (L.mul H).mul (Nat.mul_pow G H (m.add m)).symm)))
      have contradiction := Nat.lt_of_le_of_lt (Nat.le_trans lower (Nat.le_trans upper arrange))
        (hn (m.add m) (Nat.le_trans m₀ (Nat.le_add_right m m)))
      (Nat.lt_irrefl _ contradiction).elim))

private theorem difference_zero_eq {c d q : Int} (hc : Not (Eq c Int.zero))
    (hd : Not (Eq d Int.zero)) {k : Nat}
    (h₂ : Eq (difference c (scaledError c d Int.zero q) k.succ.succ Nat.zero) Int.zero)
    (h₁ : Eq (difference c (scaledError c d Int.zero q) k.succ Nat.zero) Int.zero) :
    Eq (difference c (scaledError c d Int.zero q) k Nat.zero) Int.zero :=
  let s := scaledError c d Int.zero q
  let b : Nat → Int := fun m => (intRing.powNat c m).mul q
  let two := Int.one.add Int.one
  let K := Int.ofNat k
  let R := difference c s k Nat.zero
  let R' := difference c s k Nat.one
  have relation : Eq Int.zero ((((Int.zero.mul (intRing.powNat c k.succ.succ)).add
      ((two.mul d).mul ((Int.ofNat k.succ.succ).mul Int.zero)).neg).add
      (((two.add two).mul d).mul ((Int.ofNat k.succ.succ).mul ((Int.ofNat k.succ).mul R')))).add
        Int.zero.neg) :=
    Eq.subst (motive := fun t : Int => Eq Int.zero
        ((((Int.zero.mul (intRing.powNat c k.succ.succ)).add
          ((two.mul d).mul ((Int.ofNat k.succ.succ).mul Int.zero)).neg).add
          (((two.add two).mul d).mul
            ((Int.ofNat k.succ.succ).mul ((Int.ofNat k.succ).mul R')))).add t.neg))
      (difference_geometric (b := b) (fun m => Int.mul_assoc c (intRing.powNat c m) q) k.succ
        Nat.zero)
      (Eq.subst (motive := fun t : Int => Eq Int.zero
          ((((Int.zero.mul (intRing.powNat c k.succ.succ)).add
            ((two.mul d).mul ((Int.ofNat k.succ.succ).mul t)).neg).add
            (((two.add two).mul d).mul
              ((Int.ofNat k.succ.succ).mul ((Int.ofNat k.succ).mul R')))).add
            (difference c b k.succ.succ Nat.zero).neg)) h₁
        (h₂.symm.trans (difference_scaledError_zero c d Int.zero q k.succ.succ)))
  have product : Eq ((((((two.add two).mul d).mul c).mul (Int.ofNat k.succ.succ)).mul
      (Int.ofNat k.succ)).mul R) Int.zero :=
    let four := Expr.two.add Expr.two
    proveOf₂ intRingLaws (.cons c (.cons d (.cons K (.cons R (.cons R'
        (.cons (intRing.powNat c k.succ.succ) (.nil intRing)))))))
      (((((four.mul e1).mul e0).mul ((e2.add .one).add .one)).mul (e2.add .one)).mul e3) .zero
      (.neg .one) .zero ((((Expr.zero.mul e5).add
        ((Expr.two.mul e1).mul (((e2.add .one).add .one).mul .zero)).neg).add
        ((four.mul e1).mul (((e2.add .one).add .one).mul ((e2.add .one).mul e4)))).add
          Expr.zero.neg)
      (((four.mul e1).mul ((e2.add .one).add .one)).mul (e2.add .one))
      ((e0.mul e3).add e4.neg) .zero relation h₁ rfl
  have positive (n : Nat) : Not (Eq (Int.ofNat n.succ) Int.zero) := fun e =>
    Nat.noConfusion (Int.ofNat_inj.mp e)
  (Int.mul_eq_zero.mp product).elim (fun e => (Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero
    (Int.mul_ne_zero (positive _) hd) hc) (positive _)) (positive _) e).elim) (fun e => e)

private theorem exists_bound (f : Nat → Nat) (n : Nat) :
    Exists fun K : Nat => ∀ j, Nat.lt j n → Nat.le (f j) K :=
  Nat.rec (motive := fun n => Exists fun K : Nat => ∀ j, Nat.lt j n → Nat.le (f j) K)
    (Exists.intro Nat.zero (fun _ l => (Nat.not_succ_le_zero _ l).elim))
    (fun n ih => ih.elim fun K hK => Exists.intro (K.add (f n)) (fun j l =>
      (Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ l)).elim
        (fun e => Eq.subst (motive := fun i => Nat.le (f i) (K.add (f n))) e.symm
          (Nat.le_add_left (f n) K))
        (fun l => Nat.le_trans (hK j l) (Nat.le_add_right K (f n))))) n

private theorem eventually_lt_of_eq_zero {c d q : Int} (hc : Not (Eq c Int.zero))
    (hd : Not (Eq d Int.zero)) (hq : Not (Eq q Int.zero)) (K g : Nat) :
    Exists fun N : Nat => ∀ m, Nat.le N m →
      Nat.lt (K.mul (g.pow m)) (scaledError c d Int.zero q m).natAbs :=
  let s := scaledError c d Int.zero q
  let G := (g.add c.natAbs).succ
  have hG : Nat.lt Nat.zero G := Nat.zero_lt_succ _
  have gG : Nat.le g G := Nat.le_succ_of_le (Nat.le_add_right g c.natAbs)
  have cG : Nat.le c.natAbs G := Nat.le_succ_of_le (Nat.le_add_left c.natAbs g)
  (exists_bound (fun j => (s j).natAbs) G).elim fun K₀ h₀ =>
  let L := (K.add q.natAbs).add K₀
  (eventually_lt_factorial L (G.add G)).elim fun n₀ hn =>
    Exists.intro (n₀.succ.add G) (fun M l => (Nat.lt_or_ge (K.mul (g.pow M)) (s M).natAbs).elim
      (fun h => h) (fun h =>
      have start : Nat.le (s M).natAbs (L.mul (G.pow M)) :=
        Nat.le_trans h (Nat.mul_le_mul (Nat.le_trans (Nat.le_add_right K q.natAbs)
          (Nat.le_add_right _ K₀)) (Nat.pow_le_pow_left gG M))
      have all (j : Nat) (hj : Nat.le j M) : Nat.le (s j).natAbs (L.mul (G.pow j)) :=
        (Nat.lt_or_ge j G).elim
          (fun small => Nat.le_trans (h₀ j small) (Nat.le_trans (Nat.le_add_left K₀ _)
            (Nat.le_mul_of_pos_right L (Nat.pow_pos hG))))
          (fun large => (Nat.le.dest hj).elim fun k e =>
            natAbs_scaledError_le_of_add Int.zero hd hG cG (Nat.le_trans
                (Nat.le_add_left q.natAbs K) (Nat.le_add_right _ K₀)) k j
              (Nat.le_succ_of_le large) (Eq.subst (motive := fun i =>
                Nat.le (s i).natAbs (L.mul (G.pow i))) e.symm start))
      have vanish (n : Nat) (low : Nat.le n₀ n) (high : Nat.le n M) :
          Eq (difference c s n Nat.zero) Int.zero :=
        have upper := natAbs_difference_le cG n Nat.zero (fun j hj =>
          Eq.subst (motive := fun i => Nat.le (s i).natAbs (L.mul (G.pow i))) (Nat.zero_add j).symm
            (all j (Nat.le_trans hj high)))
        have less : Nat.lt (difference c s n Nat.zero).natAbs (factorial n) :=
          Nat.lt_of_le_of_lt (Nat.le_trans upper (Nat.le_of_eq (congrArg L.mul (Nat.one_mul _))))
            (hn n low)
        (fits_difference c d Int.zero q n Nat.zero).elim fun A hA => hA.elim fun B hB =>
          have multiple : Eq (difference c s n Nat.zero) ((Int.ofNat (factorial n)).mul B) :=
            hB.trans (Polynomial.prove intRing intRingLaws
              (.cons (Int.ofNat (evenFactorial Nat.zero))
              (.cons (((intRing.powNat d Nat.zero).mul (intRing.powNat c n)).add
                ((Int.ofNat n).mul A)) (.cons (Int.ofNat (factorial n)) (.cons B
                (.nil intRing))))) (((e0.mul .zero).mul e1).add (e2.mul e3)) (e2.mul e3) rfl)
          have size : Eq (difference c s n Nat.zero).natAbs ((factorial n).mul B.natAbs) :=
            (congrArg Int.natAbs multiple).trans (Int.natAbs_mul _ B)
          (Arithmetic.eq_zero_or_pos B.natAbs).elim
            (fun z => Int.natAbs_eq_zero.mp (size.trans (congrArg (factorial n).mul z)))
            (fun z => (Nat.lt_irrefl _ (Nat.lt_of_lt_of_le less (Nat.le_trans
              (Nat.le_mul_of_pos_right (factorial n) z) (Nat.le_of_eq size.symm)))).elim)
      have top : Nat.le n₀.succ M := Nat.le_trans (Nat.le_add_right n₀.succ G) l
      have descend : Eq (difference c s Nat.zero Nat.zero) Int.zero :=
        Nat.rec (motive := fun n => Eq (difference c s n.succ Nat.zero) Int.zero →
            Eq (difference c s n Nat.zero) Int.zero →
            Eq (difference c s Nat.zero Nat.zero) Int.zero)
          (fun _ h => h) (fun _ ih h₂ h₁ => ih h₁ (difference_zero_eq hc hd h₂ h₁)) n₀
          (vanish n₀.succ (Nat.le_succ n₀) top) (vanish n₀ (Nat.le_refl n₀) (Nat.le_of_succ_le top))
      (hq (Polynomial.proveOf intRingLaws (.cons q (.nil intRing)) e0 .zero (.neg .one)
        (Expr.zero.add e0.neg) .zero descend rfl)).elim))

/-- If `c`, `d` and `q` are not zero, the scaled errors exceed every sequence `K g ^ m` from some
index on. In particular the number `Σ (c / d) ^ k / (2 k)!` is not `p / q`. -/
theorem eventually_lt_natAbs_scaledError {c d q : Int} (hc : Not (Eq c Int.zero))
    (hd : Not (Eq d Int.zero)) (hq : Not (Eq q Int.zero)) (p : Int) (K g : Nat) :
    Exists fun N : Nat => ∀ m, Nat.le N m →
      Nat.lt (K.mul (g.pow m)) (scaledError c d p q m).natAbs :=
  (Arithmetic.eq_zero_or_pos p.natAbs).elim
    (fun z => Eq.subst (motive := fun t : Int => Exists fun N : Nat => ∀ m, Nat.le N m →
        Nat.lt (K.mul (g.pow m)) (scaledError c d t q m).natAbs) (Int.natAbs_eq_zero.mp z).symm
      (eventually_lt_of_eq_zero hc hd hq K g))
    (fun h => eventually_lt_of_ne_zero hc hd (fun e => Nat.lt_irrefl Nat.zero
      (Eq.subst (motive := fun t : Int => Nat.lt Nat.zero t.natAbs) e h)) q K g)

end Omega.LinearForms
