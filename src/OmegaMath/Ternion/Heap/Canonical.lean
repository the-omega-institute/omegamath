/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Data.Int.Basic
import all OmegaInit.Prelude
public import OmegaMath.Ternion.Heap.Core
public import OmegaMath.Arithmetic.Euclidean.GCD

/-!
Omega original.

The canonical primitive representative of a rational ray of integer quaternions. Every ray has
exactly one representative with coprime coordinates and positive first nonzero coordinate, so
the ternary-product laws on rays become coordinate equalities of canonical representatives.
-/

noncomputable section

@[expose] public section

namespace Omega.Ternion

open Quaternion

/-- The greatest common divisor of the four coordinates. -/
def content (q : Quaternion) : Nat :=
  Arithmetic.gcd q.w.natAbs (Arithmetic.gcd q.x.natAbs
    (Arithmetic.gcd q.y.natAbs q.z.natAbs))

/-- The first argument unless it is zero, and then the second. -/
def firstNonzero (a b : Int) : Int :=
  Int.rec (motive := fun _ => Int)
    (fun n => Nat.rec (motive := fun _ => Int) b (fun k _ => Int.ofNat k.succ) n)
    (fun n => Int.negSucc n) a

/-- The first nonzero coordinate, or zero for the zero quaternion. -/
def lead (q : Quaternion) : Int :=
  firstNonzero q.w (firstNonzero q.x (firstNonzero q.y q.z))

/-- A quaternion is canonical when its coordinates are coprime and its first nonzero coordinate
is positive. -/
def IsCanonical (q : Quaternion) : Prop :=
  And (Eq (content q) Nat.zero.succ) (Eq (lead q).sign Int.one)

/-- The quotient of an integer by a natural divisor. -/
def exactQuotient (a : Int) (d : Nat) : Int :=
  (Int.ofNat (Arithmetic.divMod a.natAbs d).quotient).mul a.sign

/-- Division of the coordinates by their greatest common divisor, with the sign that makes the
first nonzero coordinate positive. -/
def canonical (q : Quaternion) : Quaternion :=
  let g := content q
  scale (lead q).sign
    ⟨exactQuotient q.w g, exactQuotient q.x g, exactQuotient q.y g, exactQuotient q.z g⟩

theorem firstNonzero_zero (b : Int) : Eq (firstNonzero Int.zero b) b := Omega.rfl

theorem firstNonzero_of_ne_zero (a b : Int) (h : Not (Eq a Int.zero)) :
    Eq (firstNonzero a b) a :=
  (Int.rec (motive := fun a => Not (Eq a Int.zero) → Eq (firstNonzero a b) a)
    (fun n => Nat.rec (motive := fun n => Not (Eq (Int.ofNat n) Int.zero) →
        Eq (firstNonzero (Int.ofNat n) b) (Int.ofNat n))
      (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) n)
    (fun _ _ => rfl) a) h

private theorem firstNonzero_scale (k a b c : Int) (hk : Not (Eq k Int.zero))
    (h : Eq b (k.mul c)) : Eq (firstNonzero (k.mul a) b) (k.mul (firstNonzero a c)) :=
  (Int.eq_zero_or_ne_zero a).elim
    (fun ha => (congrArg (fun t : Int => firstNonzero t b)
        ((congrArg k.mul ha).trans (Int.mul_zero k))).trans
      (h.trans (congrArg (fun t : Int => k.mul (firstNonzero t c)) ha).symm))
    (fun ha => (firstNonzero_of_ne_zero (k.mul a) b (Int.mul_ne_zero hk ha)).trans
      (congrArg k.mul (firstNonzero_of_ne_zero a c ha)).symm)

/-- The first nonzero coordinate scales with the quaternion. -/
theorem lead_scale (k : Int) (q : Quaternion) (hk : Not (Eq k Int.zero)) :
    Eq (lead (scale k q)) (k.mul (lead q)) :=
  firstNonzero_scale k q.w _ _ hk (firstNonzero_scale k q.x _ _ hk
    (firstNonzero_scale k q.y _ _ hk rfl))

private theorem firstNonzero_eq_zero (a b : Int) (h : Eq (firstNonzero a b) Int.zero) :
    And (Eq a Int.zero) (Eq b Int.zero) :=
  (Int.eq_zero_or_ne_zero a).elim
    (fun ha => And.intro ha ((congrArg (fun t : Int => firstNonzero t b) ha).symm.trans h))
    (fun ha => False.elim (ha ((firstNonzero_of_ne_zero a b ha).symm.trans h)))

/-- The first nonzero coordinate vanishes only for the zero quaternion. -/
theorem lead_ne_zero {q : Quaternion} (hq : q.Nonzero) : Not (Eq (lead q) Int.zero) := fun h =>
  have a := firstNonzero_eq_zero _ _ h
  have b := firstNonzero_eq_zero _ _ a.right
  have c := firstNonzero_eq_zero _ _ b.right
  hq (And.intro a.left (And.intro b.left (And.intro c.left c.right)))

private theorem sign_cases {a : Int} (h : Not (Eq a Int.zero)) :
    Or (Eq a.sign Int.one) (Eq a.sign Int.one.neg) :=
  (Int.rec (motive := fun a => Not (Eq a Int.zero) →
      Or (Eq a.sign Int.one) (Eq a.sign Int.one.neg))
    (fun n => Nat.rec (motive := fun n => Not (Eq (Int.ofNat n) Int.zero) →
        Or (Eq (Int.ofNat n).sign Int.one) (Eq (Int.ofNat n).sign Int.one.neg))
      (fun h => False.elim (h rfl)) (fun _ _ _ => Or.inl rfl) n)
    (fun _ _ => Or.inr rfl) a) h

private theorem natAbs_mul_sign (a : Int) : Eq ((Int.ofNat a.natAbs).mul a.sign) a :=
  Int.rec (motive := fun a => Eq ((Int.ofNat a.natAbs).mul a.sign) a)
    (fun n => Nat.rec (motive := fun n =>
        Eq ((Int.ofNat (Int.ofNat n).natAbs).mul (Int.ofNat n).sign) (Int.ofNat n))
      rfl (fun k _ => Int.mul_one (Int.ofNat k.succ)) n)
    (fun n => (Int.mul_neg (Int.ofNat n.succ) Int.one).trans
      (congrArg Int.neg (Int.mul_one (Int.ofNat n.succ)))) a

private theorem sign_mul_self {a : Int} (h : Not (Eq a Int.zero)) :
    Eq (a.sign.mul a.sign) Int.one :=
  (sign_cases h).elim (fun e => congrArg (fun t : Int => t.mul t) e)
    (fun e => congrArg (fun t : Int => t.mul t) e)

private theorem sign_ne_zero {a : Int} (h : Not (Eq a Int.zero)) : Not (Eq a.sign Int.zero) :=
  fun e => int_one_ne_zero ((sign_mul_self h).symm.trans
    ((congrArg (fun t : Int => t.mul a.sign) e).trans (Int.zero_mul a.sign)))

private theorem natAbs_sign {a : Int} (h : Not (Eq a Int.zero)) :
    Eq a.sign.natAbs Nat.zero.succ :=
  (sign_cases h).elim (congrArg Int.natAbs) (congrArg Int.natAbs)

private theorem natAbs_ne_zero {a : Int} (h : Not (Eq a Int.zero)) :
    Not (Eq a.natAbs Nat.zero) :=
  fun e => h (Int.natAbs_eq_zero.mp e)

private theorem nat_ne {a b : Nat} (ha : Not (Eq a Nat.zero)) (hb : Not (Eq b Nat.zero)) :
    Not (Eq (a.mul b) Nat.zero) :=
  fun h => (Nat.mul_eq_zero.mp h).elim ha hb

/-- The sign of a product with a positive factor is the sign of the other factor. -/
private theorem sign_positive_mul (n : Nat) (hn : Not (Eq n Nat.zero)) (a : Int) :
    Eq ((Int.ofNat n).mul a).sign a.sign :=
  let positive := fun (m : Nat) (h : Not (Eq m Nat.zero)) =>
    ((Nat.rec (motive := fun m => Not (Eq m Nat.zero) → Eq (Int.ofNat m).sign Int.one)
      (fun h => False.elim (h rfl)) (fun _ _ _ => rfl) m) h : Eq (Int.ofNat m).sign Int.one)
  (Int.eq_zero_or_ne_zero a).elim
    (fun ha => congrArg Int.sign (((congrArg (Int.ofNat n).mul ha).trans
      (Int.mul_zero (Int.ofNat n))).trans ha.symm))
    (fun ha => (Int.natAbs_eq a).elim
      (fun e => (congrArg (fun t : Int => ((Int.ofNat n).mul t).sign) e).trans
        ((positive (n.mul a.natAbs) (nat_ne hn (natAbs_ne_zero ha))).trans
          ((positive a.natAbs (natAbs_ne_zero ha)).symm.trans (congrArg Int.sign e).symm)))
      (fun e => (congrArg (fun t : Int => ((Int.ofNat n).mul t).sign) e).trans
        ((congrArg Int.sign (Int.mul_neg (Int.ofNat n) (Int.ofNat a.natAbs))).trans
          ((Int.sign_neg (Int.ofNat (n.mul a.natAbs))).trans
            ((congrArg Int.neg ((positive (n.mul a.natAbs)
                (nat_ne hn (natAbs_ne_zero ha))).trans
              (positive a.natAbs (natAbs_ne_zero ha)).symm)).trans
                ((Int.sign_neg (Int.ofNat a.natAbs)).symm.trans (congrArg Int.sign e).symm))))))

/-- The content divides every coordinate. -/
theorem content_dvd (q : Quaternion) :
    And (Arithmetic.Dvd (content q) q.w.natAbs) (And (Arithmetic.Dvd (content q) q.x.natAbs)
      (And (Arithmetic.Dvd (content q) q.y.natAbs) (Arithmetic.Dvd (content q) q.z.natAbs))) :=
  let c := Arithmetic.gcd q.y.natAbs q.z.natAbs
  let b := Arithmetic.gcd q.x.natAbs c
  have hb : Arithmetic.Dvd (content q) b := Arithmetic.gcd_dvd_right q.w.natAbs b
  have hc : Arithmetic.Dvd (content q) c :=
    Arithmetic.dvd_trans hb (Arithmetic.gcd_dvd_right q.x.natAbs c)
  And.intro (Arithmetic.gcd_dvd_left q.w.natAbs b)
    (And.intro (Arithmetic.dvd_trans hb (Arithmetic.gcd_dvd_left q.x.natAbs c))
      (And.intro (Arithmetic.dvd_trans hc (Arithmetic.gcd_dvd_left q.y.natAbs q.z.natAbs))
        (Arithmetic.dvd_trans hc (Arithmetic.gcd_dvd_right q.y.natAbs q.z.natAbs))))

private theorem content_ne_zero {q : Quaternion} (hq : q.Nonzero) :
    Not (Eq (content q) Nat.zero) := fun h =>
  let zero := fun (a : Int) (d : Arithmetic.Dvd (content q) a.natAbs) =>
    (d.elim (fun k e => Int.natAbs_eq_zero.mp (e.trans
      ((congrArg (fun n : Nat => n.mul k) h).trans (Nat.zero_mul k)))) : Eq a Int.zero)
  have d := content_dvd q
  hq (And.intro (zero q.w d.left) (And.intro (zero q.x d.right.left)
    (And.intro (zero q.y d.right.right.left) (zero q.z d.right.right.right))))

private theorem dvd_mul_gcd (d l a b : Nat) (ha : Arithmetic.Dvd d (l.mul a))
    (hb : Arithmetic.Dvd d (l.mul b)) : Arithmetic.Dvd d (l.mul (Arithmetic.gcd a b)) :=
  ha.elim (fun m hm => hb.elim (fun n hn =>
    (Arithmetic.bezout_identity a b).elim (fun x t => t.elim (fun y e =>
      let D := Int.ofNat d
      let L := Int.ofNat l
      let part := fun (a m : Nat) (x : Int) (h : Eq (l.mul a) (d.mul m)) =>
        ((Int.mul_assoc L (Int.ofNat a) x).symm.trans
          ((congrArg (fun t : Int => t.mul x) (congrArg Int.ofNat h)).trans
            (Int.mul_assoc D (Int.ofNat m) x))
          : Eq (L.mul ((Int.ofNat a).mul x)) (D.mul ((Int.ofNat m).mul x)))
      have total : Eq (Int.ofNat (l.mul (Arithmetic.gcd a b)))
          (D.mul (((Int.ofNat m).mul x).add ((Int.ofNat n).mul y))) :=
        (congrArg L.mul e.symm).trans
          ((Int.mul_add L ((Int.ofNat a).mul x) ((Int.ofNat b).mul y)).trans
            ((Eq.map₂ Int.add (part a m x hm) (part b n y hn)).trans
              (Int.mul_add D ((Int.ofNat m).mul x) ((Int.ofNat n).mul y)).symm))
      Exists.intro _ ((congrArg Int.natAbs total).trans (Int.natAbs_mul D _))))))

private theorem dvd_mul_content (d l : Nat) (q : Quaternion)
    (hw : Arithmetic.Dvd d (l.mul q.w.natAbs)) (hx : Arithmetic.Dvd d (l.mul q.x.natAbs))
    (hy : Arithmetic.Dvd d (l.mul q.y.natAbs)) (hz : Arithmetic.Dvd d (l.mul q.z.natAbs)) :
    Arithmetic.Dvd d (l.mul (content q)) :=
  dvd_mul_gcd d l _ _ hw (dvd_mul_gcd d l _ _ hx (dvd_mul_gcd d l _ _ hy hz))

private theorem dvd_antisymm {a b : Nat} (hb : Not (Eq b Nat.zero)) (ha : Not (Eq a Nat.zero))
    (h : Arithmetic.Dvd a b) (g : Arithmetic.Dvd b a) : Eq a b :=
  Nat.le_antisymm (Arithmetic.le_of_dvd_of_pos h (Arithmetic.pos_of_ne_zero hb))
    (Arithmetic.le_of_dvd_of_pos g (Arithmetic.pos_of_ne_zero ha))

/-- If `k a = l b` and `b` has coprime coordinates, then `k` divides `l`. -/
private theorem scale_dvd {a b : Quaternion} {k l : Int} (h : Eq (scale k a) (scale l b))
    (hb : Eq (content b) Nat.zero.succ) : Arithmetic.Dvd k.natAbs l.natAbs :=
  let entry := fun (s t : Int) (e : Eq (k.mul s) (l.mul t)) =>
    (Exists.intro s.natAbs ((Int.natAbs_mul l t).symm.trans
      ((congrArg Int.natAbs e).symm.trans (Int.natAbs_mul k s)))
      : Arithmetic.Dvd k.natAbs (l.natAbs.mul t.natAbs))
  Eq.subst (motive := fun n : Nat => Arithmetic.Dvd k.natAbs n)
    ((congrArg l.natAbs.mul hb).trans (Nat.mul_one l.natAbs))
    (dvd_mul_content k.natAbs l.natAbs b (entry a.w b.w (congrArg Quaternion.w h))
      (entry a.x b.x (congrArg Quaternion.x h)) (entry a.y b.y (congrArg Quaternion.y h))
      (entry a.z b.z (congrArg Quaternion.z h)))

/-- Two canonical quaternions on one rational ray are equal. -/
theorem IsCanonical.eq_of_ray {a b : Quaternion} (ha : IsCanonical a) (hb : IsCanonical b)
    (h : RayEquiv a b) : Eq a b :=
  h.right.right.elim (fun k t => t.elim (fun l e =>
    have size : Eq k.natAbs l.natAbs :=
      dvd_antisymm (natAbs_ne_zero e.right.left) (natAbs_ne_zero e.left)
        (scale_dvd e.right.right hb.left) (scale_dvd e.right.right.symm ha.left)
    have leads : Eq (k.mul (lead a)) (l.mul (lead b)) :=
      (lead_scale k a e.left).symm.trans ((congrArg lead e.right.right).trans
        (lead_scale l b e.right.left))
    let same := fun (g : Eq k l) => (scale_cancel e.right.left
      ((congrArg (fun t : Int => scale t a) g).symm.trans e.right.right) : Eq a b)
    let opposite := fun (g : Eq k l.neg) =>
      have flip : Eq (lead b) (lead a).neg :=
        Int.eq_of_mul_eq_mul_left e.right.left (leads.symm.trans
          ((congrArg (fun t : Int => t.mul (lead a)) g).trans
            ((Int.neg_mul l (lead a)).trans (Int.mul_neg l (lead a)).symm)))
      have bad : Eq Int.one Int.one.neg :=
        hb.right.symm.trans ((congrArg Int.sign flip).trans
          ((Int.sign_neg (lead a)).trans (congrArg Int.neg ha.right)))
      (False.elim (Int.not_nonneg_negSucc Nat.zero
        (Eq.subst (motive := Int.NonNeg) bad (Int.NonNeg.mk Nat.zero.succ))) : Eq a b)
    (Int.natAbs_eq k).elim
      (fun hk => (Int.natAbs_eq l).elim
        (fun hl => same (hk.trans ((congrArg Int.ofNat size).trans hl.symm)))
        (fun hl => opposite (hk.trans ((congrArg Int.ofNat size).trans
          ((Int.neg_neg (Int.ofNat l.natAbs)).symm.trans (congrArg Int.neg hl).symm)))))
      (fun hk => (Int.natAbs_eq l).elim
        (fun hl => opposite (hk.trans ((congrArg (fun n : Nat => (Int.ofNat n).neg) size).trans
          (congrArg Int.neg hl).symm)))
        (fun hl => same (hk.trans ((congrArg (fun n : Nat => (Int.ofNat n).neg) size).trans
          hl.symm))))))

private theorem exactQuotient_spec (a : Int) (d : Nat) (hd : Not (Eq d Nat.zero))
    (h : Arithmetic.Dvd d a.natAbs) : Eq ((Int.ofNat d).mul (exactQuotient a d)) a :=
  let s := Arithmetic.divMod a.natAbs d
  have pos := Arithmetic.pos_of_ne_zero hd
  have rem : Eq s.remainder Nat.zero := (Arithmetic.dvd_iff_remainder_zero a.natAbs d pos).mp h
  have size : Eq a.natAbs (d.mul s.quotient) :=
    (Arithmetic.divMod_spec a.natAbs d pos).left.trans
      ((congrArg (d.mul s.quotient).add rem).trans (Nat.add_zero (d.mul s.quotient)))
  (Int.mul_assoc (Int.ofNat d) (Int.ofNat s.quotient) a.sign).symm.trans
    ((congrArg (fun n : Nat => (Int.ofNat n).mul a.sign) size).symm.trans (natAbs_mul_sign a))

/-- A nonzero quaternion is its signed content times its canonical representative. -/
theorem scale_canonical {q : Quaternion} (hq : q.Nonzero) :
    Eq (scale ((Int.ofNat (content q)).mul (lead q).sign) (canonical q)) q :=
  let g := content q
  let s := (lead q).sign
  let u : Quaternion :=
    ⟨exactQuotient q.w g, exactQuotient q.x g, exactQuotient q.y g, exactQuotient q.z g⟩
  have hg := content_ne_zero hq
  have d := content_dvd q
  have clear : Eq (scale (Int.ofNat g) u) q :=
    Quaternion.ext (exactQuotient_spec q.w g hg d.left)
      (exactQuotient_spec q.x g hg d.right.left)
      (exactQuotient_spec q.y g hg d.right.right.left)
      (exactQuotient_spec q.z g hg d.right.right.right)
  (scale_mul u ((Int.ofNat g).mul s) s).trans
    ((congrArg (fun t : Int => scale t u) ((Int.mul_assoc (Int.ofNat g) s s).trans
      ((congrArg (Int.ofNat g).mul (sign_mul_self (lead_ne_zero hq))).trans
        (Int.mul_one (Int.ofNat g))))).trans clear)

private theorem unit_ne_zero {q : Quaternion} (hq : q.Nonzero) :
    Not (Eq ((Int.ofNat (content q)).mul (lead q).sign) Int.zero) :=
  Int.mul_ne_zero (fun e => content_ne_zero hq (Int.ofNat_inj.mp e))
    (sign_ne_zero (lead_ne_zero hq))

/-- The canonical representative lies on the original ray. -/
theorem ray_canonical {q : Quaternion} (hq : q.Nonzero) : RayEquiv (canonical q) q :=
  let m := (Int.ofNat (content q)).mul (lead q).sign
  have e := scale_canonical hq
  have hn : (canonical q).Nonzero := (nonzero_iff_ne_zero (canonical q)).mpr (fun z =>
    (nonzero_iff_ne_zero q).mp hq (e.symm.trans ((congrArg (scale m) z).trans
      (Quaternion.ext (a := scale m Quaternion.zero) (b := Quaternion.zero)
        (Int.mul_zero m) (Int.mul_zero m) (Int.mul_zero m) (Int.mul_zero m)))))
  RayEquiv.intro hn hq m Int.one (unit_ne_zero hq) int_one_ne_zero
    (e.trans (scale_one q).symm)

/-- The canonical representative of a nonzero quaternion is canonical. -/
theorem canonical_isCanonical {q : Quaternion} (hq : q.Nonzero) : IsCanonical (canonical q) :=
  let g := content q
  let s := (lead q).sign
  let n := canonical q
  let m := (Int.ofNat g).mul s
  let c := content n
  have e : Eq (scale m n) q := scale_canonical hq
  have hg := content_ne_zero hq
  have size : Eq m.natAbs g :=
    (Int.natAbs_mul (Int.ofNat g) s).trans ((congrArg g.mul (natAbs_sign (lead_ne_zero hq))).trans
      (Nat.mul_one g))
  let entry := fun (a b : Int) (h : Eq (m.mul a) b) (d : Arithmetic.Dvd c a.natAbs) =>
    (d.elim (fun k hk => Exists.intro k ((Nat.one_mul b.natAbs).trans
      ((congrArg Int.natAbs h).symm.trans ((Int.natAbs_mul m a).trans
        ((Eq.map₂ Nat.mul size hk).trans (Nat.mul_assoc g c k).symm)))))
      : Arithmetic.Dvd (g.mul c) (Nat.zero.succ.mul b.natAbs))
  have d := content_dvd n
  have bound : Arithmetic.Dvd (g.mul c) g :=
    Eq.subst (motive := fun t : Nat => Arithmetic.Dvd (g.mul c) t) (Nat.one_mul g)
      (dvd_mul_content (g.mul c) Nat.zero.succ q
        (entry n.w q.w (congrArg Quaternion.w e) d.left)
        (entry n.x q.x (congrArg Quaternion.x e) d.right.left)
        (entry n.y q.y (congrArg Quaternion.y e) d.right.right.left)
        (entry n.z q.z (congrArg Quaternion.z e) d.right.right.right))
  have coprime : Eq c Nat.zero.succ :=
    Arithmetic.dvd_one (bound.elim (fun k hk => Exists.intro k
      (Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left (fun z => hg (Int.ofNat_inj.mp z))
        (congrArg Int.ofNat ((Nat.mul_one g).trans (hk.trans (Nat.mul_assoc g c k))))))))
  have leads : Eq (lead q) ((Int.ofNat g).mul (s.mul (lead n))) :=
    (congrArg lead e).symm.trans ((lead_scale m n (unit_ne_zero hq)).trans
      (Int.mul_assoc (Int.ofNat g) s (lead n)))
  have signs : Eq s (s.mul (lead n)).sign :=
    (congrArg Int.sign leads).trans (sign_positive_mul g hg (s.mul (lead n)))
  have positive : Eq (lead n).sign Int.one :=
    (sign_cases (lead_ne_zero hq)).elim
      (fun h => (congrArg Int.sign (((congrArg (fun t : Int => t.mul (lead n)) h).trans
        (Int.one_mul (lead n))))).symm.trans (signs.symm.trans h))
      (fun h =>
        have flipped : Eq (lead n).sign.neg Int.one.neg :=
          (Int.sign_neg (lead n)).symm.trans ((congrArg Int.sign
            ((congrArg (fun t : Int => t.mul (lead n)) h).trans
              ((Int.neg_mul Int.one (lead n)).trans
                (congrArg Int.neg (Int.one_mul (lead n)))))).symm.trans (signs.symm.trans h))
        (Int.neg_neg (lead n).sign).symm.trans (congrArg Int.neg flipped))
  And.intro coprime positive

theorem IsCanonical.nonzero {q : Quaternion} (h : IsCanonical q) : q.Nonzero := fun z =>
  have e : Eq q Quaternion.zero :=
    Quaternion.ext z.left z.right.left z.right.right.left z.right.right.right
  int_one_ne_zero (h.right.symm.trans (congrArg (fun q : Quaternion => (lead q).sign) e))

/-- A canonical quaternion is its own canonical representative. -/
theorem IsCanonical.canonical_eq {q : Quaternion} (h : IsCanonical q) : Eq (canonical q) q :=
  (canonical_isCanonical h.nonzero).eq_of_ray h (ray_canonical h.nonzero)

/-- Two nonzero quaternions lie on one rational ray exactly when their canonical representatives
are equal. -/
theorem rayEquiv_iff_canonical_eq {a b : Quaternion} (ha : a.Nonzero) (hb : b.Nonzero) :
    Iff (RayEquiv a b) (Eq (canonical a) (canonical b)) :=
  Iff.intro
    (fun h => (canonical_isCanonical ha).eq_of_ray (canonical_isCanonical hb)
      ((ray_canonical ha).trans (h.trans (ray_canonical hb).symm)))
    (fun h => (ray_canonical ha).symm.trans
      (Eq.subst (motive := fun q => RayEquiv q b) h.symm (ray_canonical hb)))

/-- Every rational ray has exactly one canonical representative. -/
theorem existsUnique_canonical {q : Quaternion} (hq : q.Nonzero) :
    Exists (fun n : Quaternion => And (And (IsCanonical n) (RayEquiv n q))
      (∀ m : Quaternion, IsCanonical m → RayEquiv m q → Eq m n)) :=
  Exists.intro (canonical q) (And.intro
    (And.intro (canonical_isCanonical hq) (ray_canonical hq))
    (fun _ hm h => hm.eq_of_ray (canonical_isCanonical hq) (h.trans (ray_canonical hq).symm)))

/-- The ternary product followed by reduction to the canonical representative. -/
def canonicalTriad (a b c : Quaternion) : Quaternion := canonical (triad a b c)

theorem canonicalTriad_isCanonical {a b c : Quaternion} (ha : IsCanonical a)
    (hb : IsCanonical b) (hc : IsCanonical c) : IsCanonical (canonicalTriad a b c) :=
  canonical_isCanonical (triad_closed ha.nonzero hb.nonzero hc.nonzero)

/-- Reducing the arguments first does not change the canonical ternary product. -/
theorem canonicalTriad_canonical {a b c : Quaternion} (ha : a.Nonzero) (hb : b.Nonzero)
    (hc : c.Nonzero) :
    Eq (canonicalTriad (canonical a) (canonical b) (canonical c)) (canonicalTriad a b c) :=
  have na := (canonical_isCanonical ha).nonzero
  have nb := (canonical_isCanonical hb).nonzero
  have nc := (canonical_isCanonical hc).nonzero
  (rayEquiv_iff_canonical_eq (triad_closed na nb nc) (triad_closed ha hb hc)).mp
    (triad_congr (ray_canonical ha) (ray_canonical hb) (ray_canonical hc))

/-- Left absorption as a coordinate equality. -/
theorem canonicalTriad_left_absorption {x z : Quaternion} (hx : IsCanonical x)
    (hz : IsCanonical z) : Eq (canonicalTriad x x z) z :=
  ((rayEquiv_iff_canonical_eq (triad_closed hx.nonzero hx.nonzero hz.nonzero) hz.nonzero).mp
    (triad_left_absorption x z hx.nonzero hz.nonzero)).trans hz.canonical_eq

/-- Right absorption as a coordinate equality. -/
theorem canonicalTriad_right_absorption {x z : Quaternion} (hx : IsCanonical x)
    (hz : IsCanonical z) : Eq (canonicalTriad x z z) x :=
  ((rayEquiv_iff_canonical_eq (triad_closed hx.nonzero hz.nonzero hz.nonzero) hx.nonzero).mp
    (triad_right_absorption x z hx.nonzero hz.nonzero)).trans hx.canonical_eq

/-- Associativity of the canonical ternary product as a coordinate equality. -/
theorem canonicalTriad_assoc {x y z u v : Quaternion} (hx : IsCanonical x) (hy : IsCanonical y)
    (hz : IsCanonical z) (hu : IsCanonical u) (hv : IsCanonical v) :
    Eq (canonicalTriad (canonicalTriad x y z) u v)
      (canonicalTriad x y (canonicalTriad z u v)) :=
  have first := triad_closed hx.nonzero hy.nonzero hz.nonzero
  have last := triad_closed hz.nonzero hu.nonzero hv.nonzero
  have cf := canonicalTriad_isCanonical hx hy hz
  have cl := canonicalTriad_isCanonical hz hu hv
  (rayEquiv_iff_canonical_eq (triad_closed cf.nonzero hu.nonzero hv.nonzero)
    (triad_closed hx.nonzero hy.nonzero cl.nonzero)).mp
      ((triad_congr (ray_canonical first) (RayEquiv.refl hu.nonzero)
        (RayEquiv.refl hv.nonzero)).trans
          ((triad_assoc x y z u v hx.nonzero hy.nonzero hz.nonzero hu.nonzero hv.nonzero).trans
            (triad_congr (RayEquiv.refl hx.nonzero) (RayEquiv.refl hy.nonzero)
              (ray_canonical last)).symm))

end Omega.Ternion
