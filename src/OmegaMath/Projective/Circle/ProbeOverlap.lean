module
prelude
public import OmegaMath.Projective.Circle

/-! Omega original.

Squared overlap on the rational projective line and its two-probe reconstruction.
-/

noncomputable section

namespace Omega.Int

open Omega

private theorem first_coordinate_zero (a b c d x y : Int)
    (det : Not (Eq ((a.mul d).sub (b.mul c)) Int.zero))
    (first : Eq ((a.mul x).add (b.mul y)) Int.zero)
    (second : Eq ((c.mul x).add (d.mul y)) Int.zero) : Eq x Int.zero :=
  have u : Eq (a.mul x) (b.mul y).neg :=
    (Int.neg_eq_of_add_eq_zero ((Int.add_comm (b.mul y) (a.mul x)).trans first)).symm
  have v : Eq (c.mul x) (d.mul y).neg :=
    (Int.neg_eq_of_add_eq_zero ((Int.add_comm (d.mul y) (c.mul x)).trans second)).symm
  have commuted : Eq ((b.mul y).mul d) ((d.mul y).mul b) :=
    (Int.mul_right_comm b y d).trans
      ((congrArg (fun t : Int => t.mul y) (Int.mul_comm b d)).trans (Int.mul_right_comm d y b).symm)
  have cross : Eq ((a.mul d).mul x) ((b.mul c).mul x) :=
    (Int.mul_right_comm a d x).trans
      ((congrArg (fun t : Int => t.mul d) u).trans
        ((Int.neg_mul (b.mul y) d).trans
          ((congrArg Int.neg commuted).trans
            ((Int.neg_mul (d.mul y) b).symm.trans
              ((congrArg (fun t : Int => t.mul b) v.symm).trans
                ((Int.mul_right_comm c x b).trans
                  (congrArg (fun t : Int => t.mul x) (Int.mul_comm c b))))))))
  (Int.mul_eq_zero.mp ((Int.sub_mul (a.mul d) (b.mul c) x).trans
    (Int.sub_eq_zero.mpr cross))).elim (fun impossible => False.elim (det impossible)) (fun hx => hx)

/-- A homogeneous two-equation integral system with nonzero determinant has only the zero solution. -/
private theorem linear2_homogeneous_eq_zero (a b c d x y : Int)
    (det : Not (Eq ((a.mul d).sub (b.mul c)) Int.zero))
    (first : Eq ((a.mul x).add (b.mul y)) Int.zero)
    (second : Eq ((c.mul x).add (d.mul y)) Int.zero) :
    And (Eq x Int.zero) (Eq y Int.zero) :=
  let D := (a.mul d).sub (b.mul c)
  have reversed : Eq D.neg ((b.mul c).sub (a.mul d)) := Int.neg_sub _ _
  have reversedNonzero : Not (Eq ((b.mul c).sub (a.mul d)) Int.zero) := fun e =>
    det ((Int.neg_neg D).symm.trans ((congrArg Int.neg (reversed.trans e)).trans Int.neg_zero))
  And.intro (first_coordinate_zero a b c d x y det first second)
    (first_coordinate_zero b a d c y x reversedNonzero
      ((Int.add_comm (b.mul y) (a.mul x)).trans first)
      ((Int.add_comm (d.mul y) (c.mul x)).trans second))

end Omega.Int

namespace Omega.Projective.Circle

open Omega

private theorem doubled_sub_sum (x y : Int) :
    Eq ((Int.two.mul x).sub (x.add y)) (x.sub y) :=
  have onePlusOne : Eq (Int.one.add Int.one) Int.two :=
    (Int.ofNat_add_ofNat Nat.one Nat.one).trans
      (congrArg Int.ofNat ((Nat.add_succ Nat.one Nat.zero).trans
        (congrArg Nat.succ (Nat.add_zero Nat.one))))
  have twice : Eq (Int.two.mul x) (x.add x) :=
    (congrArg (fun n : Int => n.mul x) onePlusOne.symm).trans
      ((Int.add_mul Int.one Int.one x).trans
        (Eq.map₂ Int.add (Int.one_mul x) (Int.one_mul x)))
  (congrArg (fun z : Int => z.sub (x.add y)) twice).trans
    ((Int.sub_sub (x.add x) x y).symm.trans
      (congrArg (fun z : Int => z.sub y) (Int.add_sub_cancel x x)))

/-- Clearing the denominators identifies centered squared overlap with the
    dot product of the Cayley coordinates. -/
private theorem centeredOverlap_cleared (p q r s : Int) :
    Eq ((Int.two.mul (Int.square ((p.mul r).add (q.mul s)))).sub
          (((Int.square p).add (Int.square q)).mul ((Int.square r).add (Int.square s))))
       ((((Int.square q).sub (Int.square p)).mul ((Int.square s).sub (Int.square r))).add
          (((p.mul q).add (q.mul p)).mul ((r.mul s).add (s.mul r)))) :=
  let a := Coordinates.mk p q
  let b := Coordinates.mk s r
  let w := a.mul b
  let u := a.mul a
  let v := b.mul b
  let rightReal := (Int.square s).sub (Int.square r)
  let rightImag := (r.mul s).add (s.mul r)
  have bSwap : Eq ((Int.square r).add (Int.square s)) (Int.ofNat b.normSq) :=
    (Int.add_comm (Int.square r) (Int.square s)).trans b.normSq_cast.symm
  have normProduct : Eq
      (((Int.square p).add (Int.square q)).mul ((Int.square r).add (Int.square s)))
      ((Int.square w.p).add (Int.square w.q)) :=
    (Eq.map₂ Int.mul a.normSq_cast.symm bSwap).trans
      ((Int.ofNat_mul_ofNat a.normSq b.normSq).trans
        ((congrArg Int.ofNat (a.mul_normSq b)).trans w.normSq_cast))
  have squareLeft : Eq
      ((Int.two.mul (Int.square w.p)).sub
        (((Int.square p).add (Int.square q)).mul ((Int.square r).add (Int.square s))))
      ((w.mul w).q).neg :=
    (congrArg ((Int.two.mul (Int.square w.p)).sub) normProduct).trans
      ((doubled_sub_sum (Int.square w.p) (Int.square w.q)).trans
        (Int.neg_sub (Int.square w.q) (Int.square w.p)).symm)
  have vReal : Eq v.q rightReal.neg := (Int.neg_sub (Int.square s) (Int.square r)).symm
  have vImag : Eq v.p rightImag := Int.add_comm _ _
  have squareRight : Eq (u.mul v).q ((u.q.mul rightReal).add (u.p.mul rightImag)).neg :=
    (Eq.map₂ Int.sub
      ((congrArg u.q.mul vReal).trans (Int.mul_neg u.q rightReal))
      (congrArg u.p.mul vImag)).trans Int.neg_add.symm
  squareLeft.trans (
    (congrArg (fun w : Coordinates => w.q.neg) (a.mul_square b)).trans
      ((congrArg Int.neg squareRight).trans (Int.neg_neg _)))

/-- The centered squared overlap of two rays is the dot product of their
    rational Cayley coordinates. -/
public theorem centeredOverlap_equivalent_cayleyDot (p q r s : Int)
    (ha : Nonzero p q) (hb : Nonzero r s) :
    let k := IntRatio.value (Int.square ((p.mul r).add (q.mul s)))
      ((normSq p q).mul (normSq r s))
    IntRatio.Equivalent
      (((IntRatio.ofInt Int.two).mul k).sub (IntRatio.ofInt Int.one))
      (((cayleyX p q).mul (cayleyX r s)).add ((cayleyY p q).mul (cayleyY r s))) :=
  let na := normSq p q
  let nb := normSq r s
  let den := na.mul nb
  let kNumerator := Int.square ((p.mul r).add (q.mul s))
  let twiceNumerator := Int.two.mul kNumerator
  let xa := (Int.square q).sub (Int.square p)
  let xb := (Int.square s).sub (Int.square r)
  let ya := (p.mul q).add (q.mul p)
  let yb := (r.mul s).add (s.mul r)
  have normNonzero (x y : Int) (h : Nonzero x y) : Not (Eq (normSq x y) Nat.zero) :=
    fun e =>
      let zeros := ((Coordinates.mk x y).normSq_zero_iff).mp e
      h.elim (fun hx => hx zeros.left) (fun hy => hy zeros.right)
  have hd : Not (Eq den Nat.zero) := fun e =>
    (Nat.mul_eq_zero.mp e).elim (normNonzero p q ha) (normNonzero r s hb)
  have kScale : Eq ((IntRatio.ofInt Int.two).mul (IntRatio.value kNumerator den))
      (IntRatio.value twiceNumerator den) :=
    (IntRatio.value_mul Int.two kNumerator Nat.one den).trans
      (congrArg (IntRatio.value twiceNumerator) (Nat.one_mul den))
  have sums : Eq
      (((cayleyX p q).mul (cayleyX r s)).add ((cayleyY p q).mul (cayleyY r s)))
      ((IntRatio.value (xa.mul xb) den).add (IntRatio.value (ya.mul yb) den)) :=
    Eq.map₂ IntRatio.add (IntRatio.value_mul xa xb na nb) (IntRatio.value_mul ya yb na nb)
  have dotValue := Eq.subst (motive := fun t =>
    IntRatio.Equivalent t (IntRatio.value ((xa.mul xb).add (ya.mul yb)) den))
    sums.symm (IntRatio.value_add_same (xa.mul xb) (ya.mul yb) den)
  have centerValue : IntRatio.Equivalent
      (((IntRatio.ofInt Int.two).mul (IntRatio.value kNumerator den)).sub (IntRatio.ofInt Int.one))
      (IntRatio.value (twiceNumerator.sub (Int.ofNat den)) den) :=
    (IntRatio.add_congr
      (Eq.subst (motive := fun t => IntRatio.Equivalent t (IntRatio.value twiceNumerator den))
        kScale.symm (IntRatio.equivalent_refl (IntRatio.value twiceNumerator den)))
      (IntRatio.value_neg_self den hd).symm).trans
        (IntRatio.value_add_same twiceNumerator (Int.ofNat den).neg den)
  have denominatorCast : Eq (Int.ofNat den)
      (((Int.square p).add (Int.square q)).mul ((Int.square r).add (Int.square s))) :=
    (Int.ofNat_mul_ofNat na nb).symm.trans
      (Eq.map₂ Int.mul (Coordinates.mk p q).normSq_cast (Coordinates.mk r s).normSq_cast)
  have numerator := (congrArg twiceNumerator.sub denominatorCast).trans
    (centeredOverlap_cleared p q r s)
  centerValue.trans (Eq.subst
    (motive := fun t => IntRatio.Equivalent (IntRatio.value t den)
      (((cayleyX p q).mul (cayleyX r s)).add ((cayleyY p q).mul (cayleyY r s))))
    numerator.symm dotValue.symm)

private abbrev xNumerator (p q : Int) : Int := (Int.square q).sub (Int.square p)
private abbrev yNumerator (p q : Int) : Int := (p.mul q).add (q.mul p)

private abbrev probeDeterminant (p q r s : Int) : Int :=
  ((xNumerator p q).mul (yNumerator r s)).sub ((yNumerator p q).mul (xNumerator r s))

private theorem probe_determinant_factor (p q r s : Int) :
    Eq (probeDeterminant p q r s)
      ((Int.two.neg.mul ((p.mul s).sub (q.mul r))).mul ((p.mul r).add (q.mul s))) :=
  let a := Coordinates.mk p q
  let b := Coordinates.mk s r
  let u := a.mul a
  let v := b.mul b
  let w := a.mul b
  let x := xNumerator r s
  let y := yNumerator r s
  let d := (p.mul s).sub (q.mul r)
  have h : Eq (u.mul v).p ((u.q.mul y).sub (u.p.mul x)) :=
    (Eq.map₂ Int.add
      ((congrArg u.p.mul (Int.neg_sub _ _).symm).trans (Int.mul_neg _ x))
      (congrArg u.q.mul (Int.add_comm _ _))).trans (Int.add_comm _ _)
  have k : Eq (Int.two.mul w.q) (Int.two.neg.mul d) :=
    (congrArg Int.two.mul (Int.neg_sub _ _).symm).trans
      ((Int.mul_neg _ d).trans (Int.neg_mul _ d).symm)
  h.symm.trans ((congrArg Coordinates.p (a.mul_square b)).symm.trans
    ((Int.add_comm _ _).trans ((cayley_y_numerator w.q w.p).trans
      (congrArg (fun z : Int => z.mul w.p) k))))

private theorem norm_nonzero (p q : Int) (h : Nonzero p q) :
    Not (Eq (normSq p q) Nat.zero) :=
  fun e =>
    let zeros := ((Coordinates.mk p q).normSq_zero_iff).mp e
    h.elim (fun hp => hp zeros.left) (fun hq => hq zeros.right)

private theorem product_nonzero {a b : Nat} (ha : Not (Eq a Nat.zero))
    (hb : Not (Eq b Nat.zero)) : Not (Eq (a.mul b) Nat.zero) :=
  fun h => (Nat.mul_eq_zero.mp h).elim ha hb

/-- Squared overlap of two integer projective directions. -/
@[expose] public def squaredOverlap (p q r s : Int) : IntRatio :=
  IntRatio.value (Int.square ((p.mul r).add (q.mul s))) ((normSq p q).mul (normSq r s))

private def centered (value : IntRatio) : IntRatio :=
  (((IntRatio.ofInt Int.two).mul value).sub (IntRatio.ofInt Int.one))

private theorem dot_value (p q r s : Int) :
    IntRatio.Equivalent
      (((cayleyX p q).mul (cayleyX r s)).add ((cayleyY p q).mul (cayleyY r s)))
      (IntRatio.value
        (((xNumerator r s).mul (xNumerator p q)).add ((yNumerator r s).mul (yNumerator p q)))
        ((normSq p q).mul (normSq r s))) :=
  let den := (normSq p q).mul (normSq r s)
  let a := (xNumerator p q).mul (xNumerator r s)
  let b := (yNumerator p q).mul (yNumerator r s)
  have toCommonDen :=
    Eq.map₂ IntRatio.add (IntRatio.value_mul _ _ (normSq p q) (normSq r s))
      (IntRatio.value_mul _ _ (normSq p q) (normSq r s))
  have toOrdered : Eq (a.add b)
      (((xNumerator r s).mul (xNumerator p q)).add ((yNumerator r s).mul (yNumerator p q))) :=
    Eq.map₂ Int.add (Int.mul_comm _ _) (Int.mul_comm _ _)
  Eq.subst (motive := fun t => IntRatio.Equivalent t
    (IntRatio.value
      (((xNumerator r s).mul (xNumerator p q)).add ((yNumerator r s).mul (yNumerator p q))) den))
    toCommonDen.symm
    (Eq.subst (motive := fun t =>
      IntRatio.Equivalent ((IntRatio.value a den).add (IntRatio.value b den)) (IntRatio.value t den))
      toOrdered (IntRatio.value_add_same a b den))

private theorem row_zero (A B X Y U V : Int) (D E K : Nat)
    (hD : Not (Eq D Nat.zero)) (hE : Not (Eq E Nat.zero)) (hK : Not (Eq K Nat.zero))
    (h : IntRatio.Equivalent (IntRatio.value ((A.mul X).add (B.mul Y)) (D.mul K))
      (IntRatio.value ((A.mul U).add (B.mul V)) (E.mul K))) :
    Eq ((A.mul ((X.mul (Int.ofNat E)).sub (U.mul (Int.ofNat D)))).add
        (B.mul ((Y.mul (Int.ofNat E)).sub (V.mul (Int.ofNat D))))) Int.zero :=
  let d := Int.ofNat D
  let e := Int.ofNat E
  let k := Int.ofNat K
  let first := (A.mul X).add (B.mul Y)
  let second := (A.mul U).add (B.mul V)
  let ux := A.mul (X.mul e)
  let uy := B.mul (Y.mul e)
  let vx := A.mul (U.mul d)
  let vy := B.mul (V.mul d)
  have expand (f : Int) (m : Nat) :
      Eq (f.mul (Int.ofNat (m.mul K))) ((f.mul (Int.ofNat m)).mul k) :=
    (congrArg f.mul (Int.ofNat_mul_ofNat m K).symm).trans (Int.mul_assoc _ _ _).symm
  have cross := (IntRatio.value_cross_iff first second (D.mul K) (E.mul K)
    (product_nonzero hD hK) (product_nonzero hE hK)).mp h
  have cancelled : Eq (first.mul e) (second.mul d) :=
    Int.eq_of_mul_eq_mul_right (fun z => hK (Int.ofNat_inj.mp z))
      ((expand first E).symm.trans (cross.trans (expand second D)))
  have regrouped : Eq (ux.add uy) (vx.add vy) :=
    ((Int.add_mul (A.mul X) (B.mul Y) e).trans
      (Eq.map₂ Int.add (Int.mul_assoc A X e) (Int.mul_assoc B Y e))).symm.trans
      (cancelled.trans ((Int.add_mul (A.mul U) (B.mul V) d).trans
        (Eq.map₂ Int.add (Int.mul_assoc A U d) (Int.mul_assoc B V d))))
  (Eq.map₂ Int.add (Int.mul_sub A (X.mul e) (U.mul d))
    (Int.mul_sub B (Y.mul e) (V.mul d))).trans
    ((Int.add_add_add_comm ux vx.neg uy vy.neg).trans
      ((congrArg (ux.add uy).add Int.neg_add.symm).trans (Int.sub_eq_zero.mpr regrouped)))

private theorem row_of_overlap (p q r s u v : Int)
    (h₁ : Nonzero p q) (h₂ : Nonzero r s) (h₃ : Nonzero u v)
    (eq : IntRatio.Equivalent (squaredOverlap p q u v) (squaredOverlap r s u v)) :
    let dx := ((xNumerator p q).mul (Int.ofNat (normSq r s))).sub
      ((xNumerator r s).mul (Int.ofNat (normSq p q)))
    let dy := ((yNumerator p q).mul (Int.ofNat (normSq r s))).sub
      ((yNumerator r s).mul (Int.ofNat (normSq p q)))
    Eq (((xNumerator u v).mul dx).add ((yNumerator u v).mul dy)) Int.zero :=
  have sameCenter : IntRatio.Equivalent (centered (squaredOverlap p q u v))
      (centered (squaredOverlap r s u v)) :=
    IntRatio.sub_congr
      (IntRatio.mul_congr (IntRatio.equivalent_refl _) eq) (IntRatio.equivalent_refl _)
  have first := (centeredOverlap_equivalent_cayleyDot p q u v h₁ h₃).trans (dot_value p q u v)
  have second := (centeredOverlap_equivalent_cayleyDot r s u v h₂ h₃).trans (dot_value r s u v)
  row_zero _ _ _ _ _ _ _ _ _ (norm_nonzero _ _ h₁) (norm_nonzero _ _ h₂)
    (norm_nonzero _ _ h₃) (first.symm.trans (sameCenter.trans second))

/-- Two probes with independent Cayley coordinates determine the state ray. -/
private theorem twoProbeOverlap_injective_of_determinant (p q r s u v w z : Int)
    (h₁ : Nonzero p q) (h₂ : Nonzero r s) (h₃ : Nonzero u v) (h₄ : Nonzero w z)
    (independent : Not (Eq (probeDeterminant u v w z) Int.zero))
    (first : IntRatio.Equivalent (squaredOverlap p q u v) (squaredOverlap r s u v))
    (second : IntRatio.Equivalent (squaredOverlap p q w z) (squaredOverlap r s w z)) :
    ProjectivelyEquivalent p q r s :=
  have cross := Int.linear2_homogeneous_eq_zero _ _ _ _ _ _ independent
    (row_of_overlap p q r s u v h₁ h₂ h₃ first) (row_of_overlap p q r s w z h₁ h₂ h₄ second)
  have hna := norm_nonzero _ _ h₁
  have hnb := norm_nonzero _ _ h₂
  (cayley_equivalent_iff p q r s h₁ h₂).mp (And.intro
    ((IntRatio.value_cross_iff (xNumerator p q) (xNumerator r s) _ _ hna hnb).mpr
      (Int.sub_eq_zero.mp cross.left))
    ((IntRatio.value_cross_iff (yNumerator p q) (yNumerator r s) _ _ hna hnb).mpr
      (Int.sub_eq_zero.mp cross.right)))

/-- Two directions that are neither parallel nor perpendicular distinguish rays
    by their squared overlaps. -/
public theorem twoProbeOverlap_injective (p q r s u v w z : Int)
    (h₁ : Nonzero p q) (h₂ : Nonzero r s) (h₃ : Nonzero u v) (h₄ : Nonzero w z)
    (nonparallel : Not (Eq ((u.mul z).sub (v.mul w)) Int.zero))
    (nonperpendicular : Not (Eq ((u.mul w).add (v.mul z)) Int.zero))
    (first : IntRatio.Equivalent (squaredOverlap p q u v) (squaredOverlap r s u v))
    (second : IntRatio.Equivalent (squaredOverlap p q w z) (squaredOverlap r s w z)) :
    ProjectivelyEquivalent p q r s :=
  have negativeTwoNonzero : Not (Eq Int.two.neg Int.zero) := fun h =>
    Int.ofNat_succ_ne_zero Nat.one
      ((Int.neg_neg Int.two).symm.trans ((congrArg Int.neg h).trans Int.neg_zero))
  have independent : Not (Eq (probeDeterminant u v w z) Int.zero) := fun h =>
    (Int.mul_eq_zero.mp ((probe_determinant_factor u v w z).symm.trans h)).elim
      (fun left => (Int.mul_eq_zero.mp left).elim negativeTwoNonzero nonparallel)
      nonperpendicular
  twoProbeOverlap_injective_of_determinant p q r s u v w z h₁ h₂ h₃ h₄ independent first second

private def mirrorLeft (p q : Int) : Coordinates := ⟨p.add q, q.sub p⟩
private def mirrorRight (p q : Int) : Coordinates := ⟨p.sub q, q.add p⟩

private theorem one_ne_zero : Not (Eq Int.one Int.zero) :=
  Int.ofNat_succ_ne_zero Nat.zero

private theorem mirrors_nonzero (p q : Int) (h : Nonzero p q) :
    And (Nonzero (mirrorLeft p q).p (mirrorLeft p q).q)
        (Nonzero (mirrorRight p q).p (mirrorRight p q).q) :=
  have left : Eq (projectiveMul p q Int.one Int.one) (mirrorLeft p q) :=
    Eq.map₂ Coordinates.mk
      (Eq.map₂ Int.add (Int.mul_one p) (Int.mul_one q))
      (Eq.map₂ Int.sub (Int.mul_one q) (Int.mul_one p))
  have right : Eq (projectiveMul p q Int.one.neg Int.one) (mirrorRight p q) :=
    Eq.map₂ Coordinates.mk
      (Eq.map₂ Int.add (Int.mul_one p)
        ((Int.mul_neg q Int.one).trans (congrArg Int.neg (Int.mul_one q))))
      ((Eq.map₂ Int.sub (Int.mul_one q)
        ((Int.mul_neg p Int.one).trans (congrArg Int.neg (Int.mul_one p)))).trans
        (congrArg q.add (Int.neg_neg p)))
  let nz := fun r : Coordinates => Nonzero r.p r.q
  And.intro
    (Eq.subst (motive := nz) left (projective_mul_nonzero p q Int.one Int.one h (Or.inr one_ne_zero)))
    (Eq.subst (motive := nz) right (projective_mul_nonzero p q Int.one.neg Int.one h (Or.inr one_ne_zero)))

private theorem matches_of_degenerate (p q r s : Int)
    (degenerate : Or (Eq ((q.mul r).sub (p.mul s)) Int.zero)
      (Eq ((p.mul r).add (q.mul s)) Int.zero)) :
    IntRatio.Equivalent (squaredOverlap (mirrorLeft p q).p (mirrorLeft p q).q r s)
      (squaredOverlap (mirrorRight p q).p (mirrorRight p q).q r s) :=
  let x := mirrorLeft p q
  let y := mirrorRight p q
  let a := (p.mul r).add (q.mul s)
  let b := (q.mul r).sub (p.mul s)
  have leftDot : Eq ((x.p.mul r).add (x.q.mul s)) (a.add b) :=
    (Eq.map₂ Int.add (Int.add_mul p q r) (Int.sub_mul q p s)).trans
      (Int.add_add_add_comm (p.mul r) (q.mul r) (q.mul s) (p.mul s).neg)
  have rightDot : Eq ((y.p.mul r).add (y.q.mul s)) (a.sub b) :=
    (Eq.map₂ Int.add (Int.sub_mul p q r) (Int.add_mul q p s)).trans
      ((Int.add_add_add_comm (p.mul r) (q.mul r).neg (q.mul s) (p.mul s)).trans
        ((congrArg a.add (Int.add_comm (q.mul r).neg (p.mul s))).trans
          (congrArg a.add (Int.neg_sub (q.mul r) (p.mul s)).symm)))
  have actualSquares : Eq (Int.square ((x.p.mul r).add (x.q.mul s)))
      (Int.square ((y.p.mul r).add (y.q.mul s))) :=
    degenerate.elim
      (fun bz =>
        have l := leftDot.trans ((congrArg a.add bz).trans (Int.add_zero a))
        have j := rightDot.trans ((congrArg a.sub bz).trans (Int.sub_zero a))
        congrArg Int.square (l.trans j.symm))
      (fun az =>
        have l := leftDot.trans ((congrArg (fun n : Int => n.add b) az).trans (Int.zero_add b))
        have j := rightDot.trans ((congrArg (fun n : Int => n.sub b) az).trans (Int.zero_sub b))
        (congrArg Int.square l).trans
          ((Int.neg_mul_neg b b).symm.trans (congrArg Int.square j).symm))
  have sameFirst : Eq (Int.square x.p) (Int.square y.q) :=
    congrArg Int.square (Int.add_comm p q)
  have sameSecond : Eq (Int.square x.q) (Int.square y.p) :=
    (congrArg Int.square (Int.neg_sub p q).symm).trans (Int.neg_mul_neg _ _)
  have sameNorm : Eq x.normSq y.normSq :=
    Int.ofNat_inj.mp (x.normSq_cast.trans
      ((Eq.map₂ Int.add sameFirst sameSecond).trans
        ((Int.add_comm _ _).trans y.normSq_cast.symm)))
  have sameRatio : Eq (squaredOverlap x.p x.q r s) (squaredOverlap y.p y.q r s) :=
    Eq.map₂ IntRatio.value actualSquares
      (congrArg (fun n : Nat => n.mul (normSq r s)) sameNorm)
  Eq.subst (motive := fun t => IntRatio.Equivalent (squaredOverlap x.p x.q r s) t)
    sameRatio (IntRatio.equivalent_refl _)

private theorem mirrors_distinct (p q : Int) (h : Nonzero p q) :
    Not (ProjectivelyEquivalent (mirrorLeft p q).p (mirrorLeft p q).q
      (mirrorRight p q).p (mirrorRight p q).q) :=
  fun equivalent =>
    let x := mirrorLeft p q
    let y := mirrorRight p q
    have first : Eq (x.p.mul y.q) (Int.square x.p) :=
      congrArg x.p.mul (Int.add_comm q p)
    have second : Eq (x.q.mul y.p) (Int.square y.p).neg :=
      (congrArg (fun n : Int => n.mul y.p) (Int.neg_sub p q).symm).trans (Int.neg_mul y.p y.p)
    have negRelation := first.symm.trans (equivalent.right.right.trans
      ((Int.mul_comm y.p x.q).trans second))
    have sum : Eq ((Int.square x.p).add (Int.square y.p)) Int.zero :=
      (congrArg (fun n : Int => n.add (Int.square y.p)) negRelation).trans (Int.add_left_neg _)
    have zeros := (Int.sum_of_two_squares_eq_zero x.p y.p).mp sum
    have yq := (Int.add_comm q p).trans zeros.left
    (mirrors_nonzero p q h).right.elim (fun hy => hy zeros.right) (fun hy => hy yq)

/-- Parallel or perpendicular probes admit a pair of distinct rays with
    identical squared overlaps against both probes. -/
public theorem twoProbeOverlap_collision (p q r s : Int)
    (hpq : Nonzero p q)
    (degenerate : Or (Eq ((p.mul s).sub (q.mul r)) Int.zero)
      (Eq ((p.mul r).add (q.mul s)) Int.zero)) :
    Exists (fun x : Coordinates => Exists (fun y : Coordinates =>
      And (Nonzero x.p x.q) (And (Nonzero y.p y.q)
        (And (Not (ProjectivelyEquivalent x.p x.q y.p y.q))
          (And (IntRatio.Equivalent (squaredOverlap x.p x.q p q)
            (squaredOverlap y.p y.q p q))
            (IntRatio.Equivalent (squaredOverlap x.p x.q r s)
              (squaredOverlap y.p y.q r s))))))) :=
  have samples := mirrors_nonzero p q hpq
  have self : Eq ((q.mul p).sub (p.mul q)) Int.zero :=
    Int.sub_eq_zero.mpr (Int.mul_comm q p)
  have other : Or (Eq ((q.mul r).sub (p.mul s)) Int.zero)
      (Eq ((p.mul r).add (q.mul s)) Int.zero) :=
    degenerate.elim (fun parallel => Or.inl (Int.sub_eq_zero.mpr
      (Int.sub_eq_zero.mp parallel).symm)) Or.inr
  Exists.intro (mirrorLeft p q) (Exists.intro (mirrorRight p q)
    (And.intro samples.left (And.intro samples.right (And.intro (mirrors_distinct p q hpq)
      (And.intro (matches_of_degenerate p q p q (Or.inl self))
        (matches_of_degenerate p q r s other))))))

/-- Two probes distinguish all rational projective rays exactly when they are
    neither parallel nor perpendicular. -/
public theorem twoProbeOverlap_injective_iff (p q r s : Int)
    (hpq : Nonzero p q) (hrs : Nonzero r s) :
    Iff
      (∀ a b c d : Int, Nonzero a b → Nonzero c d →
        IntRatio.Equivalent (squaredOverlap a b p q) (squaredOverlap c d p q) →
        IntRatio.Equivalent (squaredOverlap a b r s) (squaredOverlap c d r s) →
        ProjectivelyEquivalent a b c d)
      (And (Not (Eq ((p.mul s).sub (q.mul r)) Int.zero))
        (Not (Eq ((p.mul r).add (q.mul s)) Int.zero))) :=
  Iff.intro
    (fun recovers =>
      have excludes (h : Or (Eq ((p.mul s).sub (q.mul r)) Int.zero)
          (Eq ((p.mul r).add (q.mul s)) Int.zero)) : False :=
        (twoProbeOverlap_collision p q r s hpq h).elim (fun x hy =>
          hy.elim (fun y witness => witness.right.right.left
            (recovers x.p x.q y.p y.q witness.left witness.right.left
              witness.right.right.right.left witness.right.right.right.right)))
      And.intro (fun h => excludes (Or.inl h)) (fun h => excludes (Or.inr h)))
    (fun h a b c d hab hcd first second =>
      twoProbeOverlap_injective a b c d p q r s hab hcd hpq hrs h.left h.right first second)

end Omega.Projective.Circle
