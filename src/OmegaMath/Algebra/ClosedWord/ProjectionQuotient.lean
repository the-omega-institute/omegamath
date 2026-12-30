/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import OmegaInit.Data.List.Lemmas
public import OmegaInit.Data.Nat.MinMax
public import OmegaMath.Algebra.ClosedWord.ClockCount
public import OmegaMath.Algebra.ClosedWord.TetrahedralFrame

/-!
Omega original.

Commutative images, probe fibres and parallel evaluation of affine words.
The final section compares binary messages, signed coordinate vectors and
the regular tetrahedron using the same three nonconstant characters.
-/

noncomputable section

@[expose] public section

namespace Omega.ClosedWord.ProjectionQuotient

open FiniteCount TetrahedralFrame

universe u

private theorem swap {A : Type} {C : Type u} (op : A → A → A)
    (mul : C → C → C) (comm : ∀ x y, Eq (mul x y) (mul y x)) (φ : A → C)
    (hom : ∀ x y, Eq (φ (op x y)) (mul (φ x) (φ y))) (x y z : A) :
    Eq (φ (op (op x y) z)) (φ (op (op y x) z)) :=
  (hom _ _).trans ((congrArg (fun t => mul t (φ z))
    ((hom x y).trans ((comm _ _).trans (hom y x).symm))).trans (hom _ _).symm)

private def scale : AxisMap := ⟨.two, .zero⟩
private def shift (b : F4) : AxisMap := ⟨.one, F4.two.mul b⟩
private def tailMap (a b : F4) : AxisMap := ⟨F4.three.mul a, b⟩

private theorem before (a b : F4) :
    Eq ((scale.comp (shift b)).comp (tailMap a b)) ⟨a, b⟩ :=
  AxisMap.ext (F4.rec rfl rfl rfl rfl a) (F4.rec rfl rfl rfl rfl b)

private theorem after (a b : F4) :
    Eq (((shift b).comp scale).comp (tailMap a b)) ⟨a, .zero⟩ :=
  AxisMap.ext (F4.rec rfl rfl rfl rfl a) (F4.rec rfl rfl rfl rfl b)

/-- Commutativity alone erases the target shift, including for slope zero.
Swap the first two factors while leaving the final factor unchanged. -/
theorem axisAbelianization {C : Type u} (mul : C → C → C)
    (comm : ∀ x y, Eq (mul x y) (mul y x)) (φ : AxisMap → C)
    (hom : ∀ f g, Eq (φ (f.comp g)) (mul (φ f) (φ g))) (a b : F4) :
    Eq (φ ⟨a, b⟩) (φ ⟨a, .zero⟩) :=
  (congrArg φ (before a b).symm).trans
    ((swap AxisMap.comp mul comm φ hom scale (shift b) (tailMap a b)).trans
      (congrArg φ (after a b)))

/-- Each shift can be erased in the same swap on three axes. -/
theorem abelianization {C : Type u} (mul : C → C → C)
    (comm : ∀ x y, Eq (mul x y) (mul y x)) (φ : Word → C)
    (hom : ∀ f g, Eq (φ (f.comp g)) (mul (φ f) (φ g))) (P : Word) :
    Eq (φ P) (φ ⟨P.mult, .zero⟩) :=
  let x := Word.mk (.const .two) .zero
  let y := Word.mk .one ((Point.const .two).mul P.shift)
  let z := Word.mk ((Point.const .three).mul P.mult) P.shift
  have l : Eq ((x.comp y).comp z) P :=
    Word.ext (Axis.rec (before P.mult.first P.shift.first)
      (before P.mult.second P.shift.second) (before P.mult.third P.shift.third))
  have r : Eq ((y.comp x).comp z) ⟨P.mult, .zero⟩ :=
    Word.ext (Axis.rec (after P.mult.first P.shift.first)
      (after P.mult.second P.shift.second) (after P.mult.third P.shift.third))
  (congrArg φ l.symm).trans ((swap Word.comp mul comm φ hom x y z).trans (congrArg φ r))

/-- The slope quotient is a surjective homomorphism to the commutative
monoid of points under coordinatewise multiplication. -/
theorem slopeQuotient :
    And (Eq Word.unit.mult .one) (And (∀ P Q : Word, Eq (P.comp Q).mult (P.mult.mul Q.mult))
      (And (∀ x y : Point, Eq (x.mul y) (y.mul x)) (∀ x : Point, Exists fun P : Word =>
        Eq P.mult x))) :=
  ⟨rfl, fun _ _ => rfl, fun x y => Point.ext (Axis.rec (F4.mul_comm x.first y.first)
    (F4.mul_comm x.second y.second) (F4.mul_comm x.third y.third)), fun x => ⟨⟨x, .zero⟩, rfl⟩⟩

/-- Universal factorization, with uniqueness expressed pointwise. -/
theorem factorUnique {C : Type u} (mul : C → C → C) (one : C)
    (comm : ∀ x y, Eq (mul x y) (mul y x)) (φ : Word → C) (unit : Eq (φ .unit) one)
    (hom : ∀ f g, Eq (φ (f.comp g)) (mul (φ f) (φ g))) :
    Exists fun ψ : Point → C => And (Eq (ψ .one) one)
      (And (∀ x y, Eq (ψ (x.mul y)) (mul (ψ x) (ψ y)))
        (And (∀ P, Eq (φ P) (ψ P.mult))
          (∀ θ : Point → C, (∀ P, Eq (φ P) (θ P.mult)) → ∀ x, Eq (θ x) (ψ x)))) :=
  have linear (x y : Point) :
      Eq ((Word.mk x .zero).comp ⟨y, .zero⟩) ⟨x.mul y, .zero⟩ :=
    congrArg (Word.mk (x.mul y)) (Point.ext (Axis.rec
      (congrArg (fun a => F4.add a .zero) (F4.mul_zero x.first))
      (congrArg (fun a => F4.add a .zero) (F4.mul_zero x.second))
      (congrArg (fun a => F4.add a .zero) (F4.mul_zero x.third))))
  ⟨fun x => φ ⟨x, .zero⟩, unit,
    fun x y => (congrArg φ (linear x y).symm).trans (hom _ _),
    abelianization mul comm φ hom, fun _ e x => (e ⟨x, .zero⟩).symm⟩

/-- Recover an affine map from its slope and one reading. -/
def decodeAxis (v : F4) (p : Prod F4 F4) : AxisMap := ⟨p.fst, (p.fst.mul v).add p.snd⟩

private theorem cancel (x y : F4) : Eq (x.add (x.add y)) y :=
  (F4.add_assoc _ _ _).symm.trans (congrArg (fun t => F4.add t y) (F4.add_self x))

/-- Slope and evaluation give complementary coordinates. -/
theorem axisChart (v : F4) :
    IsBijection Eq Eq (fun f : AxisMap => Prod.mk f.mult (f.act v)) (decodeAxis v) :=
  ⟨⟨fun _ _ => congrArg (fun f : AxisMap => Prod.mk f.mult (f.act v)),
    fun _ _ => congrArg (decodeAxis v)⟩,
    fun _ => AxisMap.ext rfl (cancel _ _), fun p => congrArg (Prod.mk p.fst) (cancel _ _)⟩

/-- The word with specified slope and specified reading. -/
def decode (v : Point) (p : Prod Point Point) : Word := ⟨p.fst, (p.fst.mul v).add p.snd⟩

private theorem cancelPoint (x y : Point) : Eq (x.add (x.add y)) y :=
  Point.ext (Axis.rec (cancel x.first y.first) (cancel x.second y.second)
    (cancel x.third y.third))

/-- The joint slope and probe map gives a bijection with two points. -/
theorem chart (v : Point) :
    IsBijection Eq Eq (fun P : Word => Prod.mk P.mult (P.act v)) (decode v) :=
  ⟨⟨fun _ _ => congrArg (fun f : Word => Prod.mk f.mult (f.act v)),
    fun _ _ => congrArg (decode v)⟩,
    fun P => congrArg (Word.mk P.mult) (cancelPoint _ _),
    fun p => congrArg (Prod.mk p.fst) (cancelPoint _ _)⟩

private theorem fibres {A B : Type} {n : Nat} (card : HasCard (Eq (α := B)) n)
    (f g : A → B) (inv : Prod B B → A)
    (h : IsBijection Eq Eq (fun a => Prod.mk (f a) (g a)) inv) (x : B) :
    And (HasCount Eq (fun a => Eq (f a) x) n) (HasCount Eq (fun a => Eq (g a) x) n) :=
  have l (a b : B) := congrArg Prod.fst (h.right.right ⟨a, b⟩)
  have r (a b : B) := congrArg Prod.snd (h.right.right ⟨a, b⟩)
  ⟨HasCount.image eqEquivalence card (fun b => inv ⟨x, b⟩) (fun b _ => l x b)
    (fun _ _ _ _ => congrArg (fun t => inv ⟨x, t⟩)) (fun a b _ _ e =>
      (r x a).symm.trans ((congrArg g e).trans (r x b)))
    (fun a e => ⟨g a, True.intro, (h.right.left a).symm.trans
      (congrArg (fun t => inv ⟨t, g a⟩) e)⟩),
   HasCount.image eqEquivalence card (fun b => inv ⟨b, x⟩) (fun b _ => r b x)
    (fun _ _ _ _ => congrArg (fun t => inv ⟨t, x⟩)) (fun a b _ _ e =>
      (l a x).symm.trans ((congrArg f e).trans (l b x)))
    (fun a e => ⟨f a, True.intro, (h.right.left a).symm.trans
      (congrArg (fun t => inv ⟨f a, t⟩) e)⟩)⟩

/-- Each single-axis fibre has four members. -/
theorem axisFibres (v x : F4) :
    And (HasCount Eq (fun f : AxisMap => Eq f.mult x) 4)
      (HasCount Eq (fun f : AxisMap => Eq (f.act v) x) 4) :=
  fibres F4.hasCard AxisMap.mult (fun f => f.act v) _ (axisChart v) x

/-- Both projections are exactly 64 to one. -/
theorem wordFibres (v x : Point) :
    And (HasCount Eq (fun P : Word => Eq P.mult x) 64)
      (HasCount Eq (fun P : Word => Eq (P.act v) x) 64) :=
  fibres Point.hasCard Word.mult (fun P => P.act v) _ (chart v) x

/-- Difference of the probe inputs and hence the coefficients in the slope equations. -/
def gap (v w : Point) := v.add w

/-- The two readings of a word. -/
def readings (v w : Point) (P : Word) := Prod.mk (P.act v) (P.act w)

/-- Pointwise division recovers the slope wherever the probes differ.
At coincident probes this convention selects slope zero. -/
def interpolate (v w : Point) (y : Prod Point Point) :=
  decode v ⟨(y.fst.add y.snd).mul (Point.map F4.inv (gap v w)), y.fst⟩

private theorem eqZero (v w : F4) : Iff (Eq (v.add w) .zero) (Eq v w) :=
  ⟨fun e => (F4.add_add_self v w).symm.trans (congrArg (fun t => F4.add t w) e),
    fun e => (congrArg (fun t => F4.add t w) e).trans (F4.add_self w)⟩

private theorem diff (a b v w : F4) :
    Eq (((a.mul v).add b).add ((a.mul w).add b)) (a.mul (v.add w)) :=
  have aux : ∀ x y z : F4, Eq ((x.add z).add (y.add z)) (x.add y) :=
    F4.eq_of_all₃ rfl
  (aux _ _ _).trans (F4.mul_add _ _ _).symm

/-- Two evaluations differ by the slope times the input difference. -/
theorem readingDifference (P : Word) (v w : Point) :
    Eq ((P.act v).add (P.act w)) (P.mult.mul (gap v w)) :=
  Point.ext (Axis.rec (diff P.mult.first P.shift.first v.first w.first)
    (diff P.mult.second P.shift.second v.second w.second)
    (diff P.mult.third P.shift.third v.third w.third))

/-- Compatibility requires equal outputs at every coincident axis. -/
def Compatible (v w : Point) (y : Prod Point Point) : Prop :=
  ∀ i, Eq (v.get i) (w.get i) → Eq (y.fst.get i) (y.snd.get i)

/-- Realized readings are compatible. -/
theorem compatible (v w : Point) (P : Word) : Compatible v w (readings v w P) :=
  fun i e => (P.get_act v i).trans ((congrArg (P.axis i).act e).trans (P.get_act w i).symm)

private theorem solve (v w x y : F4) (h : Eq v w → Eq x y) :
    Eq (((x.add y).mul (v.add w).inv).mul (v.add w)) (x.add y) :=
  match F4.decEq (v.add w) .zero with
  | .isTrue e =>
    have t := (eqZero x y).mpr (h ((eqZero v w).mp e))
    (congrArg (fun z : F4 => F4.mul (z.mul (v.add w).inv) (v.add w)) t).trans t.symm
  | .isFalse n => (F4.mul_assoc _ _ _).trans ((congrArg (x.add y).mul
      ((F4.mul_comm _ _).trans ((F4.mul_inv_iff _).mpr n))).trans (F4.mul_one _))

/-- Interpolation reaches every compatible target. -/
theorem interpolateRight {v w : Point} {y : Prod Point Point} (h : Compatible v w y) :
    Eq (readings v w (interpolate v w y)) y :=
  let P := interpolate v w y
  have e : Eq (P.act v) y.fst := cancelPoint _ _
  have s : Eq (P.mult.mul (gap v w)) (y.fst.add y.snd) :=
    Point.ext (Axis.rec (solve _ _ _ _ (h .first)) (solve _ _ _ _ (h .second))
      (solve _ _ _ _ (h .third)))
  have t : Eq (y.fst.add (P.act w)) (y.fst.add y.snd) :=
    (congrArg (fun a => Point.add a (P.act w)) e.symm).trans
      ((readingDifference P v w).trans s)
  Eq.map₂ Prod.mk e ((cancelPoint _ _).symm.trans
    ((congrArg y.fst.add t).trans (cancelPoint _ _)))

/-- Probes differing on every axis recover the entire word. -/
theorem twoProbes (v w : Point) (apart : ∀ i, Not (Eq (v.get i) (w.get i))) :
    IsBijection Eq Eq (readings v w) (interpolate v w) :=
  have recover (a x y : F4) (h : Not (Eq x y)) :
      Eq ((a.mul (x.add y)).mul (x.add y).inv) a :=
    (F4.mul_assoc _ _ _).trans ((congrArg a.mul ((F4.mul_inv_iff _).mpr
      (fun t => h ((eqZero x y).mp t)))).trans (F4.mul_one _))
  ⟨⟨fun _ _ => congrArg (readings v w), fun _ _ => congrArg (interpolate v w)⟩,
    fun P =>
      have e : Eq (((P.act v).add (P.act w)).mul (Point.map F4.inv (gap v w))) P.mult :=
        (congrArg (fun x => Point.mul x (Point.map F4.inv (gap v w)))
          (readingDifference P v w)).trans (Point.ext (Axis.rec
            (recover P.mult.first _ _ (apart .first)) (recover P.mult.second _ _ (apart .second))
            (recover P.mult.third _ _ (apart .third))))
      (congrArg (fun t => decode v ⟨t, P.act v⟩) e).trans ((chart v).right.left P),
    fun _ => interpolateRight (fun i e => False.elim (apart i e))⟩

/-- The zero and all-one probes give a canonical pair of coordinates. -/
theorem zeroOne : IsBijection Eq Eq (readings .zero .one) (interpolate .zero .one) :=
  twoProbes _ _ (Axis.rec F4.zero_ne_one F4.zero_ne_one F4.zero_ne_one)

/-- Right contexts distinguish all words even with a fixed final probe. -/
theorem nerode (v : Point) (P Q : Word) :
    Iff (∀ R, Eq ((P.comp R).act v) ((Q.comp R).act v)) (Eq P Q) :=
  ⟨fun h => (Word.eq_iff_act P Q).mpr (fun x =>
    (P.act_comp (.constant x) v).symm.trans
      ((h (.constant x)).trans (Q.act_comp (.constant x) v))),
    fun e R => congrArg (fun T : Word => (T.comp R).act v) e⟩

/-- Every word is reached from the unit by one letter. Any finite state
encoding that answers right contexts therefore needs at least 4096 states. -/
theorem minimal {S : Type u} {n : Nat} (card : HasCard (Eq (α := S)) n)
    (v : Point) (encode : Word → S) (out : S → Word → Point)
    (correct : ∀ P R, Eq (out (encode P) R) ((P.comp R).act v)) :
    And (∀ P, Eq (Word.unit.comp P) P) (Nat.le 4096 n) :=
  ⟨Word.unit_comp, HasCount.le_of_injective eqEquivalence encode (fun _ _ => True.intro)
    (fun P Q _ _ e => (nerode v P Q).mp fun R => (correct P R).symm.trans
      ((congrArg (fun t => out t R) e).trans (correct Q R))) Word.hasCard card⟩

private theorem prodCount {A B : Type} {p : A → Prop} {q : B → Prop} {m n : Nat}
    (h : HasCount Eq p m) (k : HasCount Eq q n) :
    HasCount Eq (fun z : Prod A B => And (p z.fst) (q z.snd)) (m.mul n) :=
  HasCount.image eqEquivalence
    (HasCount.prod eqEquivalence eqEquivalence h k (fun _ _ e => Eq.subst (motive := p) e))
    (fun z => z) (fun _ t => t) (fun _ _ _ _ e => Eq.map₂ Prod.mk e.left e.right)
    (fun _ _ _ _ e => ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun z t => ⟨z, t, rfl⟩)

/-- Indicator of a zero difference. -/
def hit (x : F4) : Nat := Bool.rec 0 1 (F4.beq x .zero)

/-- Number of axes on which the two probes coincide. -/
def collisions (v w : Point) :=
  let d := gap v w
  (hit d.first).add ((hit d.second).add (hit d.third))

private theorem slopeChoices (a x : F4) :
    HasCount Eq (fun b => Eq (F4.mul b x) (a.mul x)) (Nat.pow 4 (hit x)) :=
  have nz (t : F4) (e : Eq (F4.beq t .zero) .false) :
      HasCount Eq (fun b => Eq (F4.mul b t) (a.mul t)) 1 :=
    have inv (b : F4) : Eq ((b.mul t).mul t.inv) b :=
      (F4.mul_assoc _ _ _).trans ((congrArg b.mul ((F4.mul_inv_iff t).mpr
        (fun z => Bool.false_ne_true (e.symm.trans ((F4.beq_eq_true_iff _ _).mpr z))))).trans
          (F4.mul_one _))
    hasCount_one a rfl (fun b k => (inv b).symm.trans
      ((congrArg (fun u => F4.mul u t.inv) k).trans (inv a)))
  F4.rec (F4.hasCard.congr (fun b => ⟨fun _ => (F4.mul_zero b).trans (F4.mul_zero a).symm,
    fun _ => True.intro⟩)) (nz .one rfl) (nz .two rfl) (nz .three rfl) x

private theorem slopeCount (v w a : Point) :
    HasCount Eq (fun b => Eq (Point.mul b (gap v w)) (a.mul (gap v w)))
      (Nat.pow 4 (collisions v w)) :=
  let d := gap v w
  let c := prodCount (slopeChoices a.first d.first)
    (prodCount (slopeChoices a.second d.second) (slopeChoices a.third d.third))
  have size := (Nat.pow_add 4 (hit d.first) ((hit d.second).add (hit d.third))).trans
    (congrArg (Nat.pow 4 (hit d.first)).mul (Nat.pow_add 4 (hit d.second) (hit d.third)))
  Eq.subst (motive := HasCount Eq (fun b => Eq (Point.mul b d) (a.mul d))) size.symm
    (HasCount.image eqEquivalence c
      (fun t => Point.mk t.fst t.snd.fst t.snd.snd)
      (fun _ h => Point.ext (Axis.rec h.left h.right.left h.right.right))
      (fun _ _ _ _ e => congrArg (fun t => Point.mk t.fst t.snd.fst t.snd.snd) e)
      (fun _ _ _ _ e => Eq.map₂ Prod.mk (congrArg Point.first e)
        (Eq.map₂ Prod.mk (congrArg Point.second e) (congrArg Point.third e)))
      (fun b h => ⟨⟨b.first, b.second, b.third⟩,
        ⟨congrArg Point.first h, congrArg Point.second h, congrArg Point.third h⟩, rfl⟩))

/-- The two readings leave exactly one free slope on each colliding axis. -/
theorem repairSpectrum (v w : Point) (y : Prod Point Point) (h : Compatible v w y) :
    HasCount Eq (fun Q => Eq (readings v w Q) y) (Nat.pow 4 (collisions v w)) :=
  let P := interpolate v w y
  have ep : Eq (readings v w P) y := interpolateRight h
  have d : Eq (P.mult.mul (gap v w)) (y.fst.add y.snd) :=
    (readingDifference P v w).symm.trans (congrArg (fun z => Point.add z.fst z.snd) ep)
  let make := fun a => decode v ⟨a, y.fst⟩
  HasCount.image eqEquivalence (slopeCount v w P.mult) make
    (fun a e =>
      have l : Eq ((make a).act v) y.fst := cancelPoint _ _
      have r : Eq (y.fst.add ((make a).act w)) (y.fst.add y.snd) :=
        (congrArg (fun t => Point.add t ((make a).act w)) l.symm).trans
          ((readingDifference (make a) v w).trans (e.trans d))
      Eq.map₂ Prod.mk l ((cancelPoint _ _).symm.trans
        ((congrArg y.fst.add r).trans (cancelPoint _ _))))
    (fun _ _ _ _ => congrArg make) (fun _ _ _ _ => congrArg Word.mult)
    (fun Q e => ⟨Q.mult, (readingDifference Q v w).symm.trans
        ((congrArg (fun z => Point.add z.fst z.snd) e).trans d.symm),
      ((chart v).right.left Q).symm.trans
        (congrArg (fun t => decode v ⟨Q.mult, t⟩) (congrArg Prod.fst e))⟩)

/-- Inconsistent readings have empty fibre. -/
theorem impossibleReadings (v w : Point) (y : Prod Point Point) (h : Not (Compatible v w y)) :
    HasCount Eq (fun Q => Eq (readings v w Q) y) 0 :=
  hasCount_zero (fun P e => h (Eq.subst (motive := Compatible v w) e (compatible v w P)))

/-- The exact fibre size in binary units. -/
theorem repairBits (v w : Point) (P : Word) :
    HasCount Eq (fun Q => Eq (readings v w Q) (readings v w P))
      (Nat.pow 2 (Nat.mul 2 (collisions v w))) :=
  Eq.subst (motive := HasCount Eq (fun Q => Eq (readings v w Q) (readings v w P)))
    (Nat.pow_mul 2 2 (collisions v w)).symm (repairSpectrum _ _ _ (compatible v w P))

private theorem splitHit {A : Type} (s : A → Nat) (p : Nat → Bool) {m n : Nat}
    (miss : HasCount Eq (fun a => Eq (p (s a)) .true) m)
    (same : HasCount Eq (fun a => Eq (p (s a).succ) .true) n) :
    HasCount Eq (fun z : Prod F4 A => Eq (p ((hit z.fst).add (s z.snd))) .true)
      ((Nat.mul 3 m).add n) :=
  have zero : HasCount Eq (fun a : F4 => Eq a .zero) 1 :=
    hasCount_one .zero rfl (fun _ e => e)
  have free (a : F4) (e : Not (Eq a .zero)) : Eq (hit a) 0 :=
    (Bool.eq_false_or_eq_true (F4.beq a .zero)).elim
      (fun t => False.elim (e ((F4.beq_eq_true_iff _ _).mp t)))
      (fun t => congrArg (Bool.rec (motive := fun _ => Nat) 0 1) t)
  have c := (prodCount AxisMap.hasCount_nonzero miss).union (prodCount zero same)
    (fun _ _ l r e => l.left ((congrArg Prod.fst e).trans r.left))
  Eq.subst (motive := HasCount Eq (fun z : Prod F4 A =>
      Eq (p ((hit z.fst).add (s z.snd))) .true)) (congrArg (Nat.add _) (Nat.one_mul n))
    (c.congr (fun z =>
      have a (h : Not (Eq z.fst .zero)) :
          Eq (p ((hit z.fst).add (s z.snd))) (p (s z.snd)) :=
        congrArg p ((congrArg (fun t => Nat.add t (s z.snd)) (free _ h)).trans
          (Nat.zero_add _))
      have b (h : Eq z.fst .zero) :
          Eq (p ((hit z.fst).add (s z.snd))) (p (s z.snd).succ) :=
        congrArg p ((congrArg (fun t => Nat.add (hit t) (s z.snd)) h).trans
          ((Nat.succ_add 0 _).trans (congrArg Nat.succ (Nat.zero_add _))))
      ⟨fun e => e.elim (fun t => (a t.left).trans t.right)
        (fun t => (b t.left).trans t.right), fun e =>
        match F4.decEq z.fst .zero with
        | .isTrue t => .inr ⟨t, (b t).symm.trans e⟩
        | .isFalse t => .inl ⟨t, (a t).symm.trans e⟩⟩))

/-- Single-axis count for a collision test. -/
def bin (p : Nat → Bool) : Nat :=
  (Bool.rec (motive := fun _ => Nat) 0 3 (p 0)).add (Bool.rec 0 1 (p 1))

private theorem singleHit (p : Nat → Bool) :
    HasCount Eq (fun x => Eq (p (hit x)) .true) (bin p) :=
  have empty (b : Bool) :
      HasCount Eq (fun _ : Unit => Eq b .true) (Bool.rec (motive := fun _ => Nat) 0 1 b) :=
    Bool.rec (hasCount_zero (fun _ => Bool.false_ne_true))
      (hasCount_one .unit rfl (fun x _ => match x with | .unit => rfl)) b
  have sz (b : Bool) : Eq (Nat.mul 3 (Bool.rec 0 1 b)) (Bool.rec 0 3 b) :=
    Bool.rec rfl rfl b
  Eq.subst (motive := HasCount Eq (fun x => Eq (p (hit x)) .true))
    (congrArg (fun t => Nat.add t (Bool.rec 0 1 (p 1))) (sz (p 0)))
    (HasCount.image eqEquivalence (splitHit (fun _ : Unit => 0) p (empty _) (empty _))
      Prod.fst (fun _ t => t) (fun _ _ _ _ => congrArg Prod.fst)
      (fun x y _ _ e => Eq.map₂ Prod.mk e
        (show Eq x.snd y.snd from match x.snd, y.snd with | .unit, .unit => rfl))
      (fun x t => ⟨⟨x, .unit⟩, t, rfl⟩))

/-- Shift a collision test by one. -/
def next (p : Nat → Bool) := fun i : Nat => p i.succ
/-- Two-axis count for a collision test. -/
def twice (p : Nat → Bool) := (Nat.mul 3 (bin p)).add (bin (next p))

private theorem doubleHit (p : Nat → Bool) :
    HasCount Eq (fun z : Prod F4 F4 => Eq (p ((hit z.fst).add (hit z.snd))) .true)
      (twice p) :=
  splitHit hit p (singleHit p) (singleHit (next p))

/-- Count ordered pairs according to any Boolean test on their collision number. -/
theorem pairDistribution (p : Nat → Bool) :
    HasCount Eq (fun z : Prod Point Point => Eq (p (collisions z.fst z.snd)) .true)
      (Nat.mul 64 ((Nat.mul 3 (twice p)).add (twice (next p)))) :=
  have c := splitHit (fun z : Prod F4 F4 => (hit z.fst).add (hit z.snd)) p
    (doubleHit p) (doubleHit (next p))
  let score := fun d : Point => (hit d.first).add ((hit d.second).add (hit d.third))
  have d : HasCount Eq (fun x => Eq (p (score x)) .true)
      ((Nat.mul 3 (twice p)).add (twice (next p))) :=
    HasCount.image eqEquivalence c (fun z => Point.mk z.fst z.snd.fst z.snd.snd)
      (fun _ h => h) (fun _ _ _ _ e => congrArg (fun z => Point.mk z.fst z.snd.fst z.snd.snd) e)
      (fun _ _ _ _ e => Eq.map₂ Prod.mk (congrArg Point.first e)
        (Eq.map₂ Prod.mk (congrArg Point.second e) (congrArg Point.third e)))
      (fun x h => ⟨⟨x.first, x.second, x.third⟩, h, rfl⟩)
  let change := fun z : Prod Point Point => Prod.mk z.fst (z.fst.add z.snd)
  have inv (z) : Eq (change (change z)) z := congrArg (Prod.mk z.fst) (cancelPoint _ _)
  HasCount.image eqEquivalence (prodCount Point.hasCard d) change
    (fun z h => (congrArg (fun t => p (score t)) (cancelPoint z.fst z.snd)).trans h.right)
    (fun _ _ _ _ => congrArg change)
    (fun x y _ _ e => (inv x).symm.trans ((congrArg change e).trans (inv y)))
    (fun z h => ⟨change z, ⟨True.intro, h⟩, (inv z).symm⟩)

/-- Number of ordered pairs with precisely r colliding axes. -/
def Pairs (r n : Nat) :=
  HasCount Eq (fun z : Prod Point Point => Eq (collisions z.fst z.snd) r) n

private theorem bucket (r : Nat) :
    let p := fun i => Nat.beq i r
    Pairs r (Nat.mul 64 ((Nat.mul 3 (twice p)).add (twice (next p)))) :=
  (pairDistribution (fun i => Nat.beq i r)).congr (fun _ =>
    ⟨Nat.eq_of_beq_eq_true, fun e => (congrArg (fun i => Nat.beq i r) e).trans (Nat.beq_refl r)⟩)

/-- The four bins exhaust all 4096 ordered probe pairs. -/
theorem pairCounts :
    And (Pairs 0 1728) (And (Pairs 1 1728) (And (Pairs 2 576) (Pairs 3 64))) :=
  ⟨bucket 0, bucket 1, bucket 2, bucket 3⟩

/-- Conventional product of a factor list, with the rightmost map acting first. -/
def composeList (fs : List AxisMap) := fs.foldl AxisMap.comp AxisMap.unit

/-- Commutative product on a chronological suffix. A reset makes it zero. -/
def slopes : List AxisMap → F4 :=
  List.rec (motive := fun _ => F4) .one (fun f _ p => p.mul f.mult)

/-- Linear sum of the translations, each weighted by the product of all later slopes. -/
def weighted : List AxisMap → F4 :=
  List.rec (motive := fun _ => F4) .zero
    (fun f rest b => ((slopes rest).mul f.shift).add b)

/-- Read the factors in application order. The products in the first stage
depend only on slopes, and the second stage is one field sum. -/
def shortcut (fs : List AxisMap) : AxisMap := ⟨slopes fs.reverse, weighted fs.reverse⟩

private theorem scan (xs : List AxisMap) :
    Eq (composeList xs.reverse) ⟨slopes xs, weighted xs⟩ :=
  List.rec (motive := fun ys => Eq (composeList ys.reverse) ⟨slopes ys, weighted ys⟩)
    rfl (fun f rest h =>
      (congrArg composeList (List.reverse_cons (a := f) (as := rest))).trans
        (List.foldl_append.trans (congrArg (fun g : AxisMap => g.comp f) h))) xs

/-- The two stages compute the full product, with arbitrary interleaved resets. -/
theorem shortcut_eq (fs : List AxisMap) : Eq (composeList fs) (shortcut fs) :=
  (congrArg composeList (List.reverse_reverse fs).symm).trans (scan fs.reverse)

/-- Right-to-left product of words. -/
def composeWords : List Word → Word :=
  List.rec (motive := fun _ => Word) .unit (fun P _ Q => P.comp Q)

/-- Run three independent scans. -/
def shortcutWords (fs : List Word) :=
  Word.ofAxes fun i => shortcut (fs.map (fun P => P.axis i))

private theorem foldLeft (f : AxisMap) (fs : List AxisMap) :
    Eq (fs.foldl AxisMap.comp f) (f.comp (composeList fs)) :=
  have step : ∀ (xs : List AxisMap) (a b : AxisMap),
      Eq (xs.foldl AxisMap.comp (a.comp b)) (a.comp (xs.foldl AxisMap.comp b)) :=
    List.rec (fun _ _ => rfl) (fun g rest h a b =>
      (congrArg (fun z => rest.foldl AxisMap.comp z) (a.comp_assoc b g)).trans (h a (b.comp g)))
  (congrArg (fun z => fs.foldl AxisMap.comp z) (f.comp_unit).symm).trans (step fs f .unit)

/-- Projection to each axis commutes with products of arbitrary length. -/
theorem composeAxis (fs : List Word) (i : Axis) :
    Eq ((composeWords fs).axis i) (composeList (fs.map (fun P => P.axis i))) :=
  List.rec (motive := fun xs =>
    Eq ((composeWords xs).axis i) (composeList (xs.map (fun P => P.axis i))))
    (Word.axis_unit i) (fun P rest h =>
      (P.axis_comp (composeWords rest) i).trans
        ((congrArg (P.axis i).comp h).trans
          ((foldLeft (P.axis i) (rest.map (fun Q => Q.axis i))).symm.trans
            (congrArg (fun z => (rest.map (fun Q => Q.axis i)).foldl AxisMap.comp z)
              (AxisMap.unit_comp _).symm)))) fs

/-- The three scans recover the composed word. -/
theorem shortcutWords_eq (fs : List Word) : Eq (composeWords fs) (shortcutWords fs) :=
  Word.ext fun i => (composeAxis fs i).trans
    ((shortcut_eq _).trans
      (Word.axis_ofAxes (fun j => shortcut (fs.map (fun P => P.axis j))) i).symm)

/-! ### One-bit readout -/

/-- Number of states encoded as true. -/
def weight (m : F4 → Bool) := count4 fun x => Bool.rec 0 1 (m x)

/-- Count correct answers in a message bin. True predicts the negative character. -/
def binScore (m : F4 → Bool) (j : F4) (b a : Bool) :=
  count4 fun x => Bool.rec 0 1 (Bool.and (Bool.beq (m x) b)
    (F2.beq (sympAxis j x) (Bool.rec .zero .one a)))

/-- Sum over both messages and the three nonconstant characters. -/
def total (f : F4 → Bool → Nat) :=
  let t := fun j => (f j .false).add (f j .true)
  ((t .one).add (t .two)).add (t .three)

/-- Total correct among twelve equally weighted state-query pairs. -/
def correct (m : F4 → Bool) (d : F4 → Bool → Bool) :=
  total fun j b => binScore m j b (d j b)

/-- Optimize each decoding decision separately. -/
def optimal (m : F4 → Bool) :=
  total fun j b => Nat.max (binScore m j b .false) (binScore m j b .true)

/-- An optimal decoder, breaking ties towards the negative sign. -/
def best (m : F4 → Bool) (j : F4) (b : Bool) :=
  Nat.ble (binScore m j b .false) (binScore m j b .true)

/-- Optimization neither loses any decoder nor overestimates what can be attained. -/
theorem decoderOptimum (m : F4 → Bool) (d : F4 → Bool → Bool) :
    And (Nat.le (correct m d) (optimal m)) (Eq (correct m (best m)) (optimal m)) :=
  have bound (j : F4) (b : Bool) : Nat.le (binScore m j b (d j b))
      (Nat.max (binScore m j b .false) (binScore m j b .true)) :=
    Bool.rec (motive := fun t => Nat.le (binScore m j b t)
      (Nat.max (binScore m j b .false) (binScore m j b .true)))
      (Nat.le_max_left _ _) (Nat.le_max_right _ _) (d j b)
  have reach (j : F4) (b : Bool) : Eq (binScore m j b (best m j b))
      (Nat.max (binScore m j b .false) (binScore m j b .true)) :=
    (Bool.eq_false_or_eq_true (best m j b)).elim
      (fun h => (congrArg (binScore m j b) h).trans
        (Nat.max_eq_right (Nat.le_of_ble_eq_true h)).symm)
      (fun h => (congrArg (binScore m j b) h).trans
        (Nat.max_eq_left (Nat.le_of_lt (Nat.lt_of_not_ge (fun e =>
          Bool.false_ne_true (h.symm.trans (Nat.ble_eq_true_of_le e)))))).symm)
  have le (j : F4) := Nat.add_le_add (bound j .false) (bound j .true)
  have eq (j : F4) := Eq.map₂ Nat.add (reach j .false) (reach j .true)
  ⟨Nat.add_le_add (Nat.add_le_add (le .one) (le .two)) (le .three),
    Eq.map₂ Nat.add (Eq.map₂ Nat.add (eq .one) (eq .two)) (eq .three)⟩

private def both (p : Bool → Bool) := Bool.and (p .false) (p .true)

private theorem specialize {p : Bool → Bool} (h : Eq (both p) .true) (b : Bool) :
    Eq (p b) .true :=
  let e := Bool.and_eq_true_iff.mp h
  Bool.rec e.left e.right b

/-- The unrestricted and balanced ceilings are nine and eight out of twelve. -/
theorem classical (m : F4 → Bool) :
    And (Nat.le (optimal m) 9) (Eq (weight m) 2 → Nat.le (optimal m) 8) :=
  let test := fun f => Bool.and (Nat.ble (optimal f) 9)
    (Nat.ble (optimal f) (Bool.rec (motive := fun _ => Nat) 9 8 (Nat.beq (weight f) 2)))
  have h : Eq (both fun a => both fun b => both fun c => both fun d =>
      test (F4.rec (motive := fun _ => Bool) a b c d)) .true := rfl
  have e := Bool.and_eq_true_iff.mp (specialize (specialize (specialize
    (specialize h (m .zero)) (m .one)) (m .two)) (m .three))
  have k : Nat.le (optimal m) (Bool.rec (motive := fun _ => Nat) 9 8 (Nat.beq (weight m) 2)) :=
    Nat.le_of_ble_eq_true e.right
  ⟨Nat.le_of_ble_eq_true e.left, fun t =>
    Eq.subst (motive := fun n => Nat.le (optimal m)
      (Bool.rec (motive := fun _ => Nat) 9 8 (Nat.beq n 2))) t k⟩

/-- A singleton bin and a balanced coordinate attain the respective ceilings. -/
theorem classicalWitnesses :
    And (Eq (optimal (F4.beq .zero)) 9) (And (Eq (weight F4.high) 2) (Eq (optimal F4.high) 8)) :=
  ⟨rfl, rfl, rfl⟩

/-! ### Character dipoles -/

/-- Integral three-vector. -/
abbrev Vec := Prod Int (Prod Int Int)

/-- Coordinatewise sum. -/
def plus (x y : Vec) : Vec :=
  ⟨x.fst.add y.fst, x.snd.fst.add y.snd.fst, x.snd.snd.add y.snd.snd⟩

/-- Integer scalar multiplication. -/
def times (a : Int) (x : Vec) : Vec := ⟨a.mul x.fst, a.mul x.snd.fst, a.mul x.snd.snd⟩

/-- Euclidean scalar product. -/
def dot (x y : Vec) :=
  ((x.fst.mul y.fst).add (x.snd.fst.mul y.snd.fst)).add (x.snd.snd.mul y.snd.snd)

/-- Sum over all four states. -/
def sumVec (r : F4 → Vec) := plus (plus (r .zero) (r .one)) (plus (r .two) (r .three))

/-- Unnormalized Fourier coefficient of a vector-valued encoding. -/
def dipole (r : F4 → Vec) (j : F4) := sumVec fun x => times (chi j x) (r x)

/-- The six signed coordinate directions. -/
inductive OctVertex where
  | x | y | z | nx | ny | nz

/-- Coordinates of a vertex of the unit octahedron. -/
def vertex : OctVertex → Vec :=
  let a : Vec := ⟨Int.one, Int.zero, Int.zero⟩
  let b : Vec := ⟨Int.zero, Int.one, Int.zero⟩
  let c : Vec := ⟨Int.zero, Int.zero, Int.one⟩
  let neg := times (Int.negSucc 0)
  OctVertex.rec (motive := fun _ => Vec) a b c (neg a) (neg b) (neg c)

/-- Squared dipole norm. -/
def normSq (r : F4 → OctVertex) (j : F4) :=
  let t := dipole (fun x => vertex (r x)) j
  (dot t t).natAbs

/-- Three sorted squared norms. -/
abbrev Spectrum := Prod Nat (Prod Nat Nat)

/-- Sort by three compare-exchange steps. -/
def sorted (a b c : Nat) : Spectrum :=
  let u := Nat.min a b
  let v := Nat.max a b
  ⟨Nat.min u c, Nat.min (Nat.max u c) v, Nat.max v c⟩

/-- Spectrum of the three query dipoles. -/
def spectrum (r : F4 → OctVertex) :=
  sorted (normSq r .one) (normSq r .two) (normSq r .three)

/-- A four-entry octahedral code. -/
def code (a b c d : OctVertex) : F4 → OctVertex := F4.rec a b c d

/-- Test for a particular triple of squared lengths. -/
def same (s t : Spectrum) :=
  Bool.and (Nat.beq s.fst t.fst) (Bool.and (Nat.beq s.snd.fst t.snd.fst)
    (Nat.beq s.snd.snd t.snd.snd))

private theorem sameEq {s t : Spectrum} (e : Eq (same s t) .true) : Eq s t :=
  let h := Bool.and_eq_true_iff.mp e
  let k := Bool.and_eq_true_iff.mp h.right
  Eq.map₂ Prod.mk (Nat.eq_of_beq_eq_true h.left)
    (Eq.map₂ Prod.mk (Nat.eq_of_beq_eq_true k.left) (Nat.eq_of_beq_eq_true k.right))

/-- The nine possible sorted spectra. -/
def listed (s : Spectrum) : Bool :=
  Bool.or (same s ⟨0, 0, 0⟩) (Bool.or (same s ⟨0, 0, 8⟩) (Bool.or (same s ⟨0, 0, 16⟩)
    (Bool.or (same s ⟨0, 8, 8⟩) (Bool.or (same s ⟨2, 2, 2⟩) (Bool.or (same s ⟨2, 2, 6⟩)
      (Bool.or (same s ⟨2, 2, 10⟩) (Bool.or (same s ⟨2, 6, 6⟩) (same s ⟨4, 4, 4⟩))))))))

private def every (p : OctVertex → Bool) :=
  Bool.and (Bool.and (p .x) (Bool.and (p .y) (p .z)))
    (Bool.and (p .nx) (Bool.and (p .ny) (p .nz)))

private theorem useVertex {p : OctVertex → Bool} (h : Eq (every p) .true) (a : OctVertex) :
    Eq (p a) .true :=
  let e := Bool.and_eq_true_iff.mp h
  let l := Bool.and_eq_true_iff.mp e.left
  let r := Bool.and_eq_true_iff.mp e.right
  let u := Bool.and_eq_true_iff.mp l.right
  let v := Bool.and_eq_true_iff.mp r.right
  OctVertex.rec l.left u.left u.right r.left v.left v.right a

set_option maxHeartbeats 6000000 in
-- Evaluate the three squared norms on all 6⁴ assignments.
/-- Every octahedral encoding has one of the nine spectra. -/
theorem octahedron (r : F4 → OctVertex) : Eq (listed (spectrum r)) .true :=
  have h : Eq (every fun a => every fun b => every fun c => every fun d =>
      listed (spectrum (code a b c d))) .true := rfl
  useVertex (useVertex (useVertex (useVertex h (r .zero)) (r .one)) (r .two)) (r .three)

private theorem casesListed {P : Spectrum → Prop}
    (a : P ⟨0, 0, 0⟩) (b : P ⟨0, 0, 8⟩) (c : P ⟨0, 0, 16⟩)
    (d : P ⟨0, 8, 8⟩) (e : P ⟨2, 2, 2⟩) (f : P ⟨2, 2, 6⟩)
    (g : P ⟨2, 2, 10⟩) (h : P ⟨2, 6, 6⟩) (i : P ⟨4, 4, 4⟩)
    {s : Spectrum} (k : Eq (listed s) .true) : P s :=
  have take {t : Spectrum} (u : P t) (v : Eq (same s t) .true) : P s :=
    Eq.subst (motive := P) (sameEq v).symm u
  (Bool.or_eq_true_iff.mp k).elim (take a) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take b) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take c) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take d) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take e) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take f) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take g) fun l =>
  (Bool.or_eq_true_iff.mp l).elim (take h) (take i)

/-- Every listed spectrum is attained, including the maximizing triple. -/
theorem spectraExact (s : Spectrum) :
    Iff (Eq (listed s) .true) (Exists fun r => Eq (spectrum r) s) :=
  ⟨casesListed (P := fun t => Exists fun r => Eq (spectrum r) t)
    ⟨code .x .x .x .x, rfl⟩ ⟨code .x .x .y .y, rfl⟩ ⟨code .x .x .nx .nx, rfl⟩
    ⟨code .x .y .nx .ny, rfl⟩ ⟨code .x .x .x .y, rfl⟩ ⟨code .x .x .y .z, rfl⟩
    ⟨code .x .x .y .nx, rfl⟩ ⟨code .x .y .z .nx, rfl⟩ ⟨code .x .x .x .nx, rfl⟩,
    fun t => let ⟨r, e⟩ := t
             (congrArg listed e.symm).trans (octahedron r)⟩

/-- An upper bound on one hundred times the sum of the three square roots.
Each component is certified separately by squaring. -/
def Upper (s : Spectrum) (n : Nat) : Prop :=
  Exists fun a : Nat => Exists fun b : Nat => Exists fun c : Nat =>
    And (Nat.le (Nat.mul 10000 s.fst) (a.mul a))
      (And (Nat.le (Nat.mul 10000 s.snd.fst) (b.mul b))
        (And (Nat.le (Nat.mul 10000 s.snd.snd) (c.mul c)) (Nat.le ((a.add b).add c) n)))

private theorem upper {s : Spectrum} (a b c : Nat)
    (h : Eq (Bool.and (Nat.ble (Nat.mul 10000 s.fst) (a.mul a))
        (Bool.and (Nat.ble (Nat.mul 10000 s.snd.fst) (b.mul b))
          (Bool.and (Nat.ble (Nat.mul 10000 s.snd.snd) (c.mul c))
            (Nat.ble ((a.add b).add c) 610)))) .true) : Upper s 610 :=
  let x := Bool.and_eq_true_iff.mp h
  let y := Bool.and_eq_true_iff.mp x.right
  let z := Bool.and_eq_true_iff.mp y.right
  ⟨a, b, c, Nat.le_of_ble_eq_true x.left, Nat.le_of_ble_eq_true y.left,
    Nat.le_of_ble_eq_true z.left, Nat.le_of_ble_eq_true z.right⟩

/-- Every other spectrum scores at most 6.1. For (2,2,10) use finer
hundredths to separate it from the winning score. -/
theorem dominance (r : F4 → OctVertex) :
    Or (Eq (spectrum r) ⟨2, 6, 6⟩) (Upper (spectrum r) 610) :=
  casesListed (P := fun s => Or (Eq s ⟨2, 6, 6⟩) (Upper s 610))
    (.inr (upper 0 0 0 rfl)) (.inr (upper 0 0 283 rfl)) (.inr (upper 0 0 400 rfl))
    (.inr (upper 0 283 283 rfl)) (.inr (upper 142 142 142 rfl)) (.inr (upper 142 142 245 rfl))
    (.inr (upper 142 142 317 rfl)) (.inl rfl) (.inr (upper 200 200 200 rfl)) (octahedron r)

/-- Lower and upper certificates for the optimum. In units of 1/100,
the winning sum √2 + 2√6 lies between 629 and 632. The success
probability is one half plus the sum divided by 24. -/
theorem octahedralOptimum :
    let s := spectrum (code .x .y .z .nx)
    And (Eq s ⟨2, 6, 6⟩)
      (And (Nat.le (Nat.mul 141 141) (Nat.mul 10000 s.fst))
      (And (Nat.le (Nat.mul 244 244) (Nat.mul 10000 s.snd.fst))
      (And (Nat.le (Nat.mul 244 244) (Nat.mul 10000 s.snd.snd))
      (And (Nat.lt 610 (Nat.add 141 (Nat.mul 2 244))) (Upper s 632))))) :=
  ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, 142, 245, 245,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl⟩

/-- The winning length sum squared is 26 + 8√3. Comparing this with
36 and 48 reduces to 10² < 8²·3 and 4²·3 < 11², respectively.
The other comparisons clear the smaller radical bounds. -/
theorem separation :
    And (Eq (Nat.add 2 (Nat.mul 4 6)) 26)
    (And (Nat.lt 48 121) (And (Nat.lt 18 24) (And (Nat.lt 20 36)
      (And (Nat.lt 100 192) (And (Nat.lt 9 12)
        (And (Nat.lt (Nat.mul 6 100) 629)
          (Nat.lt (Nat.mul 632 632) (Nat.mul 48 10000)))))))) :=
  ⟨rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl, Nat.le_of_ble_eq_true rfl,
    Nat.le_of_ble_eq_true rfl⟩

/-- Four equidistant vectors with squared radius three. -/
def tetrahedron (x : F4) : Vec := ⟨chi .one x, chi .two x, chi .three x⟩

/-- Zero vector. -/
def origin : Vec := ⟨Int.zero, Int.zero, Int.zero⟩

/-- The frame is centered. -/
theorem centered : Eq (sumVec tetrahedron) origin := rfl

/-- Its vertex Gram matrix has diagonal three and off-diagonal minus one. -/
theorem regular (x y : F4) :
    Eq (dot (tetrahedron x) (tetrahedron y))
      (Bool.rec (motive := fun _ => Int) (.negSucc 0) (.ofNat 3) (F4.beq x y)) :=
  F4.rec (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y)
    (F4.rec rfl rfl rfl rfl y) (F4.rec rfl rfl rfl rfl y) x

/-- The three nonconstant characters are indexed by the axes. -/
def query (i : Axis) : F4 := Axis.rec .one .two .three i

/-- Character dipoles after affine substitution of the state labels. -/
def transported (f : AxisMap) (i : Axis) :=
  dipole (fun x => tetrahedron (f.act x)) (query i)

/-- The target Gram matrix, sixteen times the identity. -/
def diagonal (i j : Axis) : Int :=
  Bool.rec Int.zero (.ofNat 16) (F4.beq (query i) (query j))

private def axes (p : Axis → Bool) :=
  Bool.and (p .first) (Bool.and (p .second) (p .third))

private theorem axisTest {p : Axis → Bool} (h : Eq (axes p) .true) (i : Axis) :
    Eq (p i) .true :=
  let e := Bool.and_eq_true_iff.mp h
  let k := Bool.and_eq_true_iff.mp e.right
  Axis.rec e.left k.left k.right i

/-- All twelve units preserve the three dipole inner products. -/
theorem unitGram (f : AxisMap) (h : f.IsReversible) (i j : Axis) :
    Eq (dot (transported f i) (transported f j)) (diagonal i j) :=
  let test := fun a b i j =>
    let g := AxisMap.mk a b
    Nat.beq ((dot (transported g i) (transported g j)).sub (diagonal i j)).natAbs 0
  have all : Eq (F4.all fun a => Bool.or (F4.beq a .zero)
      (F4.all fun b => axes fun u => axes fun v => test a b u v)) .true := rfl
  have k := Bool.or_eq_true_iff.mp ((F4.all_eq_true_iff _).mp all f.mult)
  k.elim (fun e => False.elim (h ((F4.beq_eq_true_iff _ _).mp e))) fun e =>
    Int.sub_eq_zero.mp (Int.natAbs_eq_zero.mp (Nat.eq_of_beq_eq_true
      (axisTest (axisTest ((F4.all_eq_true_iff _).mp e f.shift) i) j)))

/-- Equal-length orthogonal dipoles before any substitution. Normalizing
by √3 gives total length 4√3 and success probability 1/2 + √3/6. -/
theorem tetrahedralGram (i j : Axis) :
    Eq (dot (dipole tetrahedron (query i)) (dipole tetrahedron (query j))) (diagonal i j) :=
  unitGram .unit (fun e => F4.zero_ne_one e.symm) i j

/-- All four resets annihilate every nonconstant dipole. -/
theorem resetDipoles (f : AxisMap) (h : Eq f.mult .zero) (i : Axis) :
    Eq (transported f i) origin :=
  have k (b : F4) : Eq (transported ⟨.zero, b⟩ i) origin :=
    F4.rec (Axis.rec rfl rfl rfl i) (Axis.rec rfl rfl rfl i)
      (Axis.rec rfl rfl rfl i) (Axis.rec rfl rfl rfl i) b
  (congrArg (fun a => transported ⟨a, f.shift⟩ i) h).trans (k f.shift)

end Omega.ClosedWord.ProjectionQuotient
