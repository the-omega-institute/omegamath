/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Complete
public import OmegaMath.Arithmetic.RootIsolation.SeparablePart

/-!
Omega original.

Whether a polynomial `a` with rational coefficients vanishes at a real root `x` of a nonzero
polynomial. Two polynomials with `u a + v b = 1` have no common root, and along every real number
one of them stays away from zero. Hence either `a` vanishes at `x` or its enclosures at `x` avoid
zero from some level on, and a real root of a product is a root of one of the factors. At the root
of a computed interval of `q` the decision reads the signs of the greatest common divisor of `q`
and `a` at the two rational endpoints.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same)
open CommRingOps (Divides Comaximal)
open FiniteRatio (Le Lt Equivalent zero one)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)
open RatioInterval (Mem Inside AvoidsZero mem_lower mem_iff_of_ordered)
open RatioInterval.Sequence (IsDyadic Overlap)

/-- From some level on the interval values of a polynomial along a sequence at the dyadic rate are
at most `ε` wide. -/
theorem exists_width_le (p : List FiniteRatio) {x : Nat → RatioInterval} (hx : IsDyadic x)
    {ε : FiniteRatio} (hε : Lt zero ε) :
    Exists (fun N => ∀ k, Nat.le N k → Le (evaluate p x k).width.abs ε) :=
  Exists.intro (ε.denPred.add (evaluationShift p x)) (fun _ hk =>
    FiniteRatio.le_trans (RatioInterval.Sequence.abs_width_antitone
        (fun k => ordered_horner p (x k)) (nested_evaluate p hx.ordered hx.nested) hk)
      (FiniteRatio.le_trans ((isDyadic_horner_evaluationShift p hx).rate ε.denPred)
        (FiniteRatio.dyadic_le_of_pos hε)))

/-- If `u a + v b = 1`, then along every ordered nested sequence at the dyadic rate the interval
value of `a` or that of `b` avoids zero at some level. -/
theorem avoidsZero_of_comaximal {a b : List FiniteRatio} (h : polynomials.Comaximal a b)
    {x : Nat → RatioInterval} (hx : IsDyadic x) :
    Exists (fun k => Or (AvoidsZero (evaluate a x k)) (AvoidsZero (evaluate b x k))) :=
  h.elim (fun u h => h.elim (fun v h =>
    let U := valueBound u x
    let V := valueBound v x
    (FiniteRatio.exists_pos_mul_lt (U.add V) FiniteRatio.zero_lt_one).elim (fun ε hε =>
      (exists_width_le a hx hε.left).elim (fun M hM =>
        (exists_width_le b hx hε.left).elim (fun N hN =>
          let k := Nat.max M N
          let y := (x k).lower
          have my : Mem y (x k) := mem_lower (x k)
          have small : ∀ p, Le (evaluate p x k).width.abs ε →
              Or (AvoidsZero (evaluate p x k)) (Le (value p y).abs ε) := fun p w =>
            (avoidsZero_or_zero_mem (ordered_horner p (x k))).elim Or.inl (fun z =>
              Or.inr (abs_le_of_zero_mem ((mem_iff_of_ordered (ordered_horner p (x k))).mp
                (value_mem_horner p my)) z w))
          Exists.intro k ((small a (hM k (Nat.le_max_left M N))).elim Or.inl (fun ha =>
            (small b (hN k (Nat.le_max_right M N))).elim Or.inr (fun hb =>
              have part : ∀ (p : List FiniteRatio) {t : FiniteRatio}, Le t.abs ε →
                  Le ((value p y).mul t).abs ((valueBound p x).mul ε) := fun p {t} ht =>
                FiniteRatio.le_trans (FiniteRatio.le_of_equivalent (FiniteRatio.abs_mul _ t))
                  (FiniteRatio.mul_le_mul (abs_value_le_valueBound p hx k my) ht
                    (FiniteRatio.abs_nonneg t) (FiniteRatio.le_trans (FiniteRatio.abs_nonneg _)
                      (abs_value_le_valueBound p hx k my)))
              have identity : Equivalent
                  (((value u y).mul (value a y)).add ((value v y).mul (value b y))) one :=
                equivalent_trans (equivalent_symm (equivalent_trans
                  (value_add (polynomials.mul u a) (polynomials.mul v b) y)
                  (FiniteRatio.add_congr (value_mul u a y) (value_mul v b y))))
                  (equivalent_trans (value_same h y) (value_one y))
              have large : Le one (ε.mul (U.add V)) := FiniteRatio.le_congr identity
                (equivalent_trans (equivalent_symm (rationalRingLaws.add_mul U V ε))
                  (FiniteRatio.mul_comm _ _))
                (FiniteRatio.le_trans (FiniteRatio.le_abs_self _)
                  (FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _)
                    (FiniteRatio.add_le_add (part u ha) (part v hb))))
              False.elim (lt_iff_not_le.mp hε.right.right large)))))))))

/-- A polynomial whose interval value at `x` avoids zero at some level does not vanish at `x`. -/
theorem IsRoot.not_avoidsZero {a : List FiniteRatio} {x : Nat → RatioInterval} (h : IsRoot a x)
    (k : Nat) : Not (AvoidsZero (evaluate a x k)) := fun g =>
  g.elim (fun g => lt_iff_not_le.mp g.left (h.zero k).left)
    (fun g => lt_iff_not_le.mp g.right (h.zero k).right)

/-- Polynomials with `u a + v b = 1` have no common real root. -/
theorem IsRoot.not_of_comaximal {a b : List FiniteRatio} {x : Nat → RatioInterval}
    (ha : IsRoot a x) (h : polynomials.Comaximal a b) : Not (IsRoot b x) := fun hb =>
  (avoidsZero_of_comaximal h ha.isDyadic).elim (fun k g =>
    g.elim (ha.not_avoidsZero k) (hb.not_avoidsZero k))

/-- If `q = d e` and the interval value of `e` at a real root `x` of `q` avoids zero at some level,
then `x` is a real root of `d`. -/
theorem IsRoot.of_mul_of_avoidsZero {q d e : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot q x) (he : Same ratios q (polynomials.mul d e)) {k : Nat}
    (away : AvoidsZero (evaluate e x k)) : IsRoot d x :=
  isRoot_iff_vanishes.mpr (And.intro h.isDyadic ((away_of_avoidsZero e away).abs.elim (fun c hc =>
    have inv := FiniteRatio.inv_pos_iff.mpr hc.left
    h.vanishes.of_le c.inv k (fun j hj y hy =>
      have my : Mem y (x k) := RatioInterval.mem_of_inside (h.isDyadic.ordered j)
        (h.isDyadic.nested k j hj) hy
      FiniteRatio.le_congr
        (equivalent_trans (rationalRingLaws.mul_assoc _ c c.inv)
          (equivalent_trans (FiniteRatio.mul_congr (equivalent_refl _)
            (FiniteRatio.mul_inv_cancel_of_ne (FiniteRatio.ne_zero_of_pos hc.left)))
            (rationalRingLaws.mul_one _)))
        (FiniteRatio.mul_congr (equivalent_symm (equivalent_trans
            (FiniteRatio.abs_congr (equivalent_trans (value_same he y) (value_mul d e y)))
            (FiniteRatio.abs_mul _ _))) (equivalent_refl _))
        (FiniteRatio.mul_le_mul_of_nonneg_right inv.left
          (FiniteRatio.mul_le_mul_of_nonneg_left (FiniteRatio.abs_nonneg (value d y))
            (hc.right y my)))))))

/-- A common real root of two polynomials is a real root of every combination of them. -/
theorem IsRoot.combination {a b : List FiniteRatio} {x : Nat → RatioInterval} (ha : IsRoot a x)
    (hb : IsRoot b x) (u v : List FiniteRatio) :
    IsRoot (polynomials.add (polynomials.mul u a) (polynomials.mul v b)) x :=
  have l := polynomialsLaws
  have ha' := (ha.of_divides (Divides.mul_left l u a)).vanishes
  have hb' := (hb.of_divides (Divides.mul_left l v b)).vanishes
  isRoot_iff_vanishes.mpr (And.intro ha.isDyadic (fun ε hε =>
    (ha' _ (FiniteRatio.half_pos hε)).elim (fun M hM =>
      (hb' _ (FiniteRatio.half_pos hε)).elim (fun N hN =>
        Exists.intro (Nat.max M N) (fun k hk y hy => FiniteRatio.le_congr
          (equivalent_symm (FiniteRatio.abs_congr (value_add _ _ y)))
          (FiniteRatio.half_add_half ε)
          (FiniteRatio.le_trans (FiniteRatio.abs_add_le _ _) (FiniteRatio.add_le_add
            (hM k (Nat.le_trans (Nat.le_max_left M N) hk) y hy)
            (hN k (Nat.le_trans (Nat.le_max_right M N) hk) y hy))))))))

/-- The common real roots of two polynomials are the real roots of their greatest common divisor. -/
theorem isRoot_gcd_iff {a b : List FiniteRatio} {x : Nat → RatioInterval} :
    Iff (IsRoot (gcd a b) x) (And (IsRoot a x) (IsRoot b x)) :=
  have l := polynomialsLaws
  have common := ((gcd_spec a b).right.left (gcd a b)).mp (Divides.refl l (gcd a b))
  Iff.intro (fun h => And.intro (h.of_divides common.left) (h.of_divides common.right))
    (fun h => (h.left.combination h.right _ _).of_divides
      (Divides.of_eqv l (gcd_spec a b).left))

/-- At a real root `x` of a nonzero polynomial `p`, every polynomial `a` with rational coefficients
either vanishes or is visibly different from zero: one of its interval values avoids zero. For the
roots of the computed intervals `isRoot_rootIn_iff` gives a test. -/
theorem IsRoot.isRoot_or_avoidsZero {p : List FiniteRatio} {x : Nat → RatioInterval}
    (h : IsRoot p x) (hp : Not (Same ratios p List.nil)) (a : List FiniteRatio) :
    Or (IsRoot a x) (Exists (fun k => AvoidsZero (evaluate a x k))) :=
  let l := polynomialsLaws
  let q := separablePart p
  let d := gcd q a
  let s := separation p hp
  have hq : IsRoot q x := (isRoot_separablePart_iff hp x).mpr h
  have common := ((gcd_spec q a).right.left d).mp (Divides.refl l d)
  common.left.elim (fun e he =>
    have apart : polynomials.Comaximal e d := Comaximal.symm l
      (FieldPolynomial.Separable.comaximal rationalFieldLaws
        (Exists.intro s.left (Exists.intro s.right s.identity)) he)
    let u := (extendedGcd q a).left
    let v := (extendedGcd q a).right
    have multiple : polynomials.Divides e (polynomials.mul u q) :=
      Divides.congr l (l.refl e) (l.mul_comm q u)
        (Divides.mul l (Divides.congr l (l.refl e) (l.symm he) (Divides.mul_left l d e)) u)
    have cancel : Same ratios (polynomials.add d (polynomials.neg (polynomials.mul u q)))
        (polynomials.mul v a) :=
      l.trans (l.add_congr (l.symm (gcd_spec q a).left) (l.refl _))
        (l.trans (l.add_congr (l.add_comm _ _) (l.refl _))
          (l.trans (l.add_assoc _ _ _)
            (l.trans (l.add_congr (l.refl _) (l.add_neg _)) (l.add_zero _))))
    have negated : polynomials.Divides e (polynomials.neg (polynomials.mul u q)) :=
      multiple.elim (fun m hm => Exists.intro (polynomials.neg m)
        (l.trans (l.neg_congr hm) (l.symm (l.mul_neg e m))))
    have coprime : polynomials.Comaximal e a := Comaximal.of_divides l
      (Comaximal.congr l (l.refl e) cancel (Comaximal.add_right l apart negated))
      (Divides.refl l e) (Divides.mul_left l v a)
    (avoidsZero_of_comaximal coprime h.isDyadic).elim (fun k g => g.elim
      (fun away => Or.inl (
        have root : IsRoot d x := hq.of_mul_of_avoidsZero he away
        (isRoot_gcd_iff.mp root).right))
      (fun away => Or.inr (Exists.intro k away))))

/-- **Roots of a product.** A sequence is a real root of a product of two polynomials with rational
coefficients exactly when it is a real root of one of the factors. -/
theorem isRoot_mul_iff {a b : List FiniteRatio} {x : Nat → RatioInterval} :
    Iff (IsRoot (polynomials.mul a b) x) (Or (IsRoot a x) (IsRoot b x)) :=
  let l := polynomialsLaws
  Iff.intro
    (fun h =>
      have zeros : ∀ {c}, Same ratios c List.nil → IsRoot c x := fun z =>
        h.of_divides (Divides.congr l (l.refl _)
          (l.trans (CoeffList.C_zero ratiosLaws) (l.symm z)) (Divides.zero l (polynomials.mul a b)))
      (CoeffList.zero_or_size_pos ratiosLaws fieldTest (polynomials.mul a b)).elim
        (fun z => (FieldPolynomial.noZeroDivisors fieldTest rationalFieldLaws z).elim
          (fun z => Or.inl (zeros z)) (fun z => Or.inr (zeros z)))
        (fun n => (h.isRoot_or_avoidsZero
            (CoeffList.ne_zero_of_size_pos ratiosLaws fieldTest n) b).elim Or.inr
          (fun g => g.elim (fun _ away =>
            Or.inl (h.of_mul_of_avoidsZero (l.refl (polynomials.mul a b)) away)))))
    (fun h => h.elim (fun h => h.of_divides (Divides.mul_right l a b))
      (fun h => h.of_divides (Divides.mul_left l a b)))

/-! ### Signs at the ends of a computed interval -/

private theorem signs {f g h : FiniteRatio → FiniteRatio} {I : RatioInterval}
    (e : ∀ y, Equivalent (h y) ((f y).mul (g y))) (c : StrictSignChange h I) :
    Or (StrictSignChange f I) (StrictSignChange g I) :=
  have nonzero : ∀ {y : FiniteRatio}, Not (Equivalent (h y) zero) →
      And (Or (Lt zero (f y)) (Lt (f y) zero)) (Or (Lt zero (g y)) (Lt (g y) zero)) := fun {y} n =>
    have cases : ∀ {u : FiniteRatio}, Not (Equivalent u zero) → Or (Lt zero u) (Lt u zero) :=
      fun {u} n => (FiniteRatio.lt_or_le zero u).elim Or.inl (fun l => Or.inr (And.intro l n))
    And.intro
      (cases (fun z => n (equivalent_trans (e y) (equivalent_trans
        (FiniteRatio.mul_congr z (equivalent_refl _))
        (equivalent_trans (FiniteRatio.mul_comm _ _) (rationalRingLaws.mul_zero _))))))
      (cases (fun z => n (equivalent_trans (e y) (equivalent_trans
        (FiniteRatio.mul_congr (equivalent_refl _) z) (rationalRingLaws.mul_zero _)))))
  have product : ∀ {y : FiniteRatio}, And (Or (Lt zero (f y)) (Lt (f y) zero))
      (Or (Lt zero (g y)) (Lt (g y) zero)) → Or
        (Or (And (And (Lt zero (f y)) (Lt zero (g y))) (Not (Lt (h y) zero)))
          (And (And (Lt (f y) zero) (Lt (g y) zero)) (Not (Lt (h y) zero))))
        (Or (And (And (Lt zero (f y)) (Lt (g y) zero)) (Not (Lt zero (h y))))
          (And (And (Lt (f y) zero) (Lt zero (g y))) (Not (Lt zero (h y))))) := fun {y} n =>
    have up : Le zero ((f y).mul (g y)) → Not (Lt (h y) zero) := fun p l =>
      lt_iff_not_le.mp l (FiniteRatio.le_congr (equivalent_refl _) (equivalent_symm (e y)) p)
    have down : Le ((f y).mul (g y)) zero → Not (Lt zero (h y)) := fun p l =>
      lt_iff_not_le.mp l (FiniteRatio.le_congr (equivalent_symm (e y)) (equivalent_refl _) p)
    have cross : ∀ {u v : FiniteRatio}, Lt zero u → Lt v zero → Le (u.mul v) zero :=
      fun {u _} p n => FiniteRatio.le_congr (equivalent_refl _) (rationalRingLaws.mul_zero u)
        (FiniteRatio.mul_le_mul_of_nonneg_left p.left n.left)
    n.left.elim
      (fun p => n.right.elim
        (fun q => Or.inl (Or.inl (And.intro (And.intro p q) (up (FiniteRatio.mul_pos p q).left))))
        (fun q => Or.inr (Or.inl (And.intro (And.intro p q) (down (cross p q))))))
      (fun p => n.right.elim
        (fun q => Or.inr (Or.inr (And.intro (And.intro p q) (down (FiniteRatio.le_congr
          (FiniteRatio.mul_comm _ _) (equivalent_refl _) (cross q p))))))
        (fun q => Or.inl (Or.inr (And.intro (And.intro p q) (up (FiniteRatio.le_congr
          (rationalRingLaws.mul_zero (f y)) (equivalent_refl _)
          (FiniteRatio.mul_le_mul_of_nonpos_left p.left q.left)))))))
  have ne_of_neg : ∀ {u : FiniteRatio}, Lt u zero → Not (Equivalent u zero) := fun l => l.right
  c.elim
    (fun c => (product (nonzero (ne_of_neg c.left))).elim
      (fun l => l.elim (fun l => False.elim (l.right c.left))
        (fun l => False.elim (l.right c.left)))
      (fun l => (product (nonzero (FiniteRatio.ne_zero_of_pos c.right))).elim
        (fun u => l.elim
          (fun l => u.elim (fun u => Or.inr (Or.inl (And.intro l.left.right u.left.right)))
            (fun u => Or.inl (Or.inr (And.intro l.left.left u.left.left))))
          (fun l => u.elim (fun u => Or.inl (Or.inl (And.intro l.left.left u.left.left)))
            (fun u => Or.inr (Or.inr (And.intro l.left.right u.left.right)))))
        (fun u => u.elim (fun u => False.elim (u.right c.right))
          (fun u => False.elim (u.right c.right)))))
    (fun c => (product (nonzero (FiniteRatio.ne_zero_of_pos c.left))).elim
      (fun l => (product (nonzero (ne_of_neg c.right))).elim
        (fun u => u.elim (fun u => False.elim (u.right c.right))
          (fun u => False.elim (u.right c.right)))
        (fun u => l.elim
          (fun l => u.elim (fun u => Or.inr (Or.inr (And.intro l.left.right u.left.right)))
            (fun u => Or.inl (Or.inr (And.intro l.left.left u.left.left))))
          (fun l => u.elim (fun u => Or.inl (Or.inl (And.intro l.left.left u.left.left)))
            (fun u => Or.inr (Or.inl (And.intro l.left.right u.left.right))))))
      (fun l => l.elim (fun l => False.elim (l.right c.left))
        (fun l => False.elim (l.right c.left))))

/-- A divisor `d` of `q` vanishes at the root of a computed interval of `q` exactly when it changes
sign strictly between the endpoints of the interval. -/
theorem isRoot_rootIn_iff_of_divides {q d : List FiniteRatio} (s : Separation q)
    (hd : polynomials.Divides d q) {I : RatioInterval} (m : List.Mem I (isolate q s)) :
    Iff (IsRoot d (rootIn q I)) (StrictSignChange (value d) I) :=
  let l := polynomialsLaws
  have root := isolate_root_unique s m
  have change := (isolate_change s m).right
  have located : ∀ {c}, polynomials.Divides c q → StrictSignChange (value c) I →
      IsRoot c (rootIn q I) := fun {c} hc g =>
    have r := isRoot_rootIn change.left.left g
    r.congr root.left.left.isDyadic (root.right _ (r.of_divides hc) (fun k =>
      have i := rootIn_inside c change.left.left k
      have o := r.isDyadic.ordered k
      And.intro (FiniteRatio.le_trans o i.right) (FiniteRatio.le_trans i.left o)))
  Iff.intro
    (fun h => hd.elim (fun e he =>
      have apart : polynomials.Comaximal d e :=
        FieldPolynomial.Separable.comaximal rationalFieldLaws
          (Exists.intro s.left (Exists.intro s.right s.identity)) he
      (signs (fun y => equivalent_trans (value_same he y) (value_mul d e y)) change.right).elim
        (fun g => g) (fun g => False.elim (h.not_of_comaximal apart
          (located (Divides.congr l (l.refl e) (l.symm he) (Divides.mul_left l d e)) g)))))
    (located hd)

/-- **The decision at a computed root.** A polynomial `a` vanishes at the root of a computed
interval of `q` exactly when the greatest common divisor of `q` and `a` changes sign strictly
between the two rational endpoints of the interval. -/
theorem isRoot_rootIn_iff {q : List FiniteRatio} (s : Separation q) (a : List FiniteRatio)
    {I : RatioInterval} (m : List.Mem I (isolate q s)) :
    Iff (IsRoot a (rootIn q I)) (StrictSignChange (value (gcd q a)) I) :=
  have l := polynomialsLaws
  have common := ((gcd_spec q a).right.left (gcd q a)).mp (Divides.refl l (gcd q a))
  have test := isRoot_rootIn_iff_of_divides s common.left m
  Iff.intro (fun h => test.mp (isRoot_gcd_iff.mpr
      (And.intro (isolate_root_unique s m).left.left h)))
    (fun h => (isRoot_gcd_iff.mp (test.mpr h)).right)

end Omega.RatioPolynomial
