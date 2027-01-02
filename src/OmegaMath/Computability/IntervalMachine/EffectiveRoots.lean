/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.IntervalMachine.Effective
public import OmegaMath.Computability.IntervalMachine.Quadratic
public import OmegaMath.Computability.IntervalMachine.Roots
public import OmegaMath.Computability.Recursive.List
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticRoots

/-!
Omega original.

The evaluation machine and the root machine of a polynomial with rational coefficients are
effective. The value, the interval value by Horner's rule, the slope bound and the bisection are
primitive recursive on codes as functions of the list of coefficients and of the argument, so one
program serves all polynomials and all starting intervals. The machines of the fractions of
`(a + b√D)^(k+1)` are effective as well.
-/

noncomputable section

@[expose] public section

namespace Omega.IntervalMachine

open Omega FiniteRatio Omega.Computability
open Coding (nat ratio interval)
open Omega.RatioPolynomial (value horner slopeBound)
open Omega.RatioInterval (SignChange Rises halve)
open Omega.RatioInterval.Sequence (bisect sample shift const)

section

variable {C : (Nat → Nat) → Prop} (h : RecursionClosed C)
variable {X : Type u} {c : Coding X}
include h

/-! ### Polynomials on codes -/

section

variable {p : X → List FiniteRatio} (hp : Computable C c ratio.list p)
include hp

/-- The value of a computable polynomial at a computable ratio is computable. -/
theorem computable_value {x : X → FiniteRatio} (hx : Computable C c ratio x) :
    Computable C c ratio (fun z => value (p z) (x z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod ratio)))
  (h.listRec (s := fun q => q.snd.fst.add ((x q.fst).mul q.snd.snd.snd))
    (h.constant c ratio FiniteRatio.zero)
    (h.ratioAdd (h.fst (h.snd i)) (h.ratioMul (h.compose hx (h.fst i))
      (h.snd (h.snd (h.snd i))))) hp).congr (fun _ => rfl)

/-- The interval value of a computable polynomial at a computable interval is computable. -/
theorem computable_horner {I : X → RatioInterval} (hI : Computable C c interval I) :
    Computable C c interval (fun z => horner (p z) (I z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod interval)))
  h.listRec (s := fun q =>
      (RatioInterval.point q.snd.fst).add ((I q.fst).mul q.snd.snd.snd))
    (h.constant c interval (RatioInterval.point FiniteRatio.zero))
    (h.intervalAdd (h.point (h.fst (h.snd i))) (h.intervalMul (h.compose hI (h.fst i))
      (h.snd (h.snd (h.snd i))))) hp

/-- The slope bound of a computable polynomial on a computable interval is computable. -/
theorem computable_slopeBound {K : X → RatioInterval} (hK : Computable C c interval K) :
    Computable C c ratio (fun z => slopeBound (p z) (K z)) :=
  have i := h.identity (c.prod (ratio.prod (ratio.list.prod ratio)))
  have k := h.compose hK (h.fst i)
  h.listRec (s := fun q => ((K q.fst).magnitude.mul q.snd.snd.snd).add
      (horner q.snd.snd.fst (K q.fst)).magnitude)
    (h.constant c ratio FiniteRatio.zero)
    (h.ratioAdd (h.ratioMul (h.magnitude k) (h.snd (h.snd (h.snd i))))
      (h.magnitude (computable_horner h (h.fst (h.snd (h.snd i))) k))) hp

end

/-! ### Bisection on codes -/

/-- The midpoint of a computable interval is computable. -/
theorem computable_midpoint {I : X → RatioInterval} (hI : Computable C c interval I) :
    Computable C c ratio (fun z => (I z).midpoint) :=
  h.ratioHalf (h.ratioAdd (h.lower hI) (h.upper hI))

/-- The lower half of a computable interval is computable. -/
theorem computable_lowerHalf {I : X → RatioInterval} (hI : Computable C c interval I) :
    Computable C c interval (fun z => (I z).lowerHalf) :=
  h.intervalMk (h.lower hI) (computable_midpoint h hI)

/-- The upper half of a computable interval is computable. -/
theorem computable_upperHalf {I : X → RatioInterval} (hI : Computable C c interval I) :
    Computable C c interval (fun z => (I z).upperHalf) :=
  h.intervalMk (computable_midpoint h hI) (h.upper hI)

/-- The half chosen by the sign of a computable function at the midpoint is computable. The
function may depend on the argument. -/
theorem computable_halve {f : X → FiniteRatio → FiniteRatio}
    (hf : Computable C (c.prod ratio) ratio (fun q => f q.fst q.snd)) {I : X → RatioInterval}
    (hI : Computable C c interval I) : Computable C c interval (fun z => halve (f z) (I z)) :=
  h.bySign (computable_lowerHalf h hI) (computable_upperHalf h hI)
    (h.num (h.compose hf (h.prodMk (h.identity c) (computable_midpoint h hI))))

/-- The intervals of the bisection for a computable function are computable, also as a function of
the starting interval and of the number of steps. -/
theorem computable_bisect {f : X → FiniteRatio → FiniteRatio}
    (hf : Computable C (c.prod ratio) ratio (fun q => f q.fst q.snd)) {I : X → RatioInterval}
    (hI : Computable C c interval I) {n : X → Nat} (hn : Computable C c nat n) :
    Computable C c interval (fun z => bisect (f z) (I z) (n z)) :=
  have i := h.identity (c.prod (nat.prod interval))
  have j := h.identity ((c.prod (nat.prod interval)).prod ratio)
  h.natRec (s := fun q => halve (f q.fst) q.snd.snd) hI
    (computable_halve h (f := fun q => f q.fst)
      (h.compose hf (h.prodMk (h.fst (h.fst j)) (h.snd j))) (h.snd (h.snd i))) hn

/-- The choice between a computable function and its negative by the values at the two endpoints is
computable. -/
theorem computable_orient {f : X → FiniteRatio → FiniteRatio}
    (hf : Computable C (c.prod ratio) ratio (fun q => f q.fst q.snd)) {I : X → RatioInterval}
    (hI : Computable C c interval I) {x : X → FiniteRatio} (hx : Computable C c ratio x) :
    Computable C c ratio (fun z => orient (f z) (I z) (x z)) :=
  have at_ : ∀ {y : X → FiniteRatio}, Computable C c ratio y →
      Computable C c ratio (fun z => f z (y z)) :=
    fun hy => h.compose hf (h.prodMk (h.identity c) hy)
  h.bySign (at_ hx) (h.ratioNeg (at_ hx))
    (h.num (h.ratioSub (at_ (h.upper hI)) (at_ (h.lower hI))))

/-! ### Effective machines -/

/-- The bisection machine of a computable function is effective, from every starting interval. -/
theorem effective_bisection {f : FiniteRatio → FiniteRatio} (hf : Computable C ratio ratio f)
    (I : RatioInterval) : (bisection f I).Effective C interval :=
  have i := h.identity interval
  Exists.intro interval (h.prodMk i (h.some (computable_halve h (f := fun _ => f)
    (h.compose hf (h.snd (h.identity (interval.prod ratio)))) i)))

/-- **Bisection.** From an ordered interval, the late bisection machine of a computable function is
an effective interval machine. -/
theorem isEffective_bisectionRoot {f : FiniteRatio → FiniteRatio}
    (hf : Computable C ratio ratio f) {I : RatioInterval} (o : RatioInterval.Ordered I) :
    IsEffective C (bisectionRoot f I) :=
  And.intro (Machine.effective_skip (effective_bisection h hf I) _) (isDyadic_bisectionRoot f o)

/-- **Values of polynomials.** The value of a polynomial with rational coefficients at an effective
interval machine is an effective interval machine. -/
theorem isEffective_polynomial {S : Type u} (p : List FiniteRatio) {M : Machine RatioInterval S}
    (hM : IsEffective C M) : IsEffective C (polynomial p M) :=
  And.intro (Machine.effective_post h
      (computable_horner h (h.constant interval ratio.list p) (h.identity interval))
      (Machine.effective_skip hM.left _))
    (isDyadic_polynomial p hM.right)

/-- **Roots of polynomials.** The root machine of a polynomial with rational coefficients and an
ordered starting interval is an effective interval machine, also when the polynomial does not change
sign across the interval; `exists_effective_root` gives the zero when it does. -/
theorem isEffective_root (p : List FiniteRatio) {I : RatioInterval}
    (o : RatioInterval.Ordered I) : IsEffective C (root p I) :=
  isEffective_bisectionRoot h (computable_orient h (c := ratio) (f := fun _ => value p)
    (computable_value h (h.constant (ratio.prod ratio) ratio.list p)
      (h.snd (h.identity (ratio.prod ratio))))
    (h.constant ratio interval I) (h.identity ratio)) o

/-- **Zeros of polynomials are effective.** If a polynomial with rational coefficients changes sign
across an ordered interval `I`, there is an effective interval machine whose intervals lie in `I`
and at which the value of the polynomial is an effective interval machine that overlaps the constant
zero at every step. -/
theorem exists_effective_root {p : List FiniteRatio} {I : RatioInterval}
    (o : RatioInterval.Ordered I) (change : SignChange (value p) I) :
    Exists (fun M : Machine RatioInterval RatioInterval =>
      And (And (IsEffective C M) (∀ k J, Eq (M.readout k) (Option.some J) →
          And (RatioInterval.Inside J I) (SignChange (value p) J)))
        (And (IsEffective C (polynomial p M))
          (Overlap (polynomial p M) (Machine.ofStream (const FiniteRatio.zero))))) :=
  have r := isEffective_root h p o
  Exists.intro (root p I) (And.intro (And.intro r (root_enclosure o change).right)
    (And.intro (isEffective_polynomial h p r) (polynomial_root o change).right))

/-- **One program for all roots.** The item that the root machine emits at step `k` is computable as
a function of the list of coefficients, the starting interval and `k`. -/
theorem computable_root : Computable C (ratio.list.prod (interval.prod nat)) interval.option
    (fun q => (root q.fst q.snd.fst).readout q.snd.snd) :=
  let c := ratio.list.prod (interval.prod nat)
  have i := h.identity c
  have j := h.identity (c.prod ratio)
  have k := h.identity ((c.prod ratio).prod ratio)
  have start : Computable C c interval (fun q => q.snd.fst) := h.fst (h.snd i)
  have values : Computable C ((c.prod ratio).prod ratio) ratio
      (fun q => value q.fst.fst.fst q.snd) :=
    computable_value h (h.fst (h.fst (h.fst k))) (h.snd k)
  have choice : Computable C (c.prod ratio) ratio
      (fun q => orient (value q.fst.fst) q.fst.snd.fst q.snd) :=
    computable_orient h (f := fun q => value q.fst.fst) values (h.fst (h.snd (h.fst j))) (h.snd j)
  have late : Computable C c nat (fun q => q.snd.fst.width.num.natAbs) :=
    h.natAbs (h.num (h.width start))
  have step : Computable C c nat (fun q => q.snd.snd) := h.snd (h.snd i)
  have level : Computable C c nat (fun q => q.snd.snd.add q.snd.fst.width.num.natAbs) :=
    h.natAdd step late
  have items : Computable C c interval (fun q => bisect (orient (value q.fst) q.snd.fst) q.snd.fst
      (q.snd.snd.add q.snd.fst.width.num.natAbs)) :=
    computable_bisect h (c := c) (f := fun q => orient (value q.fst) q.snd.fst) choice start level
  (h.some items).congr (fun q => (reads_bisectionRoot (orient (value q.fst) q.snd.fst) q.snd.fst
    q.snd.snd).symm)

/-! ### The two zeros of a quadratic polynomial -/

/-- **Quadratic equations.** Let `x² - t x + d` have rational coefficients and nonnegative
discriminant. Bisection from two explicit starting intervals gives two effective interval machines
at which the polynomial overlaps zero at every step; their sum overlaps the constant `t`, and their
product, for all exponents, the constant `d`. -/
theorem quadratic_zeros {t d : FiniteRatio}
    (nonneg : Le FiniteRatio.zero (RatioInterval.Quadratic.discriminant t d)) :
    let p := RatioInterval.Quadratic.monic t d
    let M := bisectionRoot (fun x => (value p x).neg) (RatioInterval.Quadratic.lowerStart t d)
    let N := bisectionRoot (value p) (RatioInterval.Quadratic.upperStart t d)
    And (And (IsEffective C M) (IsEffective C N))
      (And (And (Overlap (polynomial p M) (Machine.ofStream (const FiniteRatio.zero)))
          (Overlap (polynomial p N) (Machine.ofStream (const FiniteRatio.zero))))
        (And (Overlap (add M N) (Machine.ofStream (const t)))
          (∀ m n, Overlap (mul m n M N) (Machine.ofStream (const d))))) :=
  let p := RatioInterval.Quadratic.monic t d
  have start := RatioInterval.Quadratic.pair_start nonneg
  have at_ : Computable C ratio ratio (value p) :=
    computable_value h (h.constant ratio ratio.list p) (h.identity ratio)
  have rM := reads_bisectionRoot (fun x => (value p x).neg)
    (RatioInterval.Quadratic.lowerStart t d)
  have rN := reads_bisectionRoot (value p) (RatioInterval.Quadratic.upperStart t d)
  have pairs := RatioInterval.Quadratic.pair_roots nonneg
  And.intro (And.intro (isEffective_bisectionRoot h (h.ratioNeg at_) start.orderedLower)
      (isEffective_bisectionRoot h at_ start.orderedUpper))
    (And.intro
      (And.intro
        (overlap_polynomial_zero rM (fun k =>
          RatioInterval.signChange_of_neg (pairs (shift _ k) Nat.zero).falls))
        (overlap_polynomial_zero rN (fun k => Or.inl (pairs Nat.zero (shift _ k)).rises)))
      (And.intro
        ((overlap_iff_of_reads (reads_add rM rN) (Machine.reads_ofStream _)).mpr
          (fun k => (pairs (shift _ k.succ) (shift _ k.succ)).overlap_add))
        (fun m n => (overlap_iff_of_reads (reads_mul m n rM rN) (Machine.reads_ofStream _)).mpr
          (fun k => (pairs (shift _ (k.add n.succ)) (shift _ (k.add m.succ))).overlap_mul))))

/-! ### Square roots by fractions -/

/-- The code of a fraction is the number of the pair of its numerator and its denominator. -/
def fraction : Coding Arithmetic.ContinuedFraction.Convergent :=
  (nat.prod nat).retract (fun x => Prod.mk x.numerator x.denominator)
    (fun p => ⟨p.fst, p.snd⟩) (fun _ => rfl)

/-- The machine of the fractions of `(a + b√D)^(k+1)` is effective for all parameters and every
start. -/
theorem effective_quadratic (D a b : Nat) (x : Arithmetic.ContinuedFraction.Convergent) :
    (quadratic D a b x).Effective C interval :=
  have i := Computable.describe (h.identity fraction)
  have times : ∀ (n : Nat) {f : Arithmetic.ContinuedFraction.Convergent → Nat},
      Computable C fraction nat f → Computable C fraction nat (fun y => n.mul (f y)) :=
    fun n _ hf => h.natMul (h.constant fraction nat n) hf
  have num := h.natAdd (times a (h.fst i)) (times (D.mul b) (h.snd i))
  have den := h.natAdd (times b (h.fst i)) (times a (h.snd i))
  have now := h.natDiv (h.fst i) (h.snd i)
  have next := h.natDiv num den
  Exists.intro fraction (h.prodMk (h.intervalMk (h.ratioMin now next) (h.ratioMax now next))
    (h.some (Computable.build (h.prodMk num den))))

/-- For `D ≥ 2`, `a > 0` and `c = D b² - a² > 0`, the machine of the fractions of `(a + b√D)^(k+1)`
is an effective interval machine exactly when `c ≤ 2ab`. -/
theorem isEffective_quadratic_iff {D a b c : Nat} (e : Eq ((a.mul a).add c) (D.mul (b.mul b)))
    (ha : Nat.lt Nat.zero a) (hc : Nat.lt Nat.zero c) (hD : Nat.le Nat.one.succ D) :
    Iff (IsEffective C (quadratic D a b ⟨a, b⟩)) (Nat.le c ((a.add a).mul b)) :=
  Iff.intro (fun m => (isDyadic_quadratic_iff e ha hc hD).mp m.right)
    (fun le => And.intro (effective_quadratic h D a b _)
      ((isDyadic_quadratic_iff e ha hc hD).mpr le))

/-- **The Pell machine.** For `q > 0` the machine started in `p / q` is an effective interval
machine exactly when `|p² - 2 q²| ≤ q (p + q)`; the absolute value is written as two
inequalities. -/
theorem isEffective_pell_iff {p q : Nat} (hq : Nat.lt Nat.zero q) :
    Iff (IsEffective C (pell ⟨p, q⟩))
      (And (Nat.le (p.mul p) ((Nat.one.succ.mul (q.mul q)).add (q.mul (p.add q))))
        (Nat.le (Nat.one.succ.mul (q.mul q)) ((p.mul p).add (q.mul (p.add q))))) :=
  Iff.intro (fun m => (isDyadic_pell_iff hq).mp m.right)
    (fun le => And.intro (effective_quadratic h Nat.one.succ Nat.one Nat.one _)
      ((isDyadic_pell_iff hq).mpr le))

end

end Omega.IntervalMachine
