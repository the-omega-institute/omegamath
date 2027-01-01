/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Arithmetic.RootIsolation.Count
public import OmegaMath.Arithmetic.RootIsolation.SeparablePart

/-!
Omega original.

A polynomial of degree at most `n` with rational coefficients cannot be positive, negative, positive
and so on at `n + 2` rational points in increasing order: between two neighbouring points the
derivative takes the sign of the change, so the derivative would alternate at `n + 1` points. Hence
the number of different real roots is at most the degree.
-/

noncomputable section

@[expose] public section

namespace Omega.RatioPolynomial

open CoeffList (Same coeff)
open FiniteRatio (Le Lt Equivalent zero)
open FiniteRatio (equivalent_refl equivalent_symm equivalent_trans lt_iff_not_le)

/-- The value of the negative of a polynomial is the negative of its value. -/
theorem value_neg (p : List FiniteRatio) (y : FiniteRatio) :
    Equivalent (value (polynomials.neg p) y) (value p y).neg :=
  CoeffList.aeval_neg rationalRingLaws rationalRingLaws (ratios.isHom_id ratiosLaws) p y

/-- The derivative of the negative is the negative of the derivative. -/
theorem derivative_neg (p : List FiniteRatio) :
    Same ratios (derivative (polynomials.neg p)) (polynomials.neg (derivative p)) :=
  let l := polynomialsLaws
  l.eq_neg_of_add_eq_zero (l.trans
    (l.symm (CoeffList.derivative_add ratiosLaws p (polynomials.neg p)))
    (l.trans (CoeffList.derivative_congr ratiosLaws (l.add_neg p))
      (l.trans (CoeffList.derivative_C ratiosLaws zero)
        (l.symm (CoeffList.C_zero ratiosLaws)))))

private theorem neg_neg (p : List FiniteRatio) :
    Same ratios (polynomials.neg (polynomials.neg p)) p :=
  let l := polynomialsLaws
  l.symm (l.eq_neg_of_add_eq_zero (l.trans (l.add_comm _ _) (l.add_neg p)))

private theorem neg_pos {p : List FiniteRatio} {y : FiniteRatio} (h : Lt (value p y) zero) :
    Lt zero (value (polynomials.neg p) y) :=
  FiniteRatio.lt_congr (equivalent_refl _) (equivalent_symm (value_neg p y))
    (FiniteRatio.neg_pos_of_neg h)

private theorem neg_of_pos {p : List FiniteRatio} {y : FiniteRatio}
    (h : Lt zero (value (polynomials.neg p) y)) : Lt (value p y) zero :=
  FiniteRatio.neg_of_neg_pos (FiniteRatio.lt_congr (equivalent_refl _) (value_neg p y) h)

/-- Where a polynomial passes from a positive to a negative value, the negative of its derivative
cannot fail to be positive at every rational point in between. -/
private theorem falling {p : List FiniteRatio} {a b : FiniteRatio} (l : Lt a b)
    (ha : Lt zero (value p a)) (hb : Lt zero (value (polynomials.neg p) b)) :
    Not (∀ y, Le a y → Le y b → Not (Lt zero (value (derivative (polynomials.neg p)) y))) :=
  fun no => lt_iff_not_le.mp ha (FiniteRatio.le_trans
    (value_le_value p l.left (fun y hy hy' => FiniteRatio.le_stable (fun n =>
      no y hy hy' (FiniteRatio.lt_congr (equivalent_refl _)
        (equivalent_symm (value_same (derivative_neg p) y))
        (neg_pos (lt_iff_not_le.mpr n)))))) (neg_of_pos hb).left)

/-! ### Alternating signs -/

/-- There are rational points `a < a₁ < ... < aₙ` at which `p` is positive, negative, positive and
so on. -/
def Alternates (p : List FiniteRatio) (n : Nat) (a : FiniteRatio) : Prop :=
  Nat.rec (motive := fun _ => List FiniteRatio → FiniteRatio → Prop)
    (fun p a => Lt zero (value p a))
    (fun _ later p a => And (Lt zero (value p a))
      (Exists (fun b => And (Lt a b) (later (polynomials.neg p) b)))) n p a

private theorem Alternates.pos {p : List FiniteRatio} (n : Nat) {a : FiniteRatio} :
    Alternates p n a → Lt zero (value p a) :=
  Nat.casesOn (motive := fun n => Alternates p n a → Lt zero (value p a)) n (fun h => h)
    (fun _ h => h.left)

private theorem Alternates.congr (n : Nat) : ∀ {p q : List FiniteRatio} {a : FiniteRatio},
    Same ratios p q → Alternates p n a → Alternates q n a :=
  have first : ∀ {p q : List FiniteRatio} {a : FiniteRatio}, Same ratios p q →
      Lt zero (value p a) → Lt zero (value q a) := fun e h =>
    FiniteRatio.lt_congr (equivalent_refl _) (value_same e _) h
  Nat.rec (motive := fun n => ∀ {p q : List FiniteRatio} {a : FiniteRatio},
      Same ratios p q → Alternates p n a → Alternates q n a)
    (fun e h => first e h)
    (fun _ ih _ _ _ e h => And.intro (first e h.left) (h.right.elim (fun b hb =>
      Exists.intro b (And.intro hb.left (ih (polynomialsLaws.neg_congr e) hb.right))))) n

private theorem Alternates.step (n : Nat) : ∀ {p : List FiniteRatio} {a : FiniteRatio},
    Alternates p n.succ a → Not (Not (Exists (fun y => And (Le a y)
      (Alternates (derivative (polynomials.neg p)) n y)))) :=
  Nat.rec (motive := fun n => ∀ {p : List FiniteRatio} {a : FiniteRatio},
      Alternates p n.succ a → Not (Not (Exists (fun y => And (Le a y)
        (Alternates (derivative (polynomials.neg p)) n y)))))
    (fun h no => h.right.elim (fun _ hb => falling hb.left h.left hb.right (fun y hy _ hp =>
      no (Exists.intro y (And.intro hy hp)))))
    (fun n ih {p _} h no => h.right.elim (fun _ hb => ih hb.right (fun g => g.elim (fun z hz =>
      falling hb.left h.left hb.right.left (fun y hy hy' hp =>
        have next : Alternates (polynomials.neg (derivative (polynomials.neg p))) n z :=
          hz.right.congr n (derivative_neg (polynomials.neg p))
        have order : Lt y z := (FiniteRatio.equivalent_or_lt_of_le
            (FiniteRatio.le_trans hy' hz.left)).elim
          (fun e => False.elim (lt_iff_not_le.mp (neg_of_pos (next.pos n))
            (FiniteRatio.le_congr (equivalent_refl _) (value_congr _ e) hp.left)))
          (fun l => l)
        no (Exists.intro y (And.intro hy (And.intro hp
          (Exists.intro z (And.intro order next)))))))))) n

/-- **Few alternations.** If all coefficients of `p` from the one of `x ^ n` on are zero, then `p`
is not positive, negative, positive and so on at `n + 1` rational points in increasing order. -/
theorem not_alternates (n : Nat) : ∀ {p : List FiniteRatio} {a : FiniteRatio},
    (∀ k, Nat.le n k → Equivalent (coeff ratios p k) zero) → Not (Alternates p n a) :=
  Nat.rec (motive := fun n => ∀ {p : List FiniteRatio} {a : FiniteRatio},
      (∀ k, Nat.le n k → Equivalent (coeff ratios p k) zero) → Not (Alternates p n a))
    (fun {_ a} z h => FiniteRatio.ne_zero_of_pos h
      (value_same (q := List.nil) (fun k => z k (Nat.zero_le k)) a))
    (fun n ih {p _} z h => h.step n (fun g => g.elim (fun _ hy =>
      ih (fun k hk => equivalent_trans
        (CoeffList.coeff_derivative ratiosLaws (polynomials.neg p) k)
        (ratiosLaws.nsmul_zero k.succ (equivalent_trans
          (CoeffList.coeff_neg rationalRingLaws p k.succ)
          (equivalent_trans (FiniteRatio.neg_congr (z k.succ (Nat.succ_le_succ hk)))
            FiniteRatio.neg_zero)))) hy.right))) n

/-! ### Lists of sign changes -/

private theorem StrictSignChange.swap {p : List FiniteRatio} {I : RatioInterval}
    (h : StrictSignChange (value p) I) : StrictSignChange (value (polynomials.neg p)) I :=
  have neg : ∀ {y}, Lt zero (value p y) → Lt (value (polynomials.neg p) y) zero := fun {y} g =>
    neg_of_pos (FiniteRatio.lt_congr (equivalent_refl _)
      (equivalent_symm (value_same (neg_neg p) y)) g)
  h.elim (fun g => Or.inr (And.intro (neg_pos g.left) (neg g.right)))
    (fun g => Or.inl (And.intro (neg g.left) (neg_pos g.right)))

private theorem alternates_tail (L : List RatioInterval) : ∀ {p : List FiniteRatio}
    {c : FiniteRatio}, (∀ I, List.Mem I L → And (RatioInterval.Ordered I)
      (And (Lt c I.lower) (StrictSignChange (value p) I))) → Ascending L → Lt zero (value p c) →
      Alternates p L.length c :=
  List.rec (motive := fun L => ∀ {p : List FiniteRatio} {c : FiniteRatio},
      (∀ I, List.Mem I L → And (RatioInterval.Ordered I)
        (And (Lt c I.lower) (StrictSignChange (value p) I))) → Ascending L →
        Lt zero (value p c) → Alternates p L.length c)
    (fun _ _ h => h)
    (fun I L ih {p c} h o hc =>
      have i := h I (List.Mem.head L)
      have first := List.pairwise_cons.mp o
      have next : ∀ {b}, Lt c b → Le b I.upper → Lt zero (value (polynomials.neg p) b) →
          Alternates p L.length.succ c := fun {b} l u hb =>
        And.intro hc (Exists.intro b (And.intro l (ih (fun J m =>
          have j := h J (List.Mem.tail I m)
          And.intro j.left (And.intro (FiniteRatio.lt_of_le_of_lt u (first.left J m))
            j.right.right.swap)) first.right hb)))
      i.right.right.elim
        (fun g => next i.right.left i.left (neg_pos g.left))
        (fun g => next (FiniteRatio.lt_of_lt_of_le i.right.left i.left)
          (FiniteRatio.le_refl _) (neg_pos g.right))) L

/-- A polynomial that changes sign strictly across each interval of a list in increasing order has
more coefficients than the list has members, counting up to the last nonzero coefficient: the length
of the list is at most the degree. -/
theorem length_lt_size {p : List FiniteRatio} (hp : Not (Same ratios p List.nil))
    {L : List RatioInterval} (h : ∀ I, List.Mem I L → And (RatioInterval.Ordered I)
      (StrictSignChange (value p) I)) (o : Ascending L) : Nat.lt L.length (size p) :=
  (Nat.lt_or_ge L.length (size p)).elim (fun l => l) (fun few => False.elim (
    List.casesOn (motive := fun L => (∀ I, List.Mem I L → And (RatioInterval.Ordered I)
        (StrictSignChange (value p) I)) → Ascending L → Nat.le (size p) L.length → False) L
      (fun _ _ few => Nat.not_succ_le_zero _
        (Nat.le_trans (CoeffList.size_pos ratiosLaws fieldTest hp) few))
      (fun I L h o few =>
        have i := h I (List.Mem.head L)
        have first := List.pairwise_cons.mp o
        have tail : ∀ {g : List FiniteRatio}, (∀ J, List.Mem J L →
            StrictSignChange (value (polynomials.neg g)) J) → Lt zero (value g I.lower) →
            Lt zero (value (polynomials.neg g) I.upper) → Lt I.lower I.upper →
            Alternates g L.length.succ I.lower := fun change low high l =>
          And.intro low (Exists.intro I.upper (And.intro l (alternates_tail L (fun J m =>
            And.intro (h J (List.Mem.tail I m)).left
              (And.intro (first.left J m) (change J m))) first.right high)))
        have strict : Lt I.lower I.upper := (FiniteRatio.equivalent_or_lt_of_le i.left).elim
          (fun e => False.elim (
            have v := value_congr p e
            i.right.elim
              (fun g => lt_iff_not_le.mp g.right
                (FiniteRatio.le_congr v (equivalent_refl _) g.left.left))
              (fun g => lt_iff_not_le.mp g.left
                (FiniteRatio.le_congr (equivalent_symm v) (equivalent_refl _) g.right.left))))
          (fun l => l)
        have zeros : ∀ k, Nat.le L.length.succ k → Equivalent (coeff ratios p k) zero :=
          (CoeffList.size_le_iff ratiosLaws fieldTest).mp few
        i.right.elim
          (fun g => not_alternates L.length.succ
            (fun k hk => equivalent_trans (CoeffList.coeff_neg rationalRingLaws p k)
              (equivalent_trans (FiniteRatio.neg_congr (zeros k hk)) FiniteRatio.neg_zero))
            (tail (g := polynomials.neg p)
              (fun J m => (h J (List.Mem.tail I m)).right.swap.swap) (neg_pos g.left)
              (FiniteRatio.lt_congr (equivalent_refl _)
                (equivalent_symm (value_same (neg_neg p) I.upper)) g.right) strict))
          (fun g => not_alternates L.length.succ zeros
            (tail (fun J m => (h J (List.Mem.tail I m)).right.swap) g.left
              (neg_pos g.right) strict))) h o few))

/-- **At most as many roots as the degree.** The number of computed intervals, that is, the number
of different real roots of `q`, is less than the number of coefficients of `q` up to the last
nonzero one. -/
theorem length_isolate_lt_size (q : List FiniteRatio) (s : Separation q) :
    Nat.lt (isolate q s).length (size q) :=
  length_lt_size s.ne_zero
    (fun _ m =>
      have h := (isolate_change s m).right
      And.intro h.left.left h.right) (isolate_ascending q s)

end Omega.RatioPolynomial
