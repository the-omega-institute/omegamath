/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaInit.Data.Int.DivMod.Basic
import OmegaInit.Data.Int.DivMod.Bootstrap
public import OmegaInit.Data.List.Lemmas
public import OmegaMath.Algebra.QuadraticExt.Ring
public import OmegaMath.Arithmetic.ContinuedFraction.MatrixProduct
public import OmegaMath.Arithmetic.ContinuedFraction.Pell
public import OmegaMath.Arithmetic.Euclidean.Reduced

/-!
Omega original.

The continued fraction expansion of a finite signed ratio, its list of convergents computed from
the back by `a + 1/z`, the agreement of that list with the Euler–Wallis recurrence, and bounds for
its length in terms of the reduced denominator.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic.ContinuedFraction

open Omega

/-! ### Lists of convergents -/

/-- The value of an Euler–Wallis pair with a positive denominator: the ratio of its current
numerator and denominator. -/
def convergent (coeffs : List Int) : FiniteRatio :=
  ⟨(continuants coeffs).a, Nat.pred (continuants coeffs).c.natAbs⟩

/-- All convergents of a coefficient list in order, computed by `[a] = a` and
`[a, rest] = a + 1/[rest]`. -/
def convergentList (coeffs : List Int) : List FiniteRatio :=
  List.rec (motive := fun _ => List FiniteRatio) List.nil
    (fun a _ later => List.cons (FiniteRatio.ofInt a)
      (List.map (fun z => (FiniteRatio.ofInt a).add z.inv) later)) coeffs

/-- The nonempty prefixes of a list, from the shortest to the longest. -/
def nonemptyPrefixes {α : Type u} (l : List α) : List (List α) :=
  List.rec (motive := fun _ => List (List α)) List.nil
    (fun a _ later => List.cons (List.cons a List.nil) (List.map (List.cons a) later)) l

/-- Every entry is positive. -/
def AllPositive (coeffs : List Int) : Prop := ∀ a, List.Mem a coeffs → Int.lt Int.zero a

private theorem cons_inj {α : Type u} {a b : α} {l m : List α}
    (h : Eq (List.cons a l) (List.cons b m)) : And (Eq a b) (Eq l m) :=
  And.intro
    (congrArg (fun t => List.rec (motive := fun _ => α) a (fun c _ _ => c) t) h)
    (congrArg (fun t => List.rec (motive := fun _ => List α) l (fun _ r _ => r) t) h)

/-- The convergent list has as many entries as the coefficient list. -/
theorem length_convergentList (coeffs : List Int) :
    Eq (convergentList coeffs).length coeffs.length :=
  List.rec (motive := fun coeffs => Eq (convergentList coeffs).length coeffs.length) rfl
    (fun a rest ih => congrArg Nat.succ
      ((List.length_map (as := convergentList rest)
        (fun z => (FiniteRatio.ofInt a).add z.inv)).trans ih)) coeffs

/-- The list `nonemptyPrefixes l` consists of the nonempty lists that some list completes to
`l`. -/
theorem mem_nonemptyPrefixes_iff {α : Type u} (l : List α) : ∀ p, Iff
    (List.Mem p (nonemptyPrefixes l))
    (And (Not (Eq p List.nil)) (Exists (fun s => Eq (List.append p s) l))) :=
  List.rec (motive := fun l => ∀ p, Iff (List.Mem p (nonemptyPrefixes l))
      (And (Not (Eq p List.nil)) (Exists (fun s => Eq (List.append p s) l))))
    (fun _ => Iff.intro (fun h => False.elim (List.not_mem_nil h))
      (fun h => h.right.elim (fun _ hs => False.elim (h.left (List.append_eq_nil_iff.mp hs).left))))
    (fun a rest ih p => Iff.intro
      (fun h => (List.eq_or_mem_of_mem_cons h).elim
        (fun e => And.intro (fun z => List.cons_ne_nil _ _ (e.symm.trans z))
          (Exists.intro rest (congrArg (fun t => List.append t rest) e)))
        (fun m => (List.mem_map.mp m).elim (fun t ht =>
          ((ih t).mp ht.left).right.elim (fun s hs => And.intro
            (fun z => List.cons_ne_nil _ _ (ht.right.trans z))
            (Exists.intro s ((congrArg (fun t => List.append t s) ht.right.symm).trans
              (congrArg (List.cons a) hs)))))))
      (List.rec (motive := fun p => And (Not (Eq p List.nil))
          (Exists (fun s => Eq (List.append p s) (List.cons a rest))) →
          List.Mem p (nonemptyPrefixes (List.cons a rest)))
        (fun h => False.elim (h.left rfl))
        (fun b t _ h => h.right.elim (fun s hs =>
          have head : Eq b a := (cons_inj hs).left
          have tail : Eq (List.append t s) rest := (cons_inj hs).right
          Eq.subst (motive := fun x => List.Mem (List.cons x t)
              (nonemptyPrefixes (List.cons a rest))) head.symm
            (List.rec (motive := fun t => Eq (List.append t s) rest →
                List.Mem (List.cons a t) (nonemptyPrefixes (List.cons a rest)))
              (fun _ => List.Mem.head _)
              (fun c u _ e => List.Mem.tail _ (List.mem_map.mpr
                (Exists.intro (List.cons c u) (And.intro
                  ((ih (List.cons c u)).mpr (And.intro (List.cons_ne_nil _ _)
                    (Exists.intro s e))) rfl))))
              t tail))) p)) l

private theorem column_step (q : Int) (M : Mat2) (g : Int) :
    And (Eq (((coefficientMatrix q).mul M).a.mul g) ((q.mul (M.a.mul g)).add (M.c.mul g)))
      (Eq (((coefficientMatrix q).mul M).c.mul g) (M.a.mul g)) :=
  And.intro
    ((Int.add_mul (q.mul M.a) (Int.one.mul M.c) g).trans (Eq.map₂ Int.add (Int.mul_assoc q M.a g)
      (congrArg (fun t : Int => t.mul g) (Int.one_mul M.c))))
    (congrArg (fun t : Int => t.mul g) ((Eq.map₂ Int.add (Int.one_mul M.a) (Int.zero_mul M.c)).trans
      (Int.add_zero M.a)))

private theorem positive_eq_succ {a : Int} (h : Int.lt Int.zero a) :
    Exists (fun k : Nat => Eq a (Int.ofNat k.succ)) :=
  (Int.eq_ofNat_of_zero_le (Int.le_of_lt h)).elim (fun n hn =>
    have positive : Nat.lt Nat.zero n :=
      Int.ofNat_lt.mp (Eq.subst (motive := Int.lt Int.zero) hn h)
    Exists.intro (Nat.pred n)
      (hn.trans (congrArg Int.ofNat (Nat.succ_pred_eq_of_pos positive).symm)))

/-- For a nonempty list of positive coefficients, the last numerator and the last denominator of
the Euler–Wallis recurrence are both positive. -/
theorem continuants_positive {coeffs : List Int} (positive : AllPositive coeffs)
    (nonempty : Not (Eq coeffs List.nil)) :
    Exists (fun k : Nat => Exists (fun j : Nat =>
      And (Eq (continuants coeffs).a (Int.ofNat k.succ))
        (Eq (continuants coeffs).c (Int.ofNat j.succ)))) :=
  let Good := fun M : Mat2 => Exists (fun k : Nat => Exists (fun j : Nat =>
      And (Eq M.a (Int.ofNat k.succ)) (Eq M.c (Int.ofNat j.succ))))
  Eq.subst (motive := Good) (continuants_eq_matrixProduct coeffs).symm
    (List.rec (motive := fun coeffs => AllPositive coeffs → Not (Eq coeffs List.nil) →
        Good (matrixProduct coeffs))
      (fun _ h => False.elim (h rfl))
      (fun a rest ih positive _ => (positive_eq_succ (positive a (List.Mem.head rest))).elim
        (fun m hm =>
          (List.rec (motive := fun rest => (AllPositive rest → Not (Eq rest List.nil) →
              Good (matrixProduct rest)) → AllPositive rest →
              Good ((coefficientMatrix a).mul (matrixProduct rest)))
            (fun _ _ => Exists.intro m (Exists.intro Nat.zero (And.intro
              (((Int.add_zero (a.mul Int.one)).trans (Int.mul_one a)).trans hm) rfl)))
            (fun b t _ ih positive => (ih positive (List.cons_ne_nil _ _)).elim
              (fun k hk => hk.elim (fun j hj =>
                let N := matrixProduct (List.cons b t)
                have step := column_step a N Int.one
                have drop := fun z : Int => Int.mul_one z
                Exists.intro ((m.succ.mul k.succ).add j) (Exists.intro k (And.intro
                  ((drop _).symm.trans (step.left.trans ((Eq.map₂ Int.add
                    ((congrArg a.mul (drop N.a)).trans (Eq.map₂ Int.mul hm hj.left))
                    (drop N.c)).trans (congrArg ((Int.ofNat m.succ).mul (Int.ofNat k.succ)).add
                      hj.right))))
                  ((drop _).symm.trans (step.right.trans ((drop N.a).trans hj.left))))))))
            rest) ih (fun b hb => positive b (List.Mem.tail a hb)))) coeffs positive nonempty)

/-- For positive later coefficients the denominator of a convergent is the last denominator of the
Euler–Wallis recurrence, so `convergent` is the ratio of the last continuants. -/
theorem denominator_convergent (a : Int) {rest : List Int} (positive : AllPositive rest) :
    Eq (IntRatio.denominator (convergent (List.cons a rest)).denPred)
      (continuants (List.cons a rest)).c :=
  have known : Exists (fun k : Nat =>
      Eq (continuants (List.cons a rest)).c (Int.ofNat k.succ)) :=
    Eq.subst (motive := fun M : Mat2 => Exists (fun k : Nat => Eq M.c (Int.ofNat k.succ)))
      (continuants_eq_matrixProduct (List.cons a rest)).symm
      ((List.rec (motive := fun rest => AllPositive rest →
          Exists (fun k : Nat => Eq (matrixProduct (List.cons a rest)).c (Int.ofNat k.succ)))
        (fun _ => Exists.intro Nat.zero rfl)
        (fun b t _ positive => (continuants_positive positive (List.cons_ne_nil b t)).elim
          (fun k hk => hk.elim (fun _ hj => Exists.intro k
            ((Int.mul_one _).symm.trans ((column_step a (matrixProduct (List.cons b t))
              Int.one).right.trans ((Int.mul_one _).trans ((congrArg Mat2.a
                (continuants_eq_matrixProduct (List.cons b t))).symm.trans hj.left)))))))
        rest) positive)
  known.elim (fun _ hk =>
    (congrArg (fun z : Int => Int.ofNat (Nat.succ (Nat.pred z.natAbs))) hk).trans hk.symm)

/-- Putting a coefficient `a` in front of a nonempty list of positive coefficients turns the
convergent `z` into `a + 1/z`, with the same numerator and denominator on both sides. -/
theorem convergent_cons (a : Int) {rest : List Int} (positive : AllPositive rest)
    (nonempty : Not (Eq rest List.nil)) :
    Eq ((FiniteRatio.ofInt a).add (convergent rest).inv) (convergent (List.cons a rest)) :=
  (continuants_positive positive nonempty).elim (fun k hk => hk.elim (fun j hj =>
    let N := continuants rest
    have value : Eq (convergent rest) ⟨Int.ofNat k.succ, j⟩ :=
      Eq.map₂ FiniteRatio.mk hj.left (congrArg (fun z : Int => Nat.pred z.natAbs) hj.right)
    have whole : Eq (continuants (List.cons a rest)) ((coefficientMatrix a).mul N) :=
      (continuants_eq_matrixProduct (List.cons a rest)).trans
        (congrArg (coefficientMatrix a).mul (continuants_eq_matrixProduct rest).symm)
    have numerator : Eq (continuants (List.cons a rest)).a
        ((a.mul (Int.ofNat k.succ)).add ((Int.ofNat j.succ).mul Int.one)) :=
      (congrArg Mat2.a whole).trans (Eq.map₂ Int.add (congrArg a.mul hj.left)
        ((congrArg Int.one.mul hj.right).trans (Int.mul_comm Int.one (Int.ofNat j.succ))))
    have bottom : Eq (continuants (List.cons a rest)).c (Int.ofNat k.succ) :=
      (congrArg Mat2.c whole).trans (((Eq.map₂ Int.add (Int.one_mul N.a) (Int.zero_mul N.c)).trans
        (Int.add_zero N.a)).trans hj.left)
    (congrArg (fun z : FiniteRatio => (FiniteRatio.ofInt a).add z.inv) value).trans
      (Eq.map₂ FiniteRatio.mk numerator.symm (((Nat.add_zero (Nat.one.mul k)).trans
        (Nat.one_mul k)).trans (congrArg (fun z : Int => Nat.pred z.natAbs) bottom).symm))))

private theorem convergent_singleton (a : Int) :
    Eq (convergent (List.cons a List.nil)) (FiniteRatio.ofInt a) :=
  Eq.map₂ FiniteRatio.mk ((Int.add_zero (a.mul Int.one)).trans (Int.mul_one a))
    (congrArg (fun t : Int => Nat.pred (t.add Int.one).natAbs) (Int.mul_zero a))

private theorem allPositive_prefix {p s l : List Int} (h : Eq (List.append p s) l)
    (positive : AllPositive l) : AllPositive p := fun a ha =>
  positive a (Eq.subst (motive := List.Mem a) h (List.mem_append.mpr (Or.inl ha)))

/-- **The convergent list is the Euler–Wallis list.** If all coefficients after the first are
positive, then the list computed by `a + 1/z` consists, entry by entry and in order, of the
Euler–Wallis convergents of the nonempty prefixes. -/
theorem convergentList_eq (a : Int) {rest : List Int} (positive : AllPositive rest) :
    Eq (convergentList (List.cons a rest))
      (List.map convergent (nonemptyPrefixes (List.cons a rest))) :=
  have cons_step : ∀ (a : Int) (rest : List Int), AllPositive rest →
      Eq (convergentList rest) (List.map convergent (nonemptyPrefixes rest)) →
      Eq (convergentList (List.cons a rest))
        (List.map convergent (nonemptyPrefixes (List.cons a rest))) :=
    fun a rest positive ih =>
      let next := fun z : FiniteRatio => (FiniteRatio.ofInt a).add z.inv
      have shift : ∀ ps : List (List Int),
          (∀ p, List.Mem p ps → Eq (next (convergent p)) (convergent (List.cons a p))) →
          Eq (List.map next (List.map convergent ps))
            (List.map convergent (List.map (List.cons a) ps)) := fun ps =>
        List.rec (motive := fun ps =>
            (∀ p, List.Mem p ps → Eq (next (convergent p)) (convergent (List.cons a p))) →
            Eq (List.map next (List.map convergent ps))
              (List.map convergent (List.map (List.cons a) ps)))
          (fun _ => rfl) (fun p qs ih h => Eq.map₂ List.cons (h p (List.Mem.head qs))
            (ih (fun q hq => h q (List.Mem.tail p hq)))) ps
      Eq.map₂ List.cons (convergent_singleton a).symm ((congrArg (List.map next) ih).trans
        (shift (nonemptyPrefixes rest) (fun p hp =>
          have info := (mem_nonemptyPrefixes_iff rest p).mp hp
          info.right.elim (fun _ hs =>
            convergent_cons a (allPositive_prefix hs positive) info.left))))
  cons_step a rest positive (List.rec (motive := fun rest => AllPositive rest →
      Eq (convergentList rest) (List.map convergent (nonemptyPrefixes rest))) (fun _ => rfl)
    (fun b t ih positive =>
      have later : AllPositive t := fun c hc => positive c (List.Mem.tail b hc)
      cons_step b t later (ih later)) rest positive)

private theorem denominator_prefix (a : Int) {rest : List Int} (positive : AllPositive rest)
    (p : List Int) (h : And (Not (Eq p List.nil))
      (Exists (fun s => Eq (List.append p s) (List.cons a rest)))) :
    Eq (IntRatio.denominator (convergent p).denPred) (continuants p).c :=
  List.rec (motive := fun p => And (Not (Eq p List.nil))
      (Exists (fun s => Eq (List.append p s) (List.cons a rest))) →
      Eq (IntRatio.denominator (convergent p).denPred) (continuants p).c)
    (fun h => False.elim (h.left rfl))
    (fun b _ _ h => h.right.elim (fun _ hs =>
      denominator_convergent b (allPositive_prefix (cons_inj hs).right positive))) p h

/-- **Membership in the convergent list.** If all coefficients after the first are positive, then
a ratio is in the computed list exactly when it is the ratio of the last continuants `p` and `q`
of a nonempty prefix, with the same numerator and denominator. -/
theorem mem_convergentList_iff (a : Int) {rest : List Int} (positive : AllPositive rest)
    (z : FiniteRatio) :
    Iff (List.Mem z (convergentList (List.cons a rest)))
      (Exists (fun p => And (And (Not (Eq p List.nil))
          (Exists (fun s => Eq (List.append p s) (List.cons a rest))))
        (And (Eq z.num (continuants p).a)
          (Eq (IntRatio.denominator z.denPred) (continuants p).c)))) :=
  have bottom := denominator_prefix a positive
  Iff.intro
    (fun h => (List.mem_map.mp (Eq.subst (motive := List.Mem z)
        (convergentList_eq a positive) h)).elim (fun p hp =>
      have info := (mem_nonemptyPrefixes_iff (List.cons a rest) p).mp hp.left
      Exists.intro p (And.intro info (And.intro (congrArg FiniteRatio.num hp.right).symm
        ((congrArg (fun y : FiniteRatio => IntRatio.denominator y.denPred) hp.right).symm.trans
          (bottom p info))))))
    (fun h => h.elim (fun p hp => Eq.subst (motive := List.Mem z)
      (convergentList_eq a positive).symm
      (List.mem_map.mpr (Exists.intro p (And.intro
        ((mem_nonemptyPrefixes_iff (List.cons a rest) p).mpr hp.left)
        (Eq.map₂ FiniteRatio.mk hp.right.left.symm (Nat.succ.inj (Int.ofNat_inj.mp
          ((bottom p hp.left).trans hp.right.right.symm)))))))))

/-- If all coefficients after the first are positive, then a ratio `n/d` is equivalent to an entry
of the convergent list exactly when `n·q = p·d` for the last continuants `p` and `q` of a nonempty
prefix. -/
theorem equivalent_mem_convergentList_iff (a : Int) {rest : List Int} (positive : AllPositive rest)
    (x : FiniteRatio) :
    Iff (Exists (fun z => And (List.Mem z (convergentList (List.cons a rest)))
        (FiniteRatio.Equivalent x z)))
      (Exists (fun p => And (And (Not (Eq p List.nil))
          (Exists (fun s => Eq (List.append p s) (List.cons a rest))))
        (Eq (x.num.mul (continuants p).c)
          ((continuants p).a.mul (IntRatio.denominator x.denPred))))) :=
  Iff.intro
    (fun h => h.elim (fun z hz => ((mem_convergentList_iff a positive z).mp hz.left).elim
      (fun p hp => Exists.intro p (And.intro hp.left
        ((congrArg x.num.mul hp.right.right).symm.trans (Eq.trans hz.right
          (congrArg (fun t : Int => t.mul (IntRatio.denominator x.denPred)) hp.right.left)))))))
    (fun h => h.elim (fun p hp =>
      have entry : List.Mem (convergent p) (convergentList (List.cons a rest)) :=
        Eq.subst (motive := List.Mem (convergent p)) (convergentList_eq a positive).symm
          (List.mem_map.mpr (Exists.intro p (And.intro
            ((mem_nonemptyPrefixes_iff (List.cons a rest) p).mpr hp.left) rfl)))
      Exists.intro (convergent p) (And.intro entry
        ((congrArg x.num.mul (denominator_prefix a positive p hp.left)).trans hp.right))))

/-! ### The expansion of a ratio -/

/-- The quotients of the Euclidean algorithm for `s` and `r`, at most `fuel` of them. The list
ends when the remainder is zero. -/
def quotients (fuel : Nat) : Nat → Nat → List Int :=
  Nat.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => List.nil)
    (fun _ next s r => Nat.rec (motive := fun _ => List Int) List.nil
      (fun _ _ => List.cons (Int.ofNat (Nat.div s r)) (next r (Nat.mod s r))) r) fuel

/-- The largest integer that is at most the ratio. -/
def floor (x : FiniteRatio) : Int := x.num.ediv (IntRatio.denominator x.denPred)

/-- The fractional part of a ratio: the ratio minus its floor. -/
def fract (x : FiniteRatio) : FiniteRatio :=
  ⟨x.num.emod (IntRatio.denominator x.denPred), x.denPred⟩

/-- The continued fraction coefficients of a finite signed ratio: the floor of the ratio, followed
by the Euclidean quotients of the denominator and the remainder. -/
def coefficients (x : FiniteRatio) : List Int :=
  List.cons (floor x) (quotients x.denPred.succ x.denPred.succ (fract x).num.natAbs)

/-- The convergents of a finite signed ratio, in order. -/
def convergents (x : FiniteRatio) : List FiniteRatio := convergentList (coefficients x)

private theorem quotients_zero (fuel s : Nat) : Eq (quotients fuel s Nat.zero) List.nil :=
  Nat.rec (motive := fun fuel => Eq (quotients fuel s Nat.zero) List.nil) rfl (fun _ _ => rfl) fuel

private theorem quotients_succ (fuel s : Nat) {r : Nat} (h : Nat.lt Nat.zero r) :
    Eq (quotients fuel.succ s r)
      (List.cons (Int.ofNat (Nat.div s r)) (quotients fuel r (Nat.mod s r))) :=
  Eq.subst (motive := fun r => Eq (quotients fuel.succ s r)
      (List.cons (Int.ofNat (Nat.div s r)) (quotients fuel r (Nat.mod s r))))
    (Nat.succ_pred_eq_of_pos h) rfl

private theorem quotient_pos {b a : Nat} (h : Nat.le b a) (hb : Nat.lt Nat.zero b) :
    Nat.lt Nat.zero (Nat.div a b) :=
  (Nat.le_div_iff_mul_le hb).mpr (Eq.subst (motive := fun t => Nat.le t a)
    (Nat.one_mul b).symm h)

private theorem quotients_positive (fuel : Nat) : ∀ s r, Nat.le r s →
    AllPositive (quotients fuel s r) :=
  Nat.rec (motive := fun fuel => ∀ s r, Nat.le r s → AllPositive (quotients fuel s r))
    (fun _ _ _ _ h => False.elim (List.not_mem_nil h))
    (fun fuel ih s r hr => (Nat.eq_zero_or_pos r).elim
      (fun z => Eq.subst (motive := fun r => AllPositive (quotients fuel.succ s r)) z.symm
        (fun _ h => False.elim (List.not_mem_nil h)))
      (fun h => Eq.subst (motive := AllPositive) (quotients_succ fuel s h).symm
        (fun _ hb => (List.eq_or_mem_of_mem_cons hb).elim
          (fun e => Eq.subst (motive := Int.lt Int.zero) e.symm
            (Int.ofNat_lt.mpr (quotient_pos hr h)))
          (ih r (Nat.mod s r) (Nat.le_of_lt (Nat.mod_lt s h)) _)))) fuel

private theorem quotients_scale {g : Nat} (hg : Nat.lt Nat.zero g) (fuel : Nat) : ∀ s r,
    Eq (quotients fuel (g.mul s) (g.mul r)) (quotients fuel s r) :=
  Nat.rec (motive := fun fuel => ∀ s r,
      Eq (quotients fuel (g.mul s) (g.mul r)) (quotients fuel s r)) (fun _ _ => rfl)
    (fun fuel ih s r => (Nat.eq_zero_or_pos r).elim
      (fun z => Eq.subst (motive := fun r =>
          Eq (quotients fuel.succ (g.mul s) (g.mul r)) (quotients fuel.succ s r)) z.symm rfl)
      (fun h => (quotients_succ fuel (g.mul s) (Nat.mul_pos hg h)).trans
        ((Eq.map₂ List.cons (congrArg Int.ofNat (Nat.mul_div_mul_left s r hg))
          ((congrArg (quotients fuel (g.mul r)) (Nat.mul_mod_mul_left g s r)).trans
            (ih r (Nat.mod s r)))).trans (quotients_succ fuel s h).symm))) fuel

private theorem quotients_fuel (fuel : Nat) : ∀ fuel' s r, Nat.le r fuel → Nat.le r fuel' →
    Eq (quotients fuel s r) (quotients fuel' s r) :=
  have stop : ∀ f f' s r, Eq r Nat.zero → Eq (quotients f s r) (quotients f' s r) :=
    fun f f' s _ z => Eq.subst (motive := fun r => Eq (quotients f s r) (quotients f' s r)) z.symm
      ((quotients_zero f s).trans (quotients_zero f' s).symm)
  Nat.rec (motive := fun fuel => ∀ fuel' s r, Nat.le r fuel → Nat.le r fuel' →
      Eq (quotients fuel s r) (quotients fuel' s r))
    (fun fuel' s r h _ => stop Nat.zero fuel' s r (Nat.eq_zero_of_le_zero h))
    (fun f ih fuel' => Nat.rec (motive := fun fuel' => ∀ s r, Nat.le r f.succ →
        Nat.le r fuel' → Eq (quotients f.succ s r) (quotients fuel' s r))
      (fun s r _ h => stop f.succ Nat.zero s r (Nat.eq_zero_of_le_zero h))
      (fun f' _ s r h h' => (Nat.eq_zero_or_pos r).elim (stop f.succ f'.succ s r)
        (fun hr => (quotients_succ f s hr).trans
          ((congrArg (List.cons (Int.ofNat (Nat.div s r))) (ih f' r (Nat.mod s r)
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt s hr) h))
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt s hr) h')))).trans
            (quotients_succ f' s hr).symm))) fuel') fuel

private theorem mod_add_le {r t : Nat} (ht : Nat.lt Nat.zero t) (h : Nat.le t r) :
    Nat.le (t.add (Nat.mod r t)) r :=
  Eq.subst (motive := Nat.le (t.add (Nat.mod r t))) (Nat.div_add_mod r t)
    (Nat.add_le_add_right (Eq.subst (motive := fun k => Nat.le k (t.mul (Nat.div r t)))
      (Nat.mul_one t) (Nat.mul_le_mul_left t (quotient_pos h ht))) (Nat.mod r t))

private theorem log2_succ_le {b a : Nat} (hb : Nat.lt Nat.zero b) (h : Nat.le (b.add b) a) :
    Nat.le (Nat.succ (Nat.log2 b)) (Nat.log2 a) :=
  have ha : Nat.lt Nat.zero a := Nat.lt_of_lt_of_le hb (Nat.le_trans (Nat.le_add_right b b) h)
  (Nat.le_log2 (Nat.ne_of_gt ha)).mpr (Nat.le_trans
    (Nat.mul_le_mul_right Nat.one.succ ((Nat.le_log2 (Nat.ne_of_gt hb)).mp (Nat.le_refl _)))
    (Eq.subst (motive := fun t => Nat.le t a) (Nat.mul_two b).symm h))

/-- One case analysis for both length bounds: a property of a remainder and a length holds for
every run of the Euclidean algorithm if it holds for runs with one and two quotients and extends
over two further quotients. -/
private theorem quotients_length_induction (P : Nat → Nat → Prop)
    (none : ∀ r, Nat.lt Nat.zero r → P r Nat.zero)
    (one : ∀ r, Nat.lt Nat.zero r → P r Nat.one)
    (two : ∀ r, Nat.lt Nat.one r → P r Nat.one.succ)
    (more : ∀ r t u n, Nat.lt Nat.zero u → Nat.lt u t → Nat.le (t.add u) r → P u n →
      P t n.succ → P r n.succ.succ) (r : Nat) :
    ∀ fuel s, Nat.lt Nat.zero r → P r (quotients fuel s r).length :=
  Arithmetic.strongInduction (P := fun r => ∀ fuel s, Nat.lt Nat.zero r →
      P r (quotients fuel s r).length)
    (fun r ih fuel s hr => Nat.rec (motive := fun fuel => P r (quotients fuel s r).length)
      (none r hr)
      (fun fuel _ =>
        let t := Nat.mod s r
        have small : Nat.lt t r := Nat.mod_lt s hr
        Eq.subst (motive := fun l : List Int => P r l.length) (quotients_succ fuel s hr).symm
          ((Nat.eq_zero_or_pos t).elim
            (fun z => Eq.subst (motive := fun t => P r (quotients fuel r t).length.succ) z.symm
              (Eq.subst (motive := fun l : List Int => P r l.length.succ)
                (quotients_zero fuel r).symm (one r hr)))
            (fun ht => Nat.rec (motive := fun fuel => P r (quotients fuel r t).length.succ)
              (one r hr)
              (fun fuel _ =>
                let u := Nat.mod r t
                have smaller : Nat.lt u t := Nat.mod_lt r ht
                have unfold := quotients_succ fuel r ht
                Eq.subst (motive := fun l : List Int => P r l.length.succ) unfold.symm
                  ((Nat.eq_zero_or_pos u).elim
                    (fun z => Eq.subst
                      (motive := fun u => P r (quotients fuel t u).length.succ.succ) z.symm
                      (Eq.subst (motive := fun l : List Int => P r l.length.succ.succ)
                        (quotients_zero fuel t).symm (two r (Nat.lt_of_le_of_lt ht small))))
                    (fun hu => more r t u (quotients fuel t u).length hu smaller
                      (mod_add_le ht (Nat.le_of_lt small))
                      (ih u (Nat.lt_trans smaller small) fuel t hu)
                      (Eq.subst (motive := fun l : List Int => P t l.length) unfold
                        (ih t small fuel.succ r ht))))) fuel)))
      fuel) r

private theorem quotients_length_log (r fuel s : Nat) (hr : Nat.lt Nat.zero r) :
    Nat.le (quotients fuel s r).length ((Nat.one.succ.mul (Nat.log2 r)).add Nat.one) :=
  have bound : ∀ r n b, Nat.lt Nat.zero b → Nat.le (b.add b) r →
      Nat.le n ((Nat.one.succ.mul (Nat.log2 b)).add Nat.one) →
      Nat.le n.succ.succ ((Nat.one.succ.mul (Nat.log2 r)).add Nat.one) := fun _ _ _ hb h hn =>
    Nat.le_trans (Nat.succ_le_succ (Nat.succ_le_succ hn))
      (Nat.succ_le_succ (Nat.mul_le_mul_left Nat.one.succ (log2_succ_le hb h)))
  quotients_length_induction
    (fun r n => Nat.le n ((Nat.one.succ.mul (Nat.log2 r)).add Nat.one))
    (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.succ_le_succ (Nat.zero_le _))
    (fun r h => bound r Nat.zero Nat.one (Nat.succ_pos Nat.zero) h (Nat.zero_le _))
    (fun r _ u n hu small sum hn _ => bound r n u hu
      (Nat.le_trans (Nat.add_le_add_right (Nat.le_of_lt small) u) sum) hn) r fuel s hr

private theorem quotients_length_fibonacci (r fuel s : Nat) (hr : Nat.lt Nat.zero r) :
    Nat.le (linearRecurrence Nat.one Nat.zero Nat.one (quotients fuel s r).length.succ) r :=
  quotients_length_induction
    (fun r n => Nat.le (linearRecurrence Nat.one Nat.zero Nat.one n.succ) r)
    (fun _ h => h) (fun _ h => h) (fun _ h => h)
    (fun r t _ n _ _ sum hn ht => Eq.subst (motive := fun k => Nat.le k r)
      (linearRecurrence_add_two Nat.one Nat.zero Nat.one n.succ).symm
      (Nat.le_trans (Nat.add_le_add (Eq.subst (motive := fun k => Nat.le k t)
        (Nat.one_mul _).symm ht) hn) sum)) r fuel s hr

private theorem quotients_columns (fuel : Nat) : ∀ s r, Nat.le r fuel →
    Exists (fun g : Nat =>
      And (Eq ((matrixProduct (quotients fuel s r)).a.mul (Int.ofNat g)) (Int.ofNat s))
        (Eq ((matrixProduct (quotients fuel s r)).c.mul (Int.ofNat g)) (Int.ofNat r))) :=
  let Good := fun (l : List Int) (s r : Nat) => Exists (fun g : Nat =>
      And (Eq ((matrixProduct l).a.mul (Int.ofNat g)) (Int.ofNat s))
        (Eq ((matrixProduct l).c.mul (Int.ofNat g)) (Int.ofNat r)))
  have stop : ∀ s, Good List.nil s Nat.zero := fun s =>
    Exists.intro s (And.intro (Int.one_mul (Int.ofNat s)) (Int.zero_mul (Int.ofNat s)))
  Nat.rec (motive := fun fuel => ∀ s r, Nat.le r fuel → Good (quotients fuel s r) s r)
    (fun s _ h => Eq.subst (motive := Good List.nil s) (Nat.eq_zero_of_le_zero h).symm (stop s))
    (fun fuel ih s r hr => (Nat.eq_zero_or_pos r).elim
      (fun z => Eq.subst (motive := fun r => Good (quotients fuel.succ s r) s r) z.symm (stop s))
      (fun h => Eq.subst (motive := fun l => Good l s r) (quotients_succ fuel s h).symm
        ((ih r (Nat.mod s r) (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.mod_lt s h) hr))).elim
          (fun g hg =>
            let q := Int.ofNat (Nat.div s r)
            have step := column_step q (matrixProduct (quotients fuel r (Nat.mod s r)))
              (Int.ofNat g)
            Exists.intro g (And.intro
              (step.left.trans ((Eq.map₂ Int.add (congrArg q.mul hg.left) hg.right).trans
                (congrArg Int.ofNat ((congrArg (fun t => Nat.add t (Nat.mod s r))
                  (Nat.mul_comm (Nat.div s r) r)).trans (Nat.div_add_mod s r)))))
              (step.right.trans hg.left)))))) fuel

private theorem floor_facts (x : FiniteRatio) :
    let d := IntRatio.denominator x.denPred
    let rest := (x.num.emod d).natAbs
    And (Eq ((d.mul (x.num.ediv d)).add (Int.ofNat rest)) x.num) (Nat.lt rest x.denPred.succ) :=
  let d := IntRatio.denominator x.denPred
  have value : Eq (x.num.emod d) (Int.ofNat (x.num.emod d).natAbs) :=
    Int.eq_natAbs_of_nonneg (Int.emod_nonneg x.num (Int.ofNat_succ_ne_zero x.denPred))
  And.intro ((congrArg (d.mul (x.num.ediv d)).add value.symm).trans (Int.mul_ediv_add_emod x.num d))
    (Int.ofNat_lt.mp (Eq.subst (motive := fun t => Int.lt t d) value
      (Int.emod_lt_of_pos x.num (Int.ofNat_succ_pos x.denPred))))

/-- All coefficients of a ratio after the first are positive. -/
theorem coefficients_positive (x : FiniteRatio) :
    AllPositive (quotients x.denPred.succ x.denPred.succ
      (x.num.emod (IntRatio.denominator x.denPred)).natAbs) :=
  quotients_positive x.denPred.succ x.denPred.succ _ (Nat.le_of_lt (floor_facts x).right)

private theorem coefficients_columns (x : FiniteRatio) : Exists (fun g : Nat =>
    And (Eq ((continuants (coefficients x)).a.mul (Int.ofNat g)) x.num)
      (Eq ((continuants (coefficients x)).c.mul (Int.ofNat g)) (IntRatio.denominator x.denPred))) :=
  let d := IntRatio.denominator x.denPred
  let q := x.num.ediv d
  let rest := (x.num.emod d).natAbs
  have facts := floor_facts x
  Eq.subst (motive := fun M : Mat2 => Exists (fun g : Nat =>
      And (Eq (M.a.mul (Int.ofNat g)) x.num) (Eq (M.c.mul (Int.ofNat g)) d)))
    (continuants_eq_matrixProduct (coefficients x)).symm
    ((quotients_columns x.denPred.succ x.denPred.succ rest (Nat.le_of_lt facts.right)).elim
      (fun g hg =>
        have step := column_step q
          (matrixProduct (quotients x.denPred.succ x.denPred.succ rest)) (Int.ofNat g)
        Exists.intro g (And.intro
          (step.left.trans ((Eq.map₂ Int.add ((congrArg q.mul hg.left).trans (Int.mul_comm q d))
            hg.right).trans facts.left))
          (step.right.trans hg.left))))

/-- **The expansion is finite and exact.** The convergent of the whole coefficient list equals the
ratio itself. -/
theorem convergent_coefficients (x : FiniteRatio) :
    FiniteRatio.Equivalent (convergent (coefficients x)) x :=
  let M := continuants (coefficients x)
  have bottom : Eq (IntRatio.denominator (convergent (coefficients x)).denPred) M.c :=
    denominator_convergent _ (coefficients_positive x)
  (coefficients_columns x).elim (fun g hg =>
    (congrArg M.a.mul hg.right).symm.trans
      ((congrArg M.a.mul (Int.mul_comm M.c (Int.ofNat g))).trans
      ((Int.mul_assoc M.a (Int.ofNat g) M.c).symm.trans
        ((congrArg (fun t : Int => t.mul M.c) hg.left).trans (congrArg x.num.mul bottom.symm)))))

/-- The last denominator of the Euler–Wallis recurrence is the denominator of the ratio in lowest
terms. -/
theorem continuants_coefficients_reduced (x : FiniteRatio) :
    Eq (continuants (coefficients x)).c
      (Int.ofNat (reducedDenominator x.num.natAbs x.denPred.succ)) :=
  let M := continuants (coefficients x)
  have bottom : Eq (IntRatio.denominator (convergent (coefficients x)).denPred) M.c :=
    denominator_convergent _ (coefficients_positive x)
  have natural : Eq M.c (Int.ofNat M.c.natAbs) :=
    Eq.subst (motive := fun t : Int => Eq t (Int.ofNat t.natAbs)) bottom rfl
  natural.trans (congrArg Int.ofNat ((int_same_ratio_iff_reduced (Nat.succ_pos x.denPred)
    (continuants_coprime (coefficients x))).mp (Eq.trans (convergent_coefficients x)
      (congrArg x.num.mul (bottom.trans natural)))).left)

/-- Every length bound for Euclidean runs applies to the coefficients of a ratio with its reduced
denominator. -/
private theorem coefficients_length {P : Nat → Nat → Prop}
    (bound : ∀ r fuel s, Nat.lt Nat.zero r → P r (quotients fuel s r).length) (x : FiniteRatio) :
    P (reducedDenominator x.num.natAbs x.denPred.succ) (coefficients x).length :=
  let n := x.num
  let d := x.denPred.succ
  let q := n.ediv (Int.ofNat d)
  let rest := (n.emod (Int.ofNat d)).natAbs
  let g := gcd n.natAbs d
  let e := reducedDenominator n.natAbs d
  have facts := floor_facts x
  have he : Eq (g.mul e) d := gcd_mul_reducedDenominator n.natAbs d
  have hg : Nat.lt Nat.zero g := (gcd_pos_iff n.natAbs d).mpr (Or.inr (Nat.succ_pos x.denPred))
  have positive : Nat.lt Nat.zero e :=
    (reducedDenominator_pos_iff n.natAbs d).mpr (Nat.succ_pos x.denPred)
  have divides : Dvd g rest :=
    (gcd_dvd_left n.natAbs d).elim (fun k hk =>
      have signed : Exists (fun z : Int => Eq n ((Int.ofNat g).mul z)) :=
        (Int.natAbs_eq n).elim
          (fun h => Exists.intro (Int.ofNat k) (h.trans (congrArg Int.ofNat hk)))
          (fun h => Exists.intro (Int.ofNat k).neg (h.trans
            ((congrArg (fun m => (Int.ofNat m).neg) hk).trans
              (Int.mul_neg (Int.ofNat g) (Int.ofNat k)).symm)))
      signed.elim (fun z hz =>
        let G := Int.ofNat g
        let D := Int.ofNat e
        have product : Eq ((Int.ofNat d).mul q) (G.mul (D.mul q)) :=
          (congrArg (fun t => (Int.ofNat t).mul q) he.symm).trans (Int.mul_assoc G D q)
        have difference : Eq (Int.ofNat rest) (G.mul (z.sub (D.mul q))) :=
          ((Int.add_sub_cancel (Int.ofNat rest) ((Int.ofNat d).mul q)).symm.trans
            (congrArg (fun t : Int => t.sub ((Int.ofNat d).mul q))
              ((Int.add_comm (Int.ofNat rest) ((Int.ofNat d).mul q)).trans facts.left))).trans
            ((Eq.map₂ Int.sub hz product).trans (Int.mul_sub G z (D.mul q)).symm)
        Exists.intro (z.sub (D.mul q)).natAbs ((congrArg Int.natAbs difference).trans
          (Int.natAbs_mul G (z.sub (D.mul q))))))
  divides.elim (fun k hk =>
    have small : Nat.lt k e := (Nat.lt_or_ge k e).elim (fun h => h) (fun h =>
      False.elim (Nat.lt_irrefl rest (Nat.lt_of_lt_of_le facts.right
        (Eq.subst (motive := Nat.le d) hk.symm (Eq.subst (motive := fun t => Nat.le t (g.mul k))
          he (Nat.mul_le_mul_left g h))))))
    have same : Eq (quotients d d rest) (quotients d e k) :=
      (Eq.map₂ (quotients d) he.symm hk).trans (quotients_scale hg d e k)
    have run : Eq (quotients d.succ k e).length (coefficients x).length :=
      (congrArg List.length (quotients_succ d k positive)).trans (congrArg Nat.succ
        ((congrArg (fun t => (quotients d e t).length) (Nat.mod_eq_of_lt small)).trans
          (congrArg List.length same.symm)))
    Eq.subst (motive := P e) run (bound e d.succ k positive))

/-- **Logarithmic length.** A finite ratio with denominator `d` in lowest terms has at most
`2·log₂ d + 1` convergents, where `log₂` is rounded down. -/
theorem length_convergents_le_log (x : FiniteRatio) :
    Nat.le (convergents x).length
      ((Nat.one.succ.mul (Nat.log2 (reducedDenominator x.num.natAbs x.denPred.succ))).add
        Nat.one) :=
  Eq.subst (motive := fun n => Nat.le n _) (length_convergentList (coefficients x)).symm
    (coefficients_length
      (P := fun r n => Nat.le n ((Nat.one.succ.mul (Nat.log2 r)).add Nat.one))
      quotients_length_log x)

/-- **Fibonacci length.** If a finite ratio has `L` convergents, then its denominator in lowest
terms is at least the Fibonacci number `F(L+1)`, where `F(0) = 0`, `F(1) = 1` and
`F(n+2) = F(n+1) + F(n)`. -/
theorem fibonacci_length_convergents_le (x : FiniteRatio) :
    Nat.le (linearRecurrence Nat.one Nat.zero Nat.one (convergents x).length.succ)
      (reducedDenominator x.num.natAbs x.denPred.succ) :=
  Eq.subst (motive := fun n => Nat.le (linearRecurrence Nat.one Nat.zero Nat.one n.succ) _)
    (length_convergentList (coefficients x)).symm
    (coefficients_length
      (P := fun r n => Nat.le (linearRecurrence Nat.one Nat.zero Nat.one n.succ) r)
      quotients_length_fibonacci x)

/-- **The entries of the convergent list of a ratio.** They are exactly the ratios of the last
Euler–Wallis continuants of the nonempty prefixes of the coefficient list, with the same numerator
and denominator. -/
theorem mem_convergents_iff (x z : FiniteRatio) :
    Iff (List.Mem z (convergents x))
      (Exists (fun p => And (And (Not (Eq p List.nil))
          (Exists (fun s => Eq (List.append p s) (coefficients x))))
        (And (Eq z.num (continuants p).a)
          (Eq (IntRatio.denominator z.denPred) (continuants p).c)))) :=
  mem_convergentList_iff _ (coefficients_positive x) z

/-- A ratio `n/d` is equivalent to a convergent of `x` exactly when `n·q = p·d` for the last
Euler–Wallis continuants `p` and `q` of a nonempty prefix of the coefficient list of `x`. -/
theorem equivalent_mem_convergents_iff (x y : FiniteRatio) :
    Iff (Exists (fun z => And (List.Mem z (convergents x)) (FiniteRatio.Equivalent y z)))
      (Exists (fun p => And (And (Not (Eq p List.nil))
          (Exists (fun s => Eq (List.append p s) (coefficients x))))
        (Eq (y.num.mul (continuants p).c)
          ((continuants p).a.mul (IntRatio.denominator y.denPred))))) :=
  equivalent_mem_convergentList_iff _ (coefficients_positive x) y

/-! ### The coefficients depend only on the value of the ratio -/

private theorem quotient_unique_of_le {d e e' : Nat} {q q' : Int} (small : Nat.lt e d)
    (same : Eq (((Int.ofNat d).mul q).add (Int.ofNat e))
      (((Int.ofNat d).mul q').add (Int.ofNat e'))) (h : q.le q') : Eq q q' :=
  (Int.le.dest h).elim (fun k hk =>
    Nat.rec (motive := fun k => Eq (q.add (Int.ofNat k)) q' → Eq q q')
      (fun e => (Int.add_zero q).symm.trans e)
      (fun k _ hk =>
        let D := Int.ofNat d
        have split : Eq ((D.mul q').add (Int.ofNat e'))
            ((D.mul q).add (Int.ofNat ((d.mul k.succ).add e'))) :=
          (congrArg (fun t : Int => (D.mul t).add (Int.ofNat e')) hk.symm).trans
            ((congrArg (fun t : Int => t.add (Int.ofNat e'))
              (Int.mul_add D q (Int.ofNat k.succ))).trans
              (Int.add_assoc (D.mul q) (D.mul (Int.ofNat k.succ)) (Int.ofNat e')))
        have value : Eq e ((d.mul k.succ).add e') :=
          Int.ofNat_inj.mp (Int.add_left_cancel (same.trans split))
        have large : Nat.le d e := Eq.subst (motive := Nat.le d) value.symm
          (Nat.le_trans (Nat.le_add_left d (d.mul k)) (Nat.le_add_right (d.mul k.succ) e'))
        False.elim (Nat.lt_irrefl e (Nat.lt_of_lt_of_le small large))) k hk)

private theorem floor_facts_parts (x : FiniteRatio) :
    And (Eq (((IntRatio.denominator x.denPred).mul (floor x)).add
      (Int.ofNat (fract x).num.natAbs)) x.num) (Nat.lt (fract x).num.natAbs x.denPred.succ) :=
  floor_facts x

private theorem coefficients_scale {x y : FiniteRatio} {g : Nat} (hg : Nat.lt Nat.zero g)
    (num : Eq (y.num.mul (Int.ofNat g)) x.num)
    (den : Eq (g.mul y.denPred.succ) x.denPred.succ) : Eq (coefficients x) (coefficients y) :=
  let G := Int.ofNat g
  let b := y.denPred.succ
  let e := (fract y).num.natAbs
  have fx := floor_facts_parts x
  have fy := floor_facts_parts y
  have small : Nat.lt (g.mul e) x.denPred.succ := Eq.subst (motive := Nat.lt (g.mul e)) den
    (Nat.mul_lt_mul_of_pos_left fy.right hg)
  have scaled : Eq (((Int.ofNat x.denPred.succ).mul (floor y)).add (Int.ofNat (g.mul e))) x.num :=
    (congrArg (fun t => ((Int.ofNat t).mul (floor y)).add (Int.ofNat (g.mul e))) den.symm).trans
      ((congrArg (fun t : Int => t.add (G.mul (Int.ofNat e)))
        (Int.mul_assoc G (Int.ofNat b) (floor y))).trans
        ((Int.mul_add G ((Int.ofNat b).mul (floor y)) (Int.ofNat e)).symm.trans
          ((congrArg G.mul fy.left).trans ((Int.mul_comm G y.num).trans num))))
  have both := fx.left.trans scaled.symm
  have quotient : Eq (floor x) (floor y) := (Int.le_total (floor x) (floor y)).elim
    (quotient_unique_of_le fx.right both)
    (fun h => (quotient_unique_of_le small both.symm h).symm)
  have rest : Eq (fract x).num.natAbs (g.mul e) := Int.ofNat_inj.mp (Int.add_left_cancel
    (both.trans (congrArg (fun t => ((Int.ofNat x.denPred.succ).mul t).add
      (Int.ofNat (g.mul e))) quotient.symm)))
  have bound : Nat.le b x.denPred.succ := Eq.subst (motive := Nat.le b) den
    (Eq.subst (motive := fun t => Nat.le t (g.mul b)) (Nat.one_mul b)
      (Nat.mul_le_mul_right b hg))
  Eq.map₂ List.cons quotient ((Eq.map₂ (quotients x.denPred.succ) den.symm rest).trans
    ((quotients_scale hg x.denPred.succ b e).trans (quotients_fuel x.denPred.succ b b e
      (Nat.le_trans (Nat.le_of_lt fy.right) bound) (Nat.le_of_lt fy.right))))

/-- **The coefficient list belongs to the value of the ratio.** Two finite signed ratios have the
same coefficients exactly when they are equal as ratios. -/
theorem coefficients_eq_iff (x y : FiniteRatio) :
    Iff (Eq (coefficients x) (coefficients y)) (FiniteRatio.Equivalent x y) :=
  Iff.intro
    (fun h => rationalRingLaws.trans (rationalRingLaws.symm (convergent_coefficients x))
      (Eq.subst (motive := fun l => FiniteRatio.Equivalent (convergent l) y) h.symm
        (convergent_coefficients y)))
    (fun h =>
      let z := convergent (coefficients x)
      have bottom : Eq (IntRatio.denominator z.denPred) (continuants (coefficients x)).c :=
        denominator_convergent _ (coefficients_positive x)
      have coprime : Eq (gcd z.num.natAbs z.denPred.succ) Nat.one :=
        (congrArg (fun t : Int => gcd z.num.natAbs t.natAbs) bottom).trans
          (continuants_coprime (coefficients x))
      have toReduced : ∀ w : FiniteRatio, FiniteRatio.Equivalent z w →
          Eq (coefficients w) (coefficients z) := fun w hw =>
        have facts := (int_same_ratio_iff_reduced (Nat.succ_pos w.denPred) coprime).mp hw
        coefficients_scale (g := gcd w.num.natAbs w.denPred.succ)
          ((gcd_pos_iff _ _).mpr (Or.inr (Nat.succ_pos w.denPred))) facts.right
          ((congrArg (gcd w.num.natAbs w.denPred.succ).mul facts.left).trans
            (gcd_mul_reducedDenominator w.num.natAbs w.denPred.succ))
      (toReduced x (convergent_coefficients x)).trans
        (toReduced y (rationalRingLaws.trans (convergent_coefficients x) h)).symm)

/-- Equal ratios have the same list of convergents, written with the same numerators and
denominators. -/
theorem convergents_congr {x y : FiniteRatio} (h : FiniteRatio.Equivalent x y) :
    Eq (convergents x) (convergents y) :=
  congrArg convergentList ((coefficients_eq_iff x y).mpr h)

/-! ### The recursion by reciprocals of fractional parts -/

/-- A ratio is the sum of its floor and its fractional part. -/
theorem floor_add_fract (x : FiniteRatio) :
    FiniteRatio.Equivalent ((FiniteRatio.ofInt (floor x)).add (fract x)) x :=
  let D := IntRatio.denominator x.denPred
  have top : Eq (((floor x).mul D).add ((fract x).num.mul Int.one)) x.num :=
    (Eq.map₂ Int.add (Int.mul_comm (floor x) D) (Int.mul_one (fract x).num)).trans
      (Int.mul_ediv_add_emod x.num D)
  have bottom : Eq (IntRatio.denominator (IntRatio.mulDenPred Nat.zero x.denPred)) D :=
    congrArg IntRatio.denominator ((Nat.add_zero (Nat.one.mul x.denPred)).trans
      (Nat.one_mul x.denPred))
  (congrArg (fun t : Int => t.mul D) top).trans (congrArg x.num.mul bottom.symm)

private theorem fract_num (x : FiniteRatio) :
    Eq (fract x).num (Int.ofNat (fract x).num.natAbs) :=
  Int.eq_natAbs_of_nonneg (Int.emod_nonneg x.num (Int.ofNat_succ_ne_zero x.denPred))

/-- The fractional part is at least zero and below one, so `floor` is the integer part. -/
theorem fract_bounds (x : FiniteRatio) :
    And (FiniteRatio.Le FiniteRatio.zero (fract x)) (FiniteRatio.Lt (fract x) FiniteRatio.one) :=
  let n := (fract x).num.natAbs
  let d := x.denPred.succ
  have small : Nat.lt n d := (floor_facts_parts x).right
  have value : Eq (fract x) ⟨Int.ofNat n, x.denPred⟩ :=
    congrArg (fun t => FiniteRatio.mk t x.denPred) (fract_num x)
  Eq.subst (motive := fun z => And (FiniteRatio.Le FiniteRatio.zero z)
      (FiniteRatio.Lt z FiniteRatio.one)) value.symm
    (And.intro
      (Int.ofNat_le.mpr (Eq.subst (motive := fun t => Nat.le t (n.mul Nat.one))
        (Nat.zero_mul d).symm (Nat.zero_le _)))
      (And.intro
        (Int.ofNat_le.mpr (Eq.subst (motive := fun t => Nat.le t (Nat.one.mul d))
          (Nat.mul_one n).symm (Eq.subst (motive := Nat.le n) (Nat.one_mul d).symm
            (Nat.le_of_lt small))))
        (fun e => Nat.ne_of_lt small ((Nat.mul_one n).symm.trans
          ((Int.ofNat_inj.mp e).trans (Nat.one_mul d))))))

/-- A ratio with fractional part zero has its floor as its only coefficient. -/
theorem coefficients_of_fract_zero {x : FiniteRatio}
    (h : FiniteRatio.Equivalent (fract x) FiniteRatio.zero) :
    Eq (coefficients x) (List.cons (floor x) List.nil) :=
  have zero : Eq (fract x).num Int.zero := (Int.mul_one (fract x).num).symm.trans
    (Eq.trans h (Int.zero_mul (IntRatio.denominator x.denPred)))
  (congrArg (fun t : Int => List.cons (floor x)
    (quotients x.denPred.succ x.denPred.succ t.natAbs)) zero).trans
    (congrArg (List.cons (floor x)) (quotients_zero x.denPred.succ x.denPred.succ))

/-- If the fractional part is not zero, the later coefficients are those of its reciprocal. -/
theorem coefficients_of_fract_ne_zero {x : FiniteRatio}
    (h : Not (FiniteRatio.Equivalent (fract x) FiniteRatio.zero)) :
    Eq (coefficients x) (List.cons (floor x) (coefficients (fract x).inv)) :=
  let D := IntRatio.denominator x.denPred
  let d := x.denPred.succ
  have step : ∀ n : Nat, Nat.lt n d → Not (Eq n Nat.zero) →
      Eq (quotients d d n) (coefficients (FiniteRatio.mk (Int.ofNat n) x.denPred).inv) := fun n =>
    Nat.rec (motive := fun n => Nat.lt n d → Not (Eq n Nat.zero) →
        Eq (quotients d d n) (coefficients (FiniteRatio.mk (Int.ofNat n) x.denPred).inv))
      (fun _ ne => False.elim (ne rfl))
      (fun e _ small _ =>
        have rest : Nat.le (Nat.mod d e.succ) e :=
          Nat.le_of_lt_succ (Nat.mod_lt d (Nat.succ_pos e))
        congrArg (List.cons (Int.ofNat (Nat.div d e.succ)))
          (quotients_fuel x.denPred e.succ e.succ (Nat.mod d e.succ)
            (Nat.le_trans rest (Nat.le_of_succ_le (Nat.le_of_lt_succ small)))
            (Nat.le_succ_of_le rest))) n
  have nonzero : Not (Eq (fract x).num.natAbs Nat.zero) := fun e =>
    have zero : Eq (fract x).num Int.zero := (fract_num x).trans (congrArg Int.ofNat e)
    h ((Int.mul_one (fract x).num).trans (zero.trans (Int.zero_mul D).symm))
  have same : Eq (fract x) (FiniteRatio.mk (Int.ofNat (fract x).num.natAbs) x.denPred) :=
    congrArg (fun t => FiniteRatio.mk t x.denPred) (fract_num x)
  congrArg (List.cons (floor x)) ((step _ (floor_facts_parts x).right nonzero).trans
    (congrArg (fun z : FiniteRatio => coefficients z.inv) same.symm))

/-- **The recursion of the convergent list.** An integer has itself as its only convergent. For
any other ratio `x` the list is the floor of `x`, followed by `floor x + 1/z` for the convergents
`z` of the reciprocal of the fractional part. -/
theorem convergents_recursion (x : FiniteRatio) :
    And (FiniteRatio.Equivalent (fract x) FiniteRatio.zero →
        Eq (convergents x) (List.cons (FiniteRatio.ofInt (floor x)) List.nil))
      (Not (FiniteRatio.Equivalent (fract x) FiniteRatio.zero) →
        Eq (convergents x) (List.cons (FiniteRatio.ofInt (floor x))
          (List.map (fun z => (FiniteRatio.ofInt (floor x)).add z.inv)
            (convergents (fract x).inv)))) :=
  And.intro (fun h => congrArg convergentList (coefficients_of_fract_zero h))
    (fun h => congrArg convergentList (coefficients_of_fract_ne_zero h))

/-! ### Two runs -/

/-- The convergents of `34/21` are `1, 2, 3/2, 5/3, 8/5, 13/8, 34/21`. -/
theorem convergents_golden_example :
    Eq (convergents ⟨Int.ofNat 34, 20⟩)
      (List.cons ⟨Int.ofNat 1, 0⟩ (List.cons ⟨Int.ofNat 2, 0⟩ (List.cons ⟨Int.ofNat 3, 1⟩
        (List.cons ⟨Int.ofNat 5, 2⟩ (List.cons ⟨Int.ofNat 8, 4⟩ (List.cons ⟨Int.ofNat 13, 7⟩
          (List.cons ⟨Int.ofNat 34, 20⟩ List.nil))))))) := rfl

/-- For `34/21` there are seven convergents, the logarithmic bound is nine, and the Fibonacci bound
is attained: `F(8) = 21`. -/
theorem length_golden_example :
    And (Eq (convergents ⟨Int.ofNat 34, 20⟩).length 7)
      (And (Eq ((Nat.one.succ.mul (Nat.log2 21)).add Nat.one) 9)
        (Eq (linearRecurrence Nat.one Nat.zero Nat.one 8) 21)) :=
  And.intro rfl (And.intro rfl rfl)

/-- The logarithmic bound is attained by `2/3`, whose three convergents are `0`, `1` and `2/3`. -/
theorem length_two_thirds :
    Eq (convergents ⟨Int.ofNat 2, 2⟩).length ((Nat.one.succ.mul (Nat.log2 3)).add Nat.one) := rfl

end Omega.Arithmetic.ContinuedFraction
