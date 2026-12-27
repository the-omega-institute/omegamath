/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.SevenInequalities.Depth
public import OmegaMath.Combinatorics.SevenInequalities.LowOrder

/-!
Omega original.

The pairs of a first coordinate and an excess that occur in admissible vectors, and the pairs for
which every admissible vector has only nonnegative coordinates.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- Some admissible vector has first coordinate `a` and excess `x`. -/
def Feasible (a x : Int) : Prop := Occurs a x (fun _ => True)

/-- An admissible vector with first coordinate `a` and excess `x` exists exactly when `a ≥ 0` and
either `x = 0`, or `x = 2` and `a ≥ 1`, or `x ≥ 3`. -/
theorem feasible_iff (a x : Int) :
    Iff (Feasible a x) (And (Int.zero.le a) (Or (Eq x (.ofNat 0))
      (Or (And (Eq x (.ofNat 2)) (Int.one.le a)) ((Int.ofNat 3).le x)))) :=
  Iff.intro
    (fun ⟨v, h, first, excess, _⟩ =>
      let x' := Form.variables
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
        (.cons Int.zero (.cons x .nil)))))))
      let X : Expr := .var 6
      let hs := same x'.excess X x'.conditions
      have all : AllNonneg env hs := with_same env excess ((x'.conditions_iff env).mpr h)
      have cases : Or (Eq x (.ofNat 0))
          (Or (And (Eq x (.ofNat 2)) (Int.one.le v.a)) ((Int.ofNat 3).le x)) :=
        let x := x'
        (branch env (X.sub (.const (.ofNat 3))) all (fun all => (Or.inr (Or.inr (nonneg env
          (X.sub (.const (.ofNat 3))) (.close 0 0 (.cons 1 .nil)) _ rfl all)))) (fun all =>
          (branch env (X.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub (.const
          (.ofNat 1))) all (fun all => (refute env _ (.close 0 0 (digits 12 112000001103)) rfl
          all).elim) (fun all => (branch env (x.d.sub (.const (.ofNat 0))) all (fun all =>
          (branch env (x.d.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 1 0
          (digits 11 30500110004)) rfl all).elim) (fun all => (branch env (x.b.sub (.const
          (.ofNat 1))) all (fun all => (refute env _ (.close 0 0 (digits 15 300002001100103)) rfl
          all).elim) (fun all => (branch env (x.c.sub (.const (.ofNat 1))) all (fun all =>
          (refute env _ (.close 0 0 (digits 15 500000011000123)) rfl all).elim) (fun all =>
          (refute env _ (.close 0 0 (digits 9 100150433)) rfl all).elim))))))) (fun all =>
          (Or.inr (Or.inl ⟨(equal env X (.const (.ofNat 2)) _ (.close 0 0 (digits 4 1000))
          (.close 0 0 (digits 13 3300000010012)) rfl rfl all), (nonneg env (x.a.sub (.const
          (.ofNat 1))) (.close 0 0 (digits 9 100000001)) _ rfl all)⟩))))))) (fun all => (Or.inl
          (equal env X (.const (.ofNat 0)) _ (.close 0 0 (.cons 1 .nil)) (.close 0 0 (digits 11
          11200300100)) rfl rfl all))))))
      Eq.subst (motive := fun a => And (Int.zero.le a) (Or (Eq x (.ofNat 0))
        (Or (And (Eq x (.ofNat 2)) (Int.one.le a)) ((Int.ofNat 3).le x)))) first
        ⟨(zero_le_iff _).mpr h.left, cases⟩)
    (fun ⟨first, cases⟩ =>
      let X : Expr := .var 6
      let rest := fun r : Nat => Expr.const (.ofNat r)
      let env := fun q : Int => values (.cons a (.cons q (.cons Int.zero (.cons Int.zero
        (.cons Int.zero (.cons Int.zero (.cons x .nil)))))))
      have base : ∀ q, AllNonneg (env q) (.cons (.var 0) .nil) :=
        fun _ => ⟨(zero_le_iff a).mp first, True.intro⟩
      cases.elim
        (fun h =>
          let env := env Int.zero
          have all := with_same env (s := X) (t := rest 0) h (base Int.zero)
          (have result := (found env ⟨.var 0, rest 0, rest 0, rest 0, rest 0⟩ _ all (.cons
            (.close 0 0 (digits 3 100)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits 3
            100)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 .nil) (.cons (.close 0 0 .nil)
            (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons
            1 .nil)) .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, True.intro⟩))
        (fun h => h.elim
        (fun ⟨h, one⟩ =>
          let env := env Int.zero
          have known : AllNonneg env (.cons ((Expr.var 0).sub (rest 1)) .nil) :=
            ⟨one, True.intro⟩
          have all := with_same env (s := X) (t := rest 2) h known
          (have result := (found env ⟨.var 0, rest 1, rest 1, .const (.negSucc 0), rest 0⟩ _ all
            (.cons (.close 0 1 (digits 3 100)) (.cons (.close 0 0 .nil) (.cons (.close 0 0
            (digits 3 100)) (.cons (.close 0 2 .nil) (.cons (.close 0 1 .nil) (.cons (.close 0 0
            .nil) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0
            (.cons 1 .nil)) .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, True.intro⟩))
        (fun h => match thirds h with
          | ⟨q, hq, cases⟩ =>
            let env := env q
            let need := X.sub (rest 3)
            let part := fun r : Nat => ((Expr.const (.ofNat 3)).mul (.var 1)).add (rest r)
            have known : AllNonneg env (.cons (.var 1) (.cons (.var 0) .nil)) :=
              And.intro hq (base q)
            cases.elim
              (fun h => have all := with_same env (s := need) (t := part 0) h known
                (have result := (found env ⟨.var 0, (Expr.var 1).add (rest 1), rest 0, rest 0,
                  rest 0⟩ _ all (.cons (.close 0 0 (digits 4 1000)) (.cons (.close 0 0 .nil)
                  (.cons (.close 0 0 (digits 4 1000)) (.cons (.close 0 1 (digits 3 100)) (.cons
                  (.close 0 1 (digits 3 100)) (.cons (.close 0 1 (digits 3 100)) (.cons (.close 0
                  0 .nil) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons 1 .nil))
                  .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, True.intro⟩))
              (fun h => h.elim
              (fun h => have all := with_same env (s := need) (t := part 1) h known
                (have result := (found env ⟨.var 0, .var 1, rest 0, rest 1, rest 0⟩ _ all (.cons
                  (.close 0 0 (digits 4 1000)) (.cons (.close 0 0 .nil) (.cons (.close 0 1
                  (digits 4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 1 (digits
                  3 100)) (.cons (.close 0 1 (digits 3 100)) (.cons (.close 0 1 .nil) (.cons
                  (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons 1 .nil)) .nil)))))))))
                  rfl); ⟨_, result.left, rfl, result.right, True.intro⟩))
              (fun h => have all := with_same env (s := need) (t := part 2) h known
                (have result := (found env ⟨.var 0, .var 1, rest 0, rest 0, rest 1⟩ _ all (.cons
                  (.close 0 0 (digits 4 1000)) (.cons (.close 0 1 .nil) (.cons (.close 0 0
                  (digits 4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits
                  3 100)) (.cons (.close 0 1 (digits 3 100)) (.cons (.close 0 1 .nil) (.cons
                  (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons 1 .nil)) .nil)))))))))
                  rfl); ⟨_, result.left, rfl, result.right, True.intro⟩))))))

private def negated (y : Expr) : Expr := (Expr.const Int.zero).sub (y.add (.const Int.one))

/-- An admissible vector of excess zero has no negative coordinate, and neither has one of excess
three or six whose first coordinate is at most one. -/
theorem no_negative (v : Vec5) (h : Admissible v)
    (small : Or (Eq v.excess (.ofNat 0)) (And (v.a.le Int.one)
      (Or (Eq v.excess (.ofNat 3)) (Eq v.excess (.ofNat 6))))) : Not (HasNegative v) :=
  let x := Form.variables
  let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
    (.cons Int.zero (.cons v.excess .nil)))))))
  let X : Expr := .var 6
  have excess : ∀ {hs : List Expr}, AllNonneg env hs → AllNonneg env (same x.excess X hs) :=
    fun all => with_same env (s := x.excess) (t := X) rfl all
  have base : AllNonneg env x.conditions := (x.conditions_iff env).mpr h
  let bounded : List Expr := .cons ((Expr.const Int.one).sub x.a) x.conditions
  small.elim
    (fun zero negative =>
      let hs := same x.excess X (same X (.const (.ofNat 0)) x.conditions)
      have all : AllNonneg env hs := excess
        (with_same env (s := X) (t := .const (.ofNat 0)) zero base)
      negative.elim
        (fun h => have all : AllNonneg env (.cons (negated x.a) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 6 100001)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.b) hs) := And.intro h all
          (refute env _ (.close 3 0 (digits 11 40301001014)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.c) hs) := And.intro h all
          (refute env _ (.close 3 0 (digits 12 400301001014)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.d) hs) := And.intro h all
          (refute env _ (.close 2 0 (digits 12 551000002023)) rfl all).elim)
        (fun h => have all : AllNonneg env (.cons (negated x.e) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 7 1000001)) rfl all).elim)))))
    (fun ⟨one, cases⟩ => have base : AllNonneg env bounded := And.intro one base
      cases.elim
    (fun three negative =>
      let hs := same x.excess X (same X (.const (.ofNat 3)) bounded)
      have all : AllNonneg env hs := excess
        (with_same env (s := X) (t := .const (.ofNat 3)) three base)
      negative.elim
        (fun h => have all : AllNonneg env (.cons (negated x.a) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 7 1000001)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.b) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 12 403010001014)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.c) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 13 4003010001014)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.d) hs) := And.intro h all
          (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 0 0
            (digits 12 301001010105)) rfl all).elim) (fun all => (branch env ((x.b.add x.c).sub
            (.const (.ofNat 3))) all (fun all => (refute env _ (.close 1 0 (digits 11
            45040101003)) rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits 7
            1010453)) rfl all).elim)))))
        (fun h => have all : AllNonneg env (.cons (negated x.e) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 8 10000001)) rfl all).elim)))))
    (fun six negative =>
      let hs := same x.excess X (same X (.const (.ofNat 6)) bounded)
      have all : AllNonneg env hs := excess
        (with_same env (s := X) (t := .const (.ofNat 6)) six base)
      negative.elim
        (fun h => have all : AllNonneg env (.cons (negated x.a) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 7 1000001)) rfl all).elim)
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.b) hs) := And.intro h all
          (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub (.const
            (.ofNat 2))) all (fun all => (refute env _ (.close 2 0 (digits 13 3010010101005)) rfl
            all).elim) (fun all => (branch env (x.d.sub (.const (.ofNat 1))) all (fun all =>
            (refute env _ (.close 2 0 (digits 13 3000001010504)) rfl all).elim) (fun all =>
            (branch env (x.c.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 1 0
            (digits 16 5000000010120013)) rfl all).elim) (fun all => (refute env _ (.close 0 0
            (digits 9 101030543)) rfl all).elim))))))) (fun all => (branch env (x.d.sub (.const
            (.ofNat 2))) all (fun all => (refute env _ (.close 1 0 (digits 12 305000101004)) rfl
            all).elim) (fun all => (branch env (x.c.sub (.const (.ofNat 2))) all (fun all =>
            (refute env _ (.close 0 0 (digits 15 500000001012013)) rfl all).elim) (fun all =>
            (refute env _ (.close 1 0 (digits 8 10103543)) rfl all).elim)))))))
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.c) hs) := And.intro h all
          (branch env (x.b.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 0 0
            (digits 14 40000100010113)) rfl all).elim) (fun all => (branch env (x.d.sub (.const
            (.ofNat 1))) all (fun all => (branch env (x.d.sub (.const (.ofNat 2))) all (fun all
            => (refute env _ (.close 1 0 (digits 13 3050001010004)) rfl all).elim) (fun all =>
            (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 2 0
            (digits 14 30000010100405)) rfl all).elim) (fun all => (refute env _ (.close 1 0
            (digits 9 101033045)) rfl all).elim))))) (fun all => (branch env (x.e.sub (.const
            (.ofNat 2))) all (fun all => (refute env _ (.close 3 0 (digits 14 40000001011105))
            rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits 8 10103345)) rfl
            all).elim)))))))
        (fun h => h.elim
        (fun h => have all : AllNonneg env (.cons (negated x.d) hs) := And.intro h all
          (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub (.const
            (.ofNat 2))) all (fun all => (refute env _ (.close 2 0 (digits 13 3010010101005)) rfl
            all).elim) (fun all => (branch env ((x.b.add x.c).sub (.const (.ofNat 2))) all (fun
            all => (refute env _ (.close 0 0 (digits 12 400401010503)) rfl all).elim) (fun all =>
            (refute env _ (.close 1 0 (digits 8 10104053)) rfl all).elim))))) (fun all => (branch
            env ((x.b.add x.c).sub (.const (.ofNat 4))) all (fun all => (refute env _ (.close 1 0
            (digits 11 45040101003)) rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits
            7 1010453)) rfl all).elim)))))
        (fun h => have all : AllNonneg env (.cons (negated x.e) hs) := And.intro h all
          (refute env _ (.close 0 0 (digits 8 10000001)) rfl all).elim))))))

/-- The pair `a`, `x` occurs and every admissible vector with first coordinate `a` and excess `x`
has only nonnegative coordinates exactly when `a ≥ 0` and either `x = 0`, or `a` is zero or one
and `x` is three or six. -/
theorem forces_nonnegative_iff (a x : Int) :
    Iff (And (Feasible a x) (∀ v : Vec5, Admissible v → Eq v.a a → Eq v.excess x →
        Not (HasNegative v)))
      (And (Int.zero.le a) (Or (Eq x (.ofNat 0)) (And (Or (Eq a (.ofNat 0)) (Eq a (.ofNat 1)))
        (Or (Eq x (.ofNat 3)) (Eq x (.ofNat 6)))))) :=
  Iff.intro
    (fun ⟨feasible, forced⟩ =>
      match (feasible_iff a x).mp feasible with
      | ⟨first, cases⟩ => ⟨first, cases.elim Or.inl (fun cases => Or.inr (
        let X : Expr := .var 6
        let rest := fun r : Nat => Expr.const (.ofNat r)
        let env := values (.cons a (.cons Int.zero (.cons Int.zero (.cons Int.zero (.cons Int.zero
          (.cons Int.zero (.cons x .nil)))))))
        have second : (Int.ofNat 4).le x → Not (Eq x (.ofNat 6)) → False := fun four six =>
          match (second_eq_neg_iff a Int.one x (Int.le_refl _)).mpr
            ⟨first, four, fun h => six h.right⟩ with
          | ⟨v, h, va, vx, vb⟩ => forced v h va vx (Or.inr (Or.inl
            (Eq.subst (motive := fun t => Int.lt t Int.zero) vb.symm (.mk 0))))
        have fourth : (Int.ofNat 2).le a → (Int.ofNat 6).le ((Int.ofNat 2).mul x) →
            Not (Eq x (.ofNat 5)) → False := fun two bound five =>
          match (fourth_eq_neg_iff a (.ofNat 2) x (.mk 1)).mpr ⟨two, bound,
            fun h => Nat.succ_ne_zero 0 (Nat.succ.inj (Int.ofNat_inj.mp h.left)),
            fun h => five h.right⟩ with
          | ⟨v, h, va, vx, vd⟩ => forced v h va vx (Or.inr (Or.inr (Or.inr (Or.inl
            (Eq.subst (motive := fun t => Int.lt t Int.zero) vd.symm (.mk 1))))))
        have single : Int.one.le a → Eq x (.ofNat 2) → False := fun one two =>
          match (fourth_eq_neg_iff a Int.one x (Int.le_refl _)).mpr ⟨one,
            Eq.subst (motive := fun t => (Int.ofNat 3).le ((Int.ofNat 2).mul t)) two.symm (.mk 1),
            fun h => h.right.elim
              (fun e => Nat.succ_ne_zero 0 (Nat.succ.inj (Nat.succ.inj
                (Int.ofNat_inj.mp (e.symm.trans two)))))
              (fun e => Nat.succ_ne_zero 3 (Nat.succ.inj (Nat.succ.inj
                (Int.ofNat_inj.mp (e.symm.trans two))))),
            fun h => Nat.succ_ne_zero 0 (Nat.succ.inj (Int.ofNat_inj.mp h.left.symm))⟩ with
          | ⟨v, h, va, vx, vd⟩ => forced v h va vx (Or.inr (Or.inr (Or.inr (Or.inl
            (Eq.subst (motive := fun t => Int.lt t Int.zero) vd.symm (.mk 0))))))
        cases.elim (fun h => False.elim (single h.right h.left)) (fun three =>
          have all : AllNonneg env (.cons (X.sub (rest 3)) (.cons (.var 0) .nil)) :=
            ⟨three, (zero_le_iff a).mp first, True.intro⟩
          have result : Or (Eq x (.ofNat 0)) (And (Or (Eq a (.ofNat 0)) (Eq a (.ofNat 1)))
              (Or (Eq x (.ofNat 3)) (Eq x (.ofNat 6)))) :=
            (branch env (X.sub (rest 4)) all (fun all => (branch env (X.sub (rest 7)) all (fun
              all => (second (nonneg env (X.sub (rest 4)) (.close 0 0 (digits 2 10)) _ rfl all)
              (fun six => refute env _ (.close 0 0 (digits 3 101)) rfl (with_same env (s := X) (t
              := rest 6) six all))).elim) (fun all => (branch env (X.sub (rest 6)) all (fun all
              => (branch env ((Expr.var 0).sub (rest 2)) all (fun all => (fourth (nonneg env
              ((Expr.var 0).sub (rest 2)) (.close 0 0 (.cons 1 .nil)) _ rfl all) (nonneg env
              (((rest 2).mul X).sub ((rest 3).mul (rest 2))) (.close 0 0 (digits 4 3100)) _ rfl
              all) (fun five => refute env _ (.close 0 0 (digits 4 1001)) rfl (with_same env (s
              := X) (t := rest 5) five all))).elim) (fun all => (branch env ((Expr.var 0).sub
              (rest 1)) all (fun all => (Or.inr ⟨(Or.inr (equal env (.var 0) (rest 1) _ (.close 0
              0 (digits 2 10)) (.close 0 0 (.cons 1 .nil)) rfl rfl all)), (Or.inr (equal env X
              (rest 6) _ (.close 0 0 (digits 4 1000)) (.close 0 0 (digits 3 100)) rfl rfl
              all))⟩)) (fun all => (Or.inr ⟨(Or.inl (equal env (.var 0) (rest 0) _ (.close 0 0
              (.cons 1 .nil)) (.close 0 0 (digits 7 1000000)) rfl rfl all)), (Or.inr (equal env X
              (rest 6) _ (.close 0 0 (digits 4 1000)) (.close 0 0 (digits 3 100)) rfl rfl
              all))⟩)))))) (fun all => (second (nonneg env (X.sub (rest 4)) (.close 0 0 (digits 3
              100)) _ rfl all) (fun six => refute env _ (.close 0 0 (digits 3 110)) rfl
              (with_same env (s := X) (t := rest 6) six all))).elim))))) (fun all => (branch env
              ((Expr.var 0).sub (rest 2)) all (fun all => (fourth (nonneg env ((Expr.var 0).sub
              (rest 2)) (.close 0 0 (.cons 1 .nil)) _ rfl all) (nonneg env (((rest 2).mul X).sub
              ((rest 3).mul (rest 2))) (.close 0 0 (digits 3 200)) _ rfl all) (fun five => refute
              env _ (.close 1 0 (digits 4 1010)) rfl (with_same env (s := X) (t := rest 5) five
              all))).elim) (fun all => (branch env ((Expr.var 0).sub (rest 1)) all (fun all =>
              (Or.inr ⟨(Or.inr (equal env (.var 0) (rest 1) _ (.close 0 0 (digits 2 10)) (.close
              0 0 (.cons 1 .nil)) rfl rfl all)), (Or.inl (equal env X (rest 3) _ (.close 0 0
              (digits 3 100)) (.close 0 0 (digits 4 1000)) rfl rfl all))⟩)) (fun all => (Or.inr
              ⟨(Or.inl (equal env (.var 0) (rest 0) _ (.close 0 0 (.cons 1 .nil)) (.close 0 0
              (digits 5 10000)) rfl rfl all)), (Or.inl (equal env X (rest 3) _ (.close 0 0
              (digits 3 100)) (.close 0 0 (digits 4 1000)) rfl rfl all))⟩)))))))
          result.elim (fun h => False.elim (Int.not_nonneg_negSucc 2
            (Eq.subst (motive := fun t => (Int.ofNat 3).le t) h three))) (fun h => h))))⟩)
    (fun ⟨first, cases⟩ =>
      And.intro
        ((feasible_iff a x).mpr ⟨first, cases.elim Or.inl (fun h => Or.inr (Or.inr
          (h.right.elim
            (fun h => Eq.subst (motive := fun t => (Int.ofNat 3).le t) h.symm (.mk 0))
            (fun h => Eq.subst (motive := fun t => (Int.ofNat 3).le t) h.symm (.mk 3)))))⟩)
        (fun v h va vx => no_negative v h (cases.elim (fun h => Or.inl (vx.trans h))
          (fun ⟨one, cases⟩ => Or.inr ⟨Eq.subst (motive := fun t => Int.le t Int.one) va.symm
            (one.elim (fun h => Eq.subst (motive := fun t => Int.le t Int.one) h.symm (.mk 1))
              (fun h => Eq.subst (motive := fun t => Int.le t Int.one) h.symm (.mk 0))),
            cases.elim (fun h => Or.inl (vx.trans h)) (fun h => Or.inr (vx.trans h))⟩))))

/-- The admissible vectors of excess three whose first coordinate is at most one. -/
theorem excess_three_iff (v : Vec5) (one : v.a.le Int.one) :
    Iff (And (Admissible v) (Eq v.excess (.ofNat 3))) (And (Int.zero.le v.a)
      (Or (Eq v ⟨v.a, .ofNat 1, .ofNat 0, .ofNat 0, .ofNat 0⟩)
        (Eq v ⟨v.a, .ofNat 0, .ofNat 1, .ofNat 0, .ofNat 0⟩))) :=
  Iff.intro (fun ⟨h, three⟩ => ⟨(zero_le_iff _).mpr h.left,
      let x := Form.variables
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
        (.cons Int.zero (.cons v.excess .nil)))))))
      let X : Expr := .var 6
      let bounded : List Expr := .cons ((Expr.const Int.one).sub x.a) x.conditions
      have base : AllNonneg env bounded := And.intro one ((x.conditions_iff env).mpr h)
      have all : AllNonneg env (same x.excess X (same X (.const (.ofNat 3)) bounded)) :=
        with_same env (s := x.excess) (t := X) rfl
          (with_same env (s := X) (t := .const (.ofNat 3)) three base);
        (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 0 0
          (digits 11 30100101015)) rfl all).elim) (fun all => (branch env (x.d.sub (.const
          (.ofNat 0))) all (fun all => (branch env (x.d.sub (.const (.ofNat 1))) all (fun all =>
          (refute env _ (.close 0 0 (digits 12 305000101004)) rfl all).elim) (fun all => (branch
          env (x.b.sub (.const (.ofNat 1))) all (fun all => (Or.inl (x.certified_eq ⟨x.a, .const
          (.ofNat 1), .const (.ofNat 0), .const (.ofNat 0), .const (.ofNat 0)⟩ env _ all (.cons
          (.close 0 0 .nil) (.cons (.close 0 0 .nil) (.cons (.close 2 0 (digits 16
          3000020001010100)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons (.close 2 0 (digits 11
          50001010403)) (.cons (.close 0 0 (digits 16 1000000000001010)) (.cons (.close 0 0
          (digits 2 10)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 4 1000))
          (.cons (.close 0 0 (digits 11 10000000000)) .nil)))))))))) rfl))) (fun all => (Or.inr
          (x.certified_eq ⟨x.a, .const (.ofNat 0), .const (.ofNat 1), .const (.ofNat 0), .const
          (.ofNat 0)⟩ env _ all (.cons (.close 0 0 .nil) (.cons (.close 0 0 .nil) (.cons (.close
          0 0 (.cons 1 .nil)) (.cons (.close 0 0 (digits 15 100000000001010)) (.cons (.close 2 0
          (digits 15 400010001010001)) (.cons (.close 2 0 (digits 8 10105043)) (.cons (.close 0 0
          (digits 2 10)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 4 1000))
          (.cons (.close 0 0 (digits 11 10000000000)) .nil)))))))))) rfl))))))) (fun all =>
          (branch env (x.b.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 1 0
          (digits 15 300012010101003)) rfl all).elim) (fun all => (branch env (x.c.sub (.const
          (.ofNat 2))) all (fun all => (refute env _ (.close 1 0 (digits 15 500000001010123)) rfl
          all).elim) (fun all => (refute env _ (.close 0 0 (digits 8 10105433)) rfl
          all).elim))))))))⟩)
    (fun ⟨first, cases⟩ =>
      let law := fun v : Vec5 => And (Admissible v) (Eq v.excess (.ofNat 3))
      have a : Int.NonNeg v.a := (zero_le_iff _).mp first
      have a0 := Eq.subst (motive := Int.NonNeg) (Int.add_zero v.a).symm a
      cases.elim
        (fun h => Eq.subst (motive := law) h.symm ⟨⟨a, .mk 0, a0, .mk 1, .mk 1, .mk 1, .mk 0⟩,
          rfl⟩)
        (fun h => Eq.subst (motive := law) h.symm ⟨⟨a, .mk 0, a0, .mk 1, .mk 1, .mk 0, .mk 1⟩,
          rfl⟩))

/-- The admissible vectors of excess six whose first coordinate is at most one. -/
theorem excess_six_iff (v : Vec5) (one : v.a.le Int.one) :
    Iff (And (Admissible v) (Eq v.excess (.ofNat 6))) (And (Int.zero.le v.a)
      (Or (Eq v ⟨v.a, .ofNat 2, .ofNat 0, .ofNat 0, .ofNat 0⟩)
        (Or (Eq v ⟨v.a, .ofNat 1, .ofNat 1, .ofNat 0, .ofNat 0⟩)
          (Eq v ⟨v.a, .ofNat 0, .ofNat 2, .ofNat 0, .ofNat 0⟩)))) :=
  Iff.intro (fun ⟨h, six⟩ => ⟨(zero_le_iff _).mpr h.left,
      let x := Form.variables
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
        (.cons Int.zero (.cons v.excess .nil)))))))
      let X : Expr := .var 6
      let bounded : List Expr := .cons ((Expr.const Int.one).sub x.a) x.conditions
      have base : AllNonneg env bounded := And.intro one ((x.conditions_iff env).mpr h)
      have all : AllNonneg env (same x.excess X (same X (.const (.ofNat 6)) bounded)) :=
        with_same env (s := x.excess) (t := X) rfl
          (with_same env (s := X) (t := .const (.ofNat 6)) six base);
        (branch env ((x.b.add x.c).sub (.const (.ofNat 1))) all (fun all => (branch env ((x.b.add
          x.c).sub (.const (.ofNat 2))) all (fun all => (branch env ((x.b.add x.c).sub (.const
          (.ofNat 3))) all (fun all => (branch env ((x.b.add x.c).sub (.const (.ofNat 4))) all
          (fun all => (refute env _ (.close 1 0 (digits 12 450401010003)) rfl all).elim) (fun all
          => (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 3 0
          (digits 13 4004010100305)) rfl all).elim) (fun all => (branch env (x.d.sub (.const
          (.ofNat 0))) all (fun all => (refute env _ (.close 2 0 (digits 13 5000101003004)) rfl
          all).elim) (fun all => (refute env _ (.close 0 0 (digits 10 1010000354)) rfl
          all).elim))))))) (fun all => (branch env (x.e.sub (.const (.ofNat 1))) all (fun all =>
          (refute env _ (.close 0 0 (digits 12 400401010305)) rfl all).elim) (fun all => (branch
          env (x.b.sub (.const (.ofNat 1))) all (fun all => (branch env (x.b.sub (.const (.ofNat
          2))) all (fun all => (Or.inl (x.certified_eq ⟨x.a, .const (.ofNat 2), .const (.ofNat
          0), .const (.ofNat 0), .const (.ofNat 0)⟩ env _ all (.cons (.close 0 0 .nil) (.cons
          (.close 0 0 .nil) (.cons (.close 3 0 (digits 18 400001000101001000)) (.cons (.close 0 0
          (.cons 1 .nil)) (.cons (.close 0 0 (digits 4 1001)) (.cons (.close 3 0 (digits 18
          400001000101030000)) (.cons (.close 3 0 (digits 13 5000101030000)) (.cons (.close 3 0
          (digits 10 1010003500)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits
          13 1000000000000)) .nil)))))))))) rfl))) (fun all => (Or.inr (Or.inl (x.certified_eq
          ⟨x.a, .const (.ofNat 1), .const (.ofNat 1), .const (.ofNat 0), .const (.ofNat 0)⟩ env _
          all (.cons (.close 0 0 .nil) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (.cons 1
          .nil)) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (digits 4 1010)) (.cons
          (.close 0 0 (digits 5 10001)) (.cons (.close 3 0 (digits 13 5000101030000)) (.cons
          (.close 3 0 (digits 10 1010003500)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0
          0 (digits 13 1000000000000)) .nil)))))))))) rfl)))))) (fun all => (Or.inr (Or.inr
          (x.certified_eq ⟨x.a, .const (.ofNat 0), .const (.ofNat 2), .const (.ofNat 0), .const
          (.ofNat 0)⟩ env _ all (.cons (.close 0 0 .nil) (.cons (.close 0 0 .nil) (.cons (.close
          0 0 (.cons 1 .nil)) (.cons (.close 3 0 (digits 16 4000100010103000)) (.cons (.close 3 0
          (digits 16 4000100010100100)) (.cons (.close 0 0 (digits 4 1001)) (.cons (.close 3 0
          (digits 12 500010103000)) (.cons (.close 3 0 (digits 9 101000350)) (.cons (.close 0 0
          (digits 2 10)) (.cons (.close 0 0 (digits 12 100000000000)) .nil))))))))))
          rfl)))))))))) (fun all => (branch env (x.e.sub (.const (.ofNat 1))) all (fun all =>
          (branch env (x.e.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 2 0
          (digits 12 400401013005)) rfl all).elim) (fun all => (branch env (x.d.sub (.const
          (.ofNat 0))) all (fun all => (refute env _ (.close 1 0 (digits 8 10130504)) rfl
          all).elim) (fun all => (refute env _ (.close 1 0 (digits 9 101003054)) rfl
          all).elim))))) (fun all => (branch env (x.d.sub (.const (.ofNat 1))) all (fun all =>
          (refute env _ (.close 0 0 (digits 11 50001013004)) rfl all).elim) (fun all => (refute
          env _ (.close 2 0 (digits 8 10100354)) rfl all).elim))))))) (fun all => (branch env
          (x.e.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub (.const (.ofNat 2)))
          all (fun all => (refute env _ (.close 3 0 (digits 13 4000000101105)) rfl all).elim)
          (fun all => (branch env (x.d.sub (.const (.ofNat 1))) all (fun all => (refute env _
          (.close 2 0 (digits 13 3000001010504)) rfl all).elim) (fun all => (refute env _ (.close
          0 0 (digits 8 10103054)) rfl all).elim))))) (fun all => (branch env (x.d.sub (.const
          (.ofNat 2))) all (fun all => (refute env _ (.close 1 0 (digits 12 305000101004)) rfl
          all).elim) (fun all => (refute env _ (.close 1 0 (digits 7 1010354)) rfl
          all).elim))))))⟩)
    (fun ⟨first, cases⟩ =>
      let law := fun v : Vec5 => And (Admissible v) (Eq v.excess (.ofNat 6))
      have a : Int.NonNeg v.a := (zero_le_iff _).mp first
      have a0 := Eq.subst (motive := Int.NonNeg) (Int.add_zero v.a).symm a
      cases.elim
        (fun h => Eq.subst (motive := law) h.symm ⟨⟨a, .mk 0, a0, .mk 2, .mk 2, .mk 2, .mk 0⟩,
          rfl⟩)
        (fun h => h.elim
        (fun h => Eq.subst (motive := law) h.symm ⟨⟨a, .mk 0, a0, .mk 2, .mk 2, .mk 1, .mk 1⟩,
          rfl⟩)
        (fun h => Eq.subst (motive := law) h.symm ⟨⟨a, .mk 0, a0, .mk 2, .mk 2, .mk 0, .mk 2⟩,
          rfl⟩)))

end Omega.SevenInequalities
