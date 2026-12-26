/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.SevenInequalities.Basic

/-!
Omega original.

Which negative values of the second, third and fourth coordinate occur in an admissible vector
with prescribed first coordinate `a` and prescribed excess `3(b+c)+4d+5e`.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open LinearCertificate

/-- The excess `3(b+c)+4d+5e` of a vector, its order without the first coordinate. -/
def Vec5.excess (v : Vec5) : Int :=
  ((Int.ofNat 3).mul (v.b.add v.c)).add (((Int.ofNat 4).mul v.d).add ((Int.ofNat 5).mul v.e))

/-- The expression of the excess of a form. -/
def Form.excess (x : Form) : Expr :=
  ((Expr.const (.ofNat 3)).mul (x.b.add x.c)).add
    (((Expr.const (.ofNat 4)).mul x.d).add ((Expr.const (.ofNat 5)).mul x.e))

/-- Some admissible vector has first coordinate `a`, excess `x` and the stated property. -/
def Occurs (a x : Int) (property : Vec5 → Prop) : Prop :=
  Exists (fun v : Vec5 => And (Admissible v) (And (Eq v.a a) (And (Eq v.excess x) (property v))))

/-- Every nonnegative integer is three times a nonnegative integer plus zero, one or two. -/
theorem thirds {n : Int} (h : Int.NonNeg n) : Exists (fun q : Int => And (Int.NonNeg q)
    (Or (Eq n (((Int.ofNat 3).mul q).add (.ofNat 0)))
      (Or (Eq n (((Int.ofNat 3).mul q).add (.ofNat 1)))
        (Eq n (((Int.ofNat 3).mul q).add (.ofNat 2)))))) :=
  let law := fun n q : Int => And (Int.NonNeg q)
    (Or (Eq n (((Int.ofNat 3).mul q).add (.ofNat 0)))
      (Or (Eq n (((Int.ofNat 3).mul q).add (.ofNat 1)))
        (Eq n (((Int.ofNat 3).mul q).add (.ofNat 2)))))
  let next := fun t : Int => t.add Int.one
  let three := (Expr.const (.ofNat 3)).mul
  Int.NonNeg.rec (motive := fun n _ => Exists (law n))
    (Nat.rec (motive := fun n => Exists (law (.ofNat n)))
      ⟨Int.zero, .mk 0, Or.inl rfl⟩
      (fun _ ⟨q, hq, h⟩ =>
        let env := values (.cons q .nil)
        h.elim
          (fun h => ⟨q, hq, Or.inr (Or.inl ((congrArg next h).trans
            (Expr.certify env (((three (.var 0)).add (.const (.ofNat 0))).add (.const Int.one))
              ((three (.var 0)).add (.const (.ofNat 1))) rfl)))⟩)
          (fun h => h.elim
            (fun h => ⟨q, hq, Or.inr (Or.inr ((congrArg next h).trans
              (Expr.certify env (((three (.var 0)).add (.const (.ofNat 1))).add (.const Int.one))
                ((three (.var 0)).add (.const (.ofNat 2))) rfl)))⟩)
            (fun h => ⟨q.add Int.one, Int.nonneg_add hq (.mk 1),
              Or.inl ((congrArg next h).trans
                (Expr.certify env
                  (((three (.var 0)).add (.const (.ofNat 2))).add (.const Int.one))
                  ((three ((Expr.var 0).add (.const Int.one))).add (.const (.ofNat 0)))
                  rfl))⟩)))) h

/-- Every nonnegative integer is twice a nonnegative integer plus zero or one. -/
theorem halves {n : Int} (h : Int.NonNeg n) : Exists (fun q : Int => And (Int.NonNeg q)
    (Or (Eq n (((Int.ofNat 2).mul q).add (.ofNat 0)))
      (Eq n (((Int.ofNat 2).mul q).add (.ofNat 1))))) :=
  let law := fun n q : Int => And (Int.NonNeg q)
    (Or (Eq n (((Int.ofNat 2).mul q).add (.ofNat 0)))
      (Eq n (((Int.ofNat 2).mul q).add (.ofNat 1))))
  let next := fun t : Int => t.add Int.one
  let two := (Expr.const (.ofNat 2)).mul
  Int.NonNeg.rec (motive := fun n _ => Exists (law n))
    (Nat.rec (motive := fun n => Exists (law (.ofNat n)))
      ⟨Int.zero, .mk 0, Or.inl rfl⟩
      (fun _ ⟨q, hq, h⟩ =>
        let env := values (.cons q .nil)
        h.elim
          (fun h => ⟨q, hq, Or.inr ((congrArg next h).trans
            (Expr.certify env (((two (.var 0)).add (.const (.ofNat 0))).add (.const Int.one))
              ((two (.var 0)).add (.const (.ofNat 1))) rfl))⟩)
          (fun h => ⟨q.add Int.one, Int.nonneg_add hq (.mk 1),
            Or.inl ((congrArg next h).trans
              (Expr.certify env (((two (.var 0)).add (.const (.ofNat 1))).add (.const Int.one))
                ((two ((Expr.var 0).add (.const Int.one))).add (.const (.ofNat 0))) rfl))⟩)))
    h

/-- Two integers are equal, as a pair of expressions with nonnegative values. -/
def same (s t : Expr) (hs : List Expr) : List Expr := .cons (t.sub s) (.cons (s.sub t) hs)

/-- An equality of values extends the list of nonnegative hypotheses by both differences. -/
theorem with_same (v : Nat → Int) {s t : Expr} {hs : List Expr}
    (h : Eq (s.eval v) (t.eval v)) (all : AllNonneg v hs) : AllNonneg v (same s t hs) :=
  And.intro (Int.le_of_eq h) (And.intro (Int.le_of_eq h.symm) all)

/-- The variable that holds the prescribed excess. -/
def excessVariable : Expr := .var 6

/-- Certificates for the seven conditions and for the prescribed excess of a form. -/
theorem found (env : Nat → Int) (y : Form) (hs : List Expr) (all : AllNonneg env hs)
    (certificates : List Certificate)
    (ok : Eq (checkAll (.cons y.a (.cons y.e (.cons (y.a.add y.d) (.cons (y.b.add y.c)
      (.cons ((y.b.add y.c).add y.d) (.cons ((y.b.add y.d).add y.e)
        (.cons ((y.c.add y.d).add y.e) (.cons (excessVariable.sub y.excess)
          (.cons (y.excess.sub excessVariable) .nil))))))))) certificates hs) Bool.true) :
    And (Admissible (y.eval env)) (Eq (y.eval env).excess (env 6)) :=
  match all_nonneg env hs all _ certificates ok with
  | ⟨h0, h1, h2, h3, h4, h5, h6, low, high, _⟩ =>
    ⟨⟨h0, h1, h2, h3, h4, h5, h6⟩, Int.le_antisymm low high⟩

/-- The values of the second and third coordinate can be exchanged. -/
theorem admissible_swap {v : Vec5} (h : Admissible v) : Admissible ⟨v.a, v.c, v.b, v.d, v.e⟩ :=
  let x := Form.variables
  let y : Form := ⟨x.a, x.c, x.b, x.d, x.e⟩
  (y.conditions_iff v.values).mp (all_nonneg v.values x.conditions
    ((x.conditions_iff v.values).mpr h) y.conditions
    (.cons (.close 0 0 (.cons 1 .nil)) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0
      (digits 3 100)) (.cons (.close 0 0 (digits 4 1000)) (.cons (.close 0 0 (digits 5 10000))
      (.cons (.close 0 0 (digits 7 1000000)) (.cons (.close 0 0 (digits 6 100000)) .nil))))))) rfl)

/-- For `p ≥ 1`, some admissible vector has first coordinate `a`, excess `x` and second coordinate
`-p` exactly when `a ≥ 0`, `x ≥ 4p` and not both `p = 1` and `x = 6`. -/
theorem second_eq_neg_iff (a p x : Int) (positive : Int.one.le p) :
    Iff (Occurs a x (fun v => Eq v.b p.neg))
      (And (Int.zero.le a) (And (((Int.ofNat 4).mul p).le x)
        (Not (And (Eq p Int.one) (Eq x (.ofNat 6)))))) :=
  Iff.intro
    (fun ⟨v, h, first, excess, second⟩ =>
      let x' := Form.variables
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
        (.cons p (.cons x .nil)))))))
      let hs := same x'.b (Expr.var 5).neg (same x'.excess (.var 6) x'.conditions)
      have all : AllNonneg env hs := with_same env second (with_same env excess
        ((x'.conditions_iff env).mpr h))
      ⟨Eq.subst (motive := fun t => Int.zero.le t) first ((zero_le_iff _).mpr h.left),
        (match all_nonneg env hs all (.cons ((Expr.var 6).sub ((Expr.const (.ofNat 4)).mul
            (.var 5))) .nil)
          (.cons (.close 0 0 (digits 10 4030100104)) .nil) rfl with
        | ⟨h, _⟩ => h),
        fun ⟨one, six⟩ =>
          have all : AllNonneg env (same (.var 5) (.const Int.one) (same (.var 6)
            (.const (.ofNat 6)) hs)) := with_same env one (with_same env six all)
          let x := x'
          (branch env (x.c.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 0 0
            (digits 15 400010010101103)) rfl all).elim) (fun all => (branch env (x.d.sub (.const
            (.ofNat 1))) all (fun all => (branch env (x.d.sub (.const (.ofNat 2))) all (fun all
            => (refute env _ (.close 1 0 (digits 15 305001000100004)) rfl all).elim) (fun all =>
            (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 2 0
            (digits 16 3000010001000405)) rfl all).elim) (fun all => (refute env _ (.close 1 0
            (digits 12 100310303045)) rfl all).elim))))) (fun all => (branch env (x.e.sub (.const
            (.ofNat 2))) all (fun all => (refute env _ (.close 3 0 (digits 16 4000001010110105))
            rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits 11 10031030345)) rfl
            all).elim))))))⟩)
    (fun ⟨first, bound, gap⟩ =>
      match thirds bound with
      | ⟨q, hq, cases⟩ =>
        let env := values (.cons a (.cons q (.cons Int.zero (.cons Int.zero (.cons Int.zero
          (.cons p (.cons x .nil)))))))
        let x' : Expr := .var 6
        let p' : Expr := .var 5
        let q' : Expr := .var 1
        let excess := x'.sub ((Expr.const (.ofNat 4)).mul p')
        let part := fun r : Nat => ((Expr.const (.ofNat 3)).mul q').add (.const (.ofNat r))
        let base : List Expr := .cons (p'.sub (.const Int.one)) (.cons excess
          (.cons (.var 0) .nil))
        have basic : AllNonneg env base := ⟨positive, bound, (zero_le_iff _).mp first, True.intro⟩
        let rest := fun r : Nat => Expr.const (.ofNat r)
        have known : AllNonneg env (.cons q' base) := And.intro hq basic
        let y := fun r : Nat => Form.mk (.var 0) p'.neg (p'.add q') (p'.sub (rest r)) (rest r)
        cases.elim
          (fun h => have all := with_same env (s := excess) (t := part 0) h known
            (have result :=
              (found env (y 0) _ all (.cons (.close 0 0 (digits 6 100000)) (.cons (.close 0 0
                .nil) (.cons (.close 0 1 (digits 6 101000)) (.cons (.close 0 0 (digits 3 100))
                (.cons (.close 0 1 (digits 4 1100)) (.cons (.close 0 0 .nil) (.cons (.close 0 2
                (digits 4 2100)) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons 1
                .nil)) .nil))))))))) rfl);
              ⟨_, result.left, rfl, result.right, rfl⟩))
          (fun h => h.elim
          (fun h => have all := with_same env (s := excess) (t := part 1) h known
            (have result :=
              (found env (y 1) _ all (.cons (.close 0 0 (digits 6 100000)) (.cons (.close 0 1
                .nil) (.cons (.close 0 0 (digits 6 101000)) (.cons (.close 0 0 (digits 3 100))
                (.cons (.close 0 0 (digits 4 1100)) (.cons (.close 0 0 .nil) (.cons (.close 0 2
                (digits 4 2100)) (.cons (.close 0 0 (digits 2 10)) (.cons (.close 0 0 (.cons 1
                .nil)) .nil))))))))) rfl);
              ⟨_, result.left, rfl, result.right, rfl⟩))
          (fun h => have all := with_same env (s := excess) (t := part 2) h known
            branch env (p'.sub (rest 2)) all
              (fun all => (have result :=
              (found env (y 2) _ all (.cons (.close 0 0 (digits 7 1000000)) (.cons (.close 0 2
                .nil) (.cons (.close 0 0 (digits 7 1000001)) (.cons (.close 0 0 (digits 4 1000))
                (.cons (.close 0 0 (digits 4 1001)) (.cons (.close 0 0 .nil) (.cons (.close 0 2
                (digits 5 21000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2
                10)) .nil))))))))) rfl);
              ⟨_, result.left, rfl, result.right, rfl⟩))
              (fun small =>
                have one : Eq p Int.one := equal env p' (.const Int.one) _
                  (.close 0 0 (.cons 1 .nil)) (.close 0 0 (digits 5 10000)) rfl rfl small
                branch env (q'.sub (.const Int.one)) all
                  (fun all =>
                    have all := with_same env (s := p') (t := .const Int.one) one all
                    (have result :=
                      (found env ⟨.var 0, p'.neg, q', rest 1, rest 1⟩ _ all (.cons (.close 0 0
                        (digits 9 100000000)) (.cons (.close 0 1 .nil) (.cons (.close 0 1 (digits
                        9 100000000)) (.cons (.close 0 0 (digits 3 101)) (.cons (.close 0 0
                        (digits 6 100001)) (.cons (.close 0 1 (.cons 1 .nil)) (.cons (.close 2 4
                        (digits 8 10001000)) (.cons (.close 0 0 (digits 5 10070)) (.cons (.close
                        0 0 (digits 4 1007)) .nil))))))))) rfl);
                      ⟨_, result.left, rfl, result.right, rfl⟩))
                  (fun none => False.elim (gap ⟨one, equal env x' (.const (.ofNat 6)) _
                    (.close 0 0 (digits 4 1304)) (.close 0 0 (digits 6 310040))
                    rfl rfl (with_same env (s := p') (t := .const Int.one) one none)⟩)))))
          )

/-- The exchange of the second and third coordinate keeps the excess. -/
theorem excess_swap (v : Vec5) : Eq (Vec5.mk v.a v.c v.b v.d v.e).excess v.excess :=
  congrArg (fun t : Int => ((Int.ofNat 3).mul t).add
    (((Int.ofNat 4).mul v.d).add ((Int.ofNat 5).mul v.e))) (Int.add_comm v.c v.b)

/-- For `p ≥ 1`, some admissible vector has first coordinate `a`, excess `x` and third coordinate
`-p` exactly when `a ≥ 0`, `x ≥ 4p` and not both `p = 1` and `x = 6`. -/
theorem third_eq_neg_iff (a p x : Int) (positive : Int.one.le p) :
    Iff (Occurs a x (fun v => Eq v.c p.neg))
      (And (Int.zero.le a) (And (((Int.ofNat 4).mul p).le x)
        (Not (And (Eq p Int.one) (Eq x (.ofNat 6)))))) :=
  Iff.trans
    (Iff.intro
      (fun ⟨v, h, first, excess, third⟩ =>
        ⟨⟨v.a, v.c, v.b, v.d, v.e⟩, admissible_swap h, first, (excess_swap v).trans excess, third⟩)
      (fun ⟨v, h, first, excess, second⟩ =>
        ⟨⟨v.a, v.c, v.b, v.d, v.e⟩, admissible_swap h, first, (excess_swap v).trans excess,
          second⟩))
    (second_eq_neg_iff a p x positive)

/-- For `k ≥ 1`, some admissible vector has first coordinate `a`, excess `x` and fourth coordinate
`-k` exactly when `a ≥ k` and `2x ≥ 3k`, except for `k = 1` with `x = 3` or `x = 6` and for
`k = 2` with `x = 5`. -/
theorem fourth_eq_neg_iff (a k x : Int) (positive : Int.one.le k) :
    Iff (Occurs a x (fun v => Eq v.d k.neg))
      (And (k.le a) (And (((Int.ofNat 3).mul k).le ((Int.ofNat 2).mul x))
        (And (Not (And (Eq k Int.one) (Or (Eq x (.ofNat 3)) (Eq x (.ofNat 6)))))
          (Not (And (Eq k (.ofNat 2)) (Eq x (.ofNat 5))))))) :=
  Iff.intro
    (fun ⟨v, h, first, excess, fourth⟩ =>
      let x' := Form.variables
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
        (.cons k (.cons x .nil)))))))
      let hs := same x'.d (Expr.var 5).neg (same x'.excess (.var 6) x'.conditions)
      have all : AllNonneg env hs := with_same env fourth (with_same env excess
        ((x'.conditions_iff env).mpr h))
      let goals : List Expr := .cons (x'.a.sub (.var 5)) (.cons
        (((Expr.const (.ofNat 2)).mul (.var 6)).sub ((Expr.const (.ofNat 3)).mul (.var 5))) .nil)
      have clash := fun (m n : Nat) (one : Eq k (.ofNat m)) (six : Eq x (.ofNat n)) =>
        with_same env (s := .var 5) (t := .const (.ofNat m)) one
          (with_same env (s := .var 6) (t := .const (.ofNat n)) six all)
      match all_nonneg env hs all goals
        (.cons (.close 0 0 (digits 7 1000001)) (.cons (.close 0 0 (digits 11 55100000203)) .nil))
        rfl with
      | ⟨low, bound, _⟩ =>
        ⟨Eq.subst (motive := fun t => k.le t) first low, bound,
          fun ⟨one, cases⟩ => cases.elim
            (fun three => have all := clash 1 3 one three
              let x := x'
              (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (refute env _ (.close 0 0
                (digits 14 30000011001015)) rfl all).elim) (fun all => (branch env (x.b.sub
                (.const (.ofNat 2))) all (fun all => (refute env _ (.close 1 0 (digits 17
                30000200110010103)) rfl all).elim) (fun all => (branch env (x.c.sub (.const
                (.ofNat 2))) all (fun all => (refute env _ (.close 1 0 (digits 17
                50000001010110023)) rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits
                11 10041040533)) rfl all).elim)))))))
            (fun six => have all := clash 1 6 one six
              let x := x'
              (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub
                (.const (.ofNat 2))) all (fun all => (refute env _ (.close 2 0 (digits 15
                300000110010105)) rfl all).elim) (fun all => (branch env (x.b.sub (.const (.ofNat
                1))) all (fun all => (branch env (x.b.sub (.const (.ofNat 2))) all (fun all =>
                (refute env _ (.close 0 0 (digits 19 3000000011001012003)) rfl all).elim) (fun
                all => (branch env (x.c.sub (.const (.ofNat 1))) all (fun all => (refute env _
                (.close 0 0 (digits 12 140010450303)) rfl all).elim) (fun all => (refute env _
                (.close 1 0 (digits 13 1004104005033)) rfl all).elim))))) (fun all => (branch env
                (x.c.sub (.const (.ofNat 2))) all (fun all => (refute env _ (.close 0 0 (digits
                18 400000010001001013)) rfl all).elim) (fun all => (refute env _ (.close 1 0
                (digits 12 100410400533)) rfl all).elim))))))) (fun all => (branch env (x.b.sub
                (.const (.ofNat 2))) all (fun all => (branch env (x.b.sub (.const (.ofNat 3)))
                all (fun all => (refute env _ (.close 1 0 (digits 18 300002001100101003)) rfl
                all).elim) (fun all => (branch env (x.c.sub (.const (.ofNat 2))) all (fun all =>
                (refute env _ (.close 1 0 (digits 14 50014001040303)) rfl all).elim) (fun all =>
                (refute env _ (.close 0 0 (digits 12 100410405033)) rfl all).elim))))) (fun all
                => (branch env (x.c.sub (.const (.ofNat 3))) all (fun all => (refute env _
                (.close 1 0 (digits 17 50000001010110023)) rfl all).elim) (fun all => (refute env
                _ (.close 0 0 (digits 11 10041040533)) rfl all).elim))))))),
          fun ⟨two, five⟩ => have all := clash 2 5 two five
            let x := x'
            (branch env (x.e.sub (.const (.ofNat 1))) all (fun all => (branch env (x.e.sub
              (.const (.ofNat 2))) all (fun all => (refute env _ (.close 2 0 (digits 15
              300000110010105)) rfl all).elim) (fun all => (branch env (x.b.sub (.const (.ofNat
              2))) all (fun all => (refute env _ (.close 0 0 (digits 18 300000001100101203)) rfl
              all).elim) (fun all => (branch env (x.c.sub (.const (.ofNat 2))) all (fun all =>
              (refute env _ (.close 0 0 (digits 18 500000010101100023)) rfl all).elim) (fun all
              => (refute env _ (.close 1 0 (digits 12 100410400533)) rfl all).elim))))))) (fun
              all => (branch env (x.b.sub (.const (.ofNat 3))) all (fun all => (refute env _
              (.close 1 0 (digits 17 30000200110010103)) rfl all).elim) (fun all => (branch env
              (x.c.sub (.const (.ofNat 3))) all (fun all => (refute env _ (.close 1 0 (digits 17
              50000001010110023)) rfl all).elim) (fun all => (refute env _ (.close 0 0 (digits 11
              10041040533)) rfl all).elim))))))⟩)
    (fun ⟨first, bound, gap1, gap2⟩ =>
      have kn : Int.NonNeg k := Eq.subst (motive := Int.NonNeg) (Int.sub_add_cancel k Int.one)
        (Int.nonneg_add positive (.mk 1))
      match halves kn with
      | ⟨h, hh, cases⟩ =>
        let env := values (.cons a (.cons Int.zero (.cons h (.cons Int.zero (.cons Int.zero
          (.cons k (.cons x .nil)))))))
        let q' : Expr := .var 1
        let h' : Expr := .var 2
        let k' : Expr := .var 5
        let x' : Expr := .var 6
        let rest := fun r : Nat => Expr.const (.ofNat r)
        let bound' := ((Expr.const (.ofNat 2)).mul x').sub ((Expr.const (.ofNat 3)).mul k')
        let need := x'.sub (((Expr.const (.ofNat 2)).mul k').sub h')
        let twice := fun r : Nat => ((Expr.const (.ofNat 2)).mul h').add (rest r)
        let part := fun r : Nat => ((Expr.const (.ofNat 3)).mul q').add (rest r)
        cases.elim
        (fun half =>
        have all : AllNonneg env (same k' (twice 0) (.cons h' (.cons ((Expr.var 0).sub k')
          (.cons bound' (.cons (k'.sub (rest 1)) .nil))))) := with_same env (s := k')
          (t := twice 0) half ⟨hh, first, bound, positive, True.intro⟩
        have enough := nonneg env need
          (.close 1 0 (digits 5 10001)) _ rfl all
        match thirds enough with
        | ⟨q, hq, cases⟩ =>
        let env := values (.cons a (.cons q (.cons h (.cons Int.zero (.cons Int.zero
          (.cons k (.cons x .nil)))))))
        let basic : List Expr := .cons q' (same k' (twice 0) (.cons h'
          (.cons ((Expr.var 0).sub k') (.cons (k'.sub (rest 1)) .nil))))
        let tail : List Expr := .cons h' (.cons ((Expr.var 0).sub k')
          (.cons (k'.sub (rest 1)) .nil))
        have tail_all : AllNonneg env tail := ⟨hh, first, positive, True.intro⟩
        have basic_all : AllNonneg env basic := And.intro hq
          (with_same env (s := k') (t := twice 0) half tail_all)
        cases.elim (fun h => have all := with_same env (s := need) (t := part 0) h basic_all
            (branch env (h'.sub (rest 0)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 0)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              0)))).add q').sub k').add (h'.sub (rest 0)), k'.neg, (h'.sub (rest 0))⟩ _ all
              (.cons (.close 0 0 (digits 8 10100002)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 0 (digits 6 201002)) (.cons
              (.close 0 0 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (refute
              env _ (.close 0 0 (digits 7 1000001)) rfl all).elim)))
          (fun h => h.elim
          (fun h => have all := with_same env (s := need) (t := part 1) h basic_all
            (branch env (h'.sub (rest 1)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 1)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              1)))).add q').sub k').add (h'.sub (rest 1)), k'.neg, (h'.sub (rest 1))⟩ _ all
              (.cons (.close 0 0 (digits 8 12100000)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 2 (digits 7 2201000)) (.cons
              (.close 0 2 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (refute
              env _ (.close 0 0 (digits 9 100010002)) rfl all).elim)))
          (fun h => have all := with_same env (s := need) (t := part 2) h basic_all
            (branch env (h'.sub (rest 2)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 2)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              2)))).add q').sub k').add (h'.sub (rest 2)), k'.neg, (h'.sub (rest 2))⟩ _ all
              (.cons (.close 0 0 (digits 8 12100000)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 4 (digits 7 2201000)) (.cons
              (.close 0 4 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (branch
              env (h'.sub (rest 1)) all (fun all => (branch env (q'.sub (rest 1)) all (fun all =>
              (have result := (found env ⟨.var 0, k'.sub (rest 2), ((q'.add (rest 1)).sub k').add
              (rest 2), k'.neg, (rest 2)⟩ _ all (.cons (.close 0 0 (digits 10 1210000000)) (.cons
              (.close 0 0 (digits 9 200000200)) (.cons (.close 0 0 (digits 10 1000000000)) (.cons
              (.close 0 0 (digits 9 100100100)) (.cons (.close 0 0 (digits 7 1000201)) (.cons
              (.close 0 0 .nil) (.cons (.close 0 0 (digits 9 102100500)) (.cons (.close 0 0
              (.cons 0 (.cons 11 (.cons 0 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 6
              .nil))))))))) (.cons (.close 0 0 (.cons 0 (.cons 0 (.cons 11 (.cons 1 (.cons 0
              (.cons 0 (.cons 6 .nil)))))))) .nil))))))))) rfl); ⟨_, result.left, rfl,
              result.right, rfl⟩)) (fun all => False.elim (gap2 ⟨(equal env k' (.const (.ofNat
              2)) _ (.close 0 0 (digits 7 1000200)) (.close 0 0 (digits 8 10000020)) rfl rfl
              all), (equal env x' (.const (.ofNat 5)) _ (.close 0 0 (digits 7 2001303)) (.close 0
              0 (digits 8 20310030)) rfl rfl all)⟩)))) (fun all => (refute env _ (.close 0 0
              (digits 10 1000100002)) rfl all).elim)))))))
        (fun half =>
        have all : AllNonneg env (same k' (twice 1) (.cons h' (.cons ((Expr.var 0).sub k')
          (.cons bound' (.cons (k'.sub (rest 1)) .nil))))) := with_same env (s := k')
          (t := twice 1) half ⟨hh, first, bound, positive, True.intro⟩
        have enough := nonneg env need
          (.split need (.close 0 0 (.cons 1 .nil)) (.close 0 0 (digits 6 100011))) _ rfl all
        match thirds enough with
        | ⟨q, hq, cases⟩ =>
        let env := values (.cons a (.cons q (.cons h (.cons Int.zero (.cons Int.zero
          (.cons k (.cons x .nil)))))))
        let basic : List Expr := .cons q' (same k' (twice 1) (.cons h'
          (.cons ((Expr.var 0).sub k') (.cons (k'.sub (rest 1)) .nil))))
        let tail : List Expr := .cons h' (.cons ((Expr.var 0).sub k')
          (.cons (k'.sub (rest 1)) .nil))
        have tail_all : AllNonneg env tail := ⟨hh, first, positive, True.intro⟩
        have basic_all : AllNonneg env basic := And.intro hq
          (with_same env (s := k') (t := twice 1) half tail_all)
        cases.elim (fun h => have all := with_same env (s := need) (t := part 0) h basic_all
            (branch env (h'.sub (rest 0)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 0)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              0)))).add q').sub k').add (h'.sub (rest 0)), k'.neg, (h'.sub (rest 0))⟩ _ all
              (.cons (.close 0 1 (digits 8 10100002)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 2 (digits 6 201002)) (.cons
              (.close 0 1 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (refute
              env _ (.close 0 0 (digits 7 1000001)) rfl all).elim)))
          (fun h => h.elim
          (fun h => have all := with_same env (s := need) (t := part 1) h basic_all
            (branch env (h'.sub (rest 1)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 1)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              1)))).add q').sub k').add (h'.sub (rest 1)), k'.neg, (h'.sub (rest 1))⟩ _ all
              (.cons (.close 0 1 (digits 8 12100000)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 6 (digits 6 201002)) (.cons
              (.close 0 3 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (branch
              env (q'.sub (rest 2)) all (fun all => (have result := (found env ⟨.var 0, k'.sub
              (rest 2), ((q'.sub (rest 1)).sub k').add (rest 2), k'.neg, (rest 2)⟩ _ all (.cons
              (.close 0 1 (digits 9 121000000)) (.cons (.close 0 2 .nil) (.cons (.close 0 0
              (digits 9 100000000)) (.cons (.close 1 0 (digits 5 10001)) (.cons (.close 0 0
              (digits 6 100021)) (.cons (.close 0 0 .nil) (.cons (.close 0 1 (digits 6 210040))
              (.cons (.close 0 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 6
              (.cons 11 .nil))))))))) (.cons (.close 0 0 (.cons 0 (.cons 11 (.cons 1 (.cons 0
              (.cons 0 (.cons 6 .nil))))))) .nil))))))))) rfl); ⟨_, result.left, rfl,
              result.right, rfl⟩)) (fun all => (branch env (q'.sub (rest 1)) all (fun all =>
              False.elim (gap1 ⟨(equal env k' (.const (.ofNat 1)) _ (.close 0 0 (digits 7
              1000200)) (.close 0 0 (digits 9 210000000)) rfl rfl all), Or.inr (equal env x'
              (.const (.ofNat 6)) _ (.close 0 0 (digits 7 2001330)) (.close 0 0 (digits 9
              320010003)) rfl rfl all)⟩)) (fun all => False.elim (gap1 ⟨(equal env k' (.const
              (.ofNat 1)) _ (.close 0 0 (digits 7 1000200)) (.close 0 0 (digits 9 210000000)) rfl
              rfl all), Or.inl (equal env x' (.const (.ofNat 3)) _ (.close 0 0 (digits 7
              2001303)) (.close 0 0 (digits 9 320310000)) rfl rfl all)⟩))))))))
          (fun h => have all := with_same env (s := need) (t := part 2) h basic_all
            (branch env (h'.sub (rest 2)) all (fun all => (have result := (found env ⟨.var 0,
              k'.sub (h'.sub (rest 2)), ((((Expr.const (.ofNat 2)).mul (k'.sub (h'.sub (rest
              2)))).add q').sub k').add (h'.sub (rest 2)), k'.neg, (h'.sub (rest 2))⟩ _ all
              (.cons (.close 0 1 (digits 8 12100000)) (.cons (.close 0 0 (.cons 1 .nil)) (.cons
              (.close 0 0 (digits 8 10000000)) (.cons (.close 0 10 (digits 6 201002)) (.cons
              (.close 0 5 (digits 6 101000)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              4 1000)) (.cons (.close 0 0 (digits 3 100)) (.cons (.close 0 0 (digits 2 10))
              .nil))))))))) rfl); ⟨_, result.left, rfl, result.right, rfl⟩)) (fun all => (branch
              env (h'.sub (rest 1)) all (fun all => (have result := (found env ⟨.var 0, k'.sub
              (rest 2), ((q'.add (rest 3)).sub k').add (rest 2), k'.neg, (rest 2)⟩ _ all (.cons
              (.close 0 0 (digits 9 131000010)) (.cons (.close 0 0 (digits 8 20000020)) (.cons
              (.close 0 0 (digits 9 100000000)) (.cons (.close 0 0 (digits 8 30010030)) (.cons
              (.close 0 0 (digits 6 110020)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits
              8 10210050)) (.cons (.close 0 0 (.cons 11 (.cons 0 (.cons 0 (.cons 1 (.cons 0
              (.cons 0 (.cons 6 .nil)))))))) (.cons (.close 0 0 (.cons 0 (.cons 11 (.cons 1
              (.cons 0 (.cons 0 (.cons 6 .nil))))))) .nil))))))))) rfl); ⟨_, result.left, rfl,
              result.right, rfl⟩)) (fun all => (have result := (found env ⟨.var 0, k'.sub (rest
              1), ((q'.add (rest 1)).sub k').add (rest 1), k'.neg, (rest 1)⟩ _ all (.cons (.close
              0 0 (digits 9 131000010)) (.cons (.close 0 0 (digits 8 10000010)) (.cons (.close 0
              0 (digits 9 100000000)) (.cons (.close 0 0 (digits 8 10010010)) (.cons (.close 0 0
              (digits 6 110002)) (.cons (.close 0 0 .nil) (.cons (.close 0 0 (digits 6 210013))
              (.cons (.close 0 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1 (.cons 0 (.cons 0 (.cons 6
              (.cons 11 .nil))))))))) (.cons (.close 0 0 (.cons 11 (.cons 0 (.cons 1 (.cons 0
              (.cons 0 (.cons 6 .nil))))))) .nil))))))))) rfl); ⟨_, result.left, rfl,
              result.right, rfl⟩)))))))))

end Omega.SevenInequalities
