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

The integer span of the eight cyclic rows of the table, the rational vectors all of whose cyclic
readings are integers, and the eight-tuples of integers that occur as cyclic readings.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- The first eight rows of the table are the cyclic ones. -/
def Cyclic (i : Index) : Prop :=
  Index.rec True True True True True True True True False False False False False False False
    False False i

/-- The integer combination of the eight cyclic rows with the given coefficients. -/
def cyclicCombination (k : Index → Int) : Vec5 :=
  let sum := fun f : Index → Int => (f .i1).add ((f .i2).add ((f .i3).add ((f .i4).add
    ((f .i5).add ((f .i6).add ((f .i7).add (f .i8)))))))
  ⟨sum (fun i => (k i).mul (row i).a), sum (fun i => (k i).mul (row i).b),
    sum (fun i => (k i).mul (row i).c), sum (fun i => (k i).mul (row i).d),
    sum (fun i => (k i).mul (row i).e)⟩

private def indexValues (f : Index → Int) : Nat → Int :=
  values (.cons (f .i1) (.cons (f .i2) (.cons (f .i3) (.cons (f .i4) (.cons (f .i5)
    (.cons (f .i6) (.cons (f .i7) (.cons (f .i8) .nil))))))))

private def indexVariable (i : Index) : Expr :=
  Index.rec (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) (.var 7)
    (.var 0) (.var 0) (.var 0) (.var 0) (.var 0) (.var 0) (.var 0) (.var 0) (.var 0) i

private def combinationForm (k : Index → Expr) : Form :=
  let sum := fun f : Index → Expr => (f .i1).add ((f .i2).add ((f .i3).add ((f .i4).add
    ((f .i5).add ((f .i6).add ((f .i7).add (f .i8)))))))
  let r := fun i => Form.constant (row i)
  ⟨sum (fun i => (k i).mul (r i).a), sum (fun i => (k i).mul (r i).b),
    sum (fun i => (k i).mul (r i).c), sum (fun i => (k i).mul (r i).d),
    sum (fun i => (k i).mul (r i).e)⟩

private def twice (e : Expr) : Expr := (Expr.const (.ofNat 2)).mul e

private theorem cancel_two {a b : Int} (h : Eq ((Int.ofNat 2).mul a) ((Int.ofNat 2).mul b)) :
    Eq a b :=
  let env := values (.cons a (.cons b .nil))
  have all : AllNonneg env (same (twice (.var 0)) (twice (.var 1)) .nil) :=
    with_same env (s := twice (.var 0)) (t := twice (.var 1)) h True.intro
  equal env (.var 0) (.var 1) _ (.close 1 0 (.cons 1 .nil)) (.close 1 0 (digits 2 10)) rfl rfl all

private theorem add_sub_first (s t : Int) : Eq ((s.add t).sub s) t :=
  let env := values (.cons s (.cons t .nil))
  Expr.certify env (((Expr.var 0).add (.var 1)).sub (.var 0)) (.var 1) rfl

/-- The integer span of the eight cyclic rows consists of the integer vectors for which the sum of
the first, second, third and fifth coordinate is even. -/
theorem cyclic_span_iff (v : Vec5) :
    Iff (Exists (fun k : Index → Int => Eq v (cyclicCombination k)))
      (Exists (fun k : Int => Eq (((v.a.add v.b).add v.c).add v.e) ((Int.ofNat 2).mul k))) :=
  Iff.intro
    (fun ⟨k, h⟩ =>
      let env := indexValues k
      let y := combinationForm indexVariable
      let n := fun (c : Nat) (i : Index) => (Expr.const (.ofNat c)).mul (indexVariable i)
      let half := (n 6 .i1).add ((n 3 .i2).add ((n 3 .i3).add ((n 2 .i4).add ((n 2 .i5).add
        ((n 2 .i6).add ((n 1 .i7).add (n 1 .i8)))))))
      ⟨half.eval env, (congrArg (fun v : Vec5 => ((v.a.add v.b).add v.c).add v.e) h).trans
        (Expr.certify env (((y.a.add y.b).add y.c).add y.e) (twice half) rfl)⟩)
    (fun ⟨k, h⟩ =>
      let env := values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons k .nil)))))
      let a : Expr := .var 0
      let b : Expr := .var 1
      let c : Expr := .var 2
      let d : Expr := .var 3
      let half := ((Expr.var 4).sub b).sub c
      let zero : Expr := .const Int.zero
      let weight : Index → Expr := Index.rec zero half zero zero
        ((((b.add c).sub d).sub (twice a)).add (twice half)) (a.sub half)
        (((a.add d).sub c).sub (twice half)) (((a.add d).sub b).sub (twice half))
        zero zero zero zero zero zero zero zero zero
      let last := (twice (.var 4)).sub ((a.add b).add c)
      let y := combinationForm weight
      have fifth : Eq v.e (last.eval env) := (add_sub_first _ _).symm.trans
        (congrArg (fun t : Int => t.sub ((v.a.add v.b).add v.c)) h)
      ⟨fun i => (weight i).eval env, Vec5.ext (Expr.certify env a y.a rfl)
        (Expr.certify env b y.b rfl) (Expr.certify env c y.c rfl) (Expr.certify env d y.d rfl)
        (fifth.trans (Expr.certify env last y.e rfl))⟩)

/-- The readings of the vector `(1, 1, 1, 0, 1)` on the cyclic rows are twice the numbers
`6, 3, 3, 2, 2, 2, 1, 1`, so its half has integer cyclic readings. -/
theorem half_vector_readings :
    And (Eq ((row .i1).dot (.ofNat 1 1 1 0 1)) (.ofNat 12))
      (And (Eq ((row .i2).dot (.ofNat 1 1 1 0 1)) (.ofNat 6))
        (And (Eq ((row .i3).dot (.ofNat 1 1 1 0 1)) (.ofNat 6))
          (And (Eq ((row .i4).dot (.ofNat 1 1 1 0 1)) (.ofNat 4))
            (And (Eq ((row .i5).dot (.ofNat 1 1 1 0 1)) (.ofNat 4))
              (And (Eq ((row .i6).dot (.ofNat 1 1 1 0 1)) (.ofNat 4))
                (And (Eq ((row .i7).dot (.ofNat 1 1 1 0 1)) (.ofNat 2))
                  (Eq ((row .i8).dot (.ofNat 1 1 1 0 1)) (.ofNat 2)))))))) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private def readingForm (i : Index) : Expr := (Form.constant (row i)).dot Form.variables

private def readingHypotheses (m : Index → Expr) (tail : List Expr) : List Expr :=
  let h := fun (i : Index) (rest : List Expr) => same (readingForm i) (m i) rest
  h .i1 (h .i2 (h .i3 (h .i4 (h .i5 (h .i6 (h .i7 (h .i8 tail)))))))

private theorem with_readings (env : Nat → Int) (m : Index → Expr) {tail : List Expr}
    (h : ∀ i, Cyclic i → Eq ((readingForm i).eval env) ((m i).eval env))
    (all : AllNonneg env tail) : AllNonneg env (readingHypotheses m tail) :=
  let add := fun (i : Index) (c : Cyclic i) {rest : List Expr} (all : AllNonneg env rest) =>
    with_same env (s := readingForm i) (t := m i) (h i c) all
  add .i1 True.intro (add .i2 True.intro (add .i3 True.intro (add .i4 True.intro
    (add .i5 True.intro (add .i6 True.intro (add .i7 True.intro (add .i8 True.intro all)))))))

private theorem parity (n : Int) : Exists (fun r : Int => Or (Eq n ((Int.ofNat 2).mul r))
    (Eq n (((Int.ofNat 2).mul r).add Int.one))) :=
  let law := fun n r : Int => Or (Eq n ((Int.ofNat 2).mul r))
    (Eq n (((Int.ofNat 2).mul r).add Int.one))
  let r : Expr := .var 0
  let one : Expr := .const Int.one
  have up : ∀ n, Exists (law n) → Exists (law (n.add Int.one)) := fun _ ⟨r', h⟩ =>
    let env := values (.cons r' .nil)
    h.elim (fun h => ⟨r', Or.inr (congrArg (fun t : Int => t.add Int.one) h)⟩)
      (fun h => ⟨r'.add Int.one, Or.inl ((congrArg (fun t : Int => t.add Int.one) h).trans
        (Expr.certify env (((twice r).add one).add one) (twice (r.add one)) rfl))⟩)
  have down : ∀ n, Exists (law n) → Exists (law (n.sub Int.one)) := fun _ ⟨r', h⟩ =>
    let env := values (.cons r' .nil)
    h.elim (fun h => ⟨r'.sub Int.one, Or.inr ((congrArg (fun t : Int => t.sub Int.one) h).trans
        (Expr.certify env ((twice r).sub one) ((twice (r.sub one)).add one) rfl))⟩)
      (fun h => ⟨r', Or.inl ((congrArg (fun t : Int => t.sub Int.one) h).trans
        (Expr.certify env (((twice r).add one).sub one) (twice r) rfl))⟩)
  Int.rec (motive := fun n => Exists (law n))
    (Nat.rec (motive := fun n => Exists (law (.ofNat n))) ⟨Int.zero, Or.inl rfl⟩
      (fun _ h => up _ h))
    (Nat.rec (motive := fun n => Exists (law (.negSucc n))) ⟨.negSucc 0, Or.inr rfl⟩
      (fun _ h => down _ h)) n

private theorem half_reading (i : Index) : Cyclic i →
    Exists (fun m : Int => Eq ((row i).dot (.ofNat 1 1 1 0 1)) ((Int.ofNat 2).mul m)) :=
  Index.rec (motive := fun i => Cyclic i →
      Exists (fun m : Int => Eq ((row i).dot (.ofNat 1 1 1 0 1)) ((Int.ofNat 2).mul m)))
    (fun _ => ⟨.ofNat 6, rfl⟩) (fun _ => ⟨.ofNat 3, rfl⟩) (fun _ => ⟨.ofNat 3, rfl⟩)
    (fun _ => ⟨.ofNat 2, rfl⟩) (fun _ => ⟨.ofNat 2, rfl⟩) (fun _ => ⟨.ofNat 2, rfl⟩)
    (fun _ => ⟨.ofNat 1, rfl⟩) (fun _ => ⟨.ofNat 1, rfl⟩)
    False.elim False.elim False.elim False.elim False.elim False.elim False.elim False.elim
    False.elim i

private theorem double_product (q r m : Int) :
    Eq (q.mul (((Int.ofNat 2).mul r).add ((Int.ofNat 2).mul m)))
      ((Int.ofNat 2).mul (q.mul (r.add m))) :=
  let env := values (.cons q (.cons r (.cons m .nil)))
  Expr.certify env ((Expr.var 0).mul ((twice (.var 1)).add (twice (.var 2))))
    (twice ((Expr.var 0).mul ((Expr.var 1).add (.var 2)))) rfl

/-- An integer divides all eight cyclic readings of an integer vector exactly when it divides the
vector, or twice the vector is its multiple by a vector congruent to `(1, 1, 1, 0, 1)` modulo two.
So a rational vector has integer cyclic readings exactly when it is integral or differs from
`(1/2, 1/2, 1/2, 0, 1/2)` by an integer vector. -/
theorem divides_cyclic_readings_iff (q : Int) (v : Vec5) :
    Iff (∀ i, Cyclic i → Exists (fun m : Int => Eq ((row i).dot v) (q.mul m)))
      (Or (Exists (fun w : Vec5 => Eq v (w.scale q)))
        (Exists (fun w : Vec5 => Eq (v.scale (.ofNat 2))
          (((w.scale (.ofNat 2)).add (.ofNat 1 1 1 0 1)).scale q)))) :=
  Iff.intro
    (fun h =>
      match h .i1 True.intro, h .i2 True.intro, h .i3 True.intro, h .i4 True.intro,
        h .i5 True.intro, h .i6 True.intro, h .i7 True.intro, h .i8 True.intro with
      | ⟨m1, h1⟩, ⟨m2, h2⟩, ⟨m3, h3⟩, ⟨m4, h4⟩, ⟨m5, h5⟩, ⟨m6, h6⟩, ⟨m7, h7⟩, ⟨m8, h8⟩ =>
        let env := fun s : Int => values (.cons v.a (.cons v.b (.cons v.c (.cons v.d (.cons v.e
          (.cons q (.cons m1 (.cons m2 (.cons m3 (.cons m4 (.cons m5 (.cons m6 (.cons m7
            (.cons m8 (.cons s .nil)))))))))))))))
        let x := Form.variables
        let q' : Expr := .var 5
        let m : Index → Expr := fun i => q'.mul (Index.rec (.var 6) (.var 7) (.var 8) (.var 9)
          (.var 10) (.var 11) (.var 12) (.var 13) q' q' q' q' q' q' q' q' q' i)
        let s : Expr := .var 14
        let one : Expr := .const Int.one
        let b := (Expr.var 10).sub (.var 13)
        let c := (Expr.var 10).sub (.var 12)
        let d := ((Expr.var 12).add (.var 13)).sub (.var 10)
        let t := ((Expr.var 7).sub (.var 11)).sub (twice d)
        have base : ∀ s, AllNonneg (env s) (readingHypotheses m .nil) := fun s =>
          with_readings (env s) m (Index.rec (fun _ => h1) (fun _ => h2) (fun _ => h3)
            (fun _ => h4) (fun _ => h5) (fun _ => h6) (fun _ => h7) (fun _ => h8)
            False.elim False.elim False.elim False.elim False.elim False.elim
            False.elim False.elim False.elim) True.intro
        have double : ∀ s, Eq ((Int.ofNat 2).mul v.e) (q.mul (t.eval (env s))) := fun s =>
          equal (env s) (twice x.e) (q'.mul t) _
            (.close 0 0 (digits 16 2020100200000100))
            (.close 0 0 (digits 15 202012000001000)) rfl rfl (base s)
        match parity (t.eval (env Int.zero)) with
        | ⟨r, Or.inl even⟩ => Or.inl
          (let env := env r
          let a' := (((Expr.var 11).sub b).sub c).add s
          have e : Eq v.e (q.mul r) := cancel_two ((double r).trans
            ((congrArg q.mul even).trans (Expr.certify env (q'.mul (twice s))
              (twice (q'.mul s)) rfl)))
          have all := with_same env (s := x.e) (t := q'.mul s) e (base r)
          ⟨⟨a'.eval env, (b.sub s).eval env, (c.sub s).eval env, d.eval env, r⟩, Vec5.ext
            (equal env x.a (q'.mul a') _
              (.close 0 0 (digits 17 10101200000000001))
              (.close 0 0 (digits 18 101010020000000010)) rfl rfl all)
            (equal env x.b (q'.mul (b.sub s)) _
              (.close 0 0 (digits 18 100000010000000010))
              (.close 0 0 (digits 17 10000100000000001)) rfl rfl all)
            (equal env x.c (q'.mul (c.sub s)) _
              (.close 0 0 (digits 16 1000010000000010))
              (.close 0 0 (digits 15 100100000000001)) rfl rfl all)
            (equal env x.d (q'.mul d) _
              (.close 0 0 (digits 17 10100100000000000))
              (.close 0 0 (digits 18 101000010000000000)) rfl rfl all) e⟩)
        | ⟨r, Or.inr odd⟩ => Or.inr
          (let env := env r
          let a' := (((Expr.var 11).sub b).sub c).add s
          let b' := (b.sub s).sub one
          let c' := (c.sub s).sub one
          let odd' := fun e : Expr => q'.mul ((twice e).add one)
          have e : Eq ((Int.ofNat 2).mul v.e) (q.mul (((Int.ofNat 2).mul r).add Int.one)) :=
            (double r).trans (congrArg q.mul odd)
          have all := with_same env (s := twice x.e) (t := odd' s) e (base r)
          ⟨⟨a'.eval env, b'.eval env, c'.eval env, d.eval env, r⟩, Vec5.ext
            (equal env (twice x.a) (odd' a') _
              (.close 0 0 (digits 17 20202400000000001))
              (.close 0 0 (digits 18 202020040000000010)) rfl rfl all)
            (equal env (twice x.b) (odd' b') _
              (.close 0 0 (digits 18 200000020000000010))
              (.close 0 0 (digits 17 20000200000000001)) rfl rfl all)
            (equal env (twice x.c) (odd' c') _
              (.close 0 0 (digits 16 2000020000000010))
              (.close 0 0 (digits 15 200200000000001)) rfl rfl all)
            (equal env (twice x.d) (q'.mul ((twice d).add (.const (.ofNat 0)))) _
              (.close 0 0 (digits 17 20200200000000000))
              (.close 0 0 (digits 18 202000020000000000)) rfl rfl all) e⟩))
    (fun h => h.elim
      (fun ⟨w, h⟩ i _ => ⟨(row i).dot w, (congrArg (row i).dot h).trans (dot_scale (row i) q w)⟩)
      (fun ⟨w, h⟩ i c =>
        match half_reading i c with
        | ⟨m, hm⟩ => ⟨((row i).dot w).add m, cancel_two ((dot_scale (row i) (.ofNat 2) v).symm.trans
          ((congrArg (row i).dot h).trans ((dot_scale (row i) q _).trans
            ((congrArg q.mul ((dot_add (row i) _ _).trans
              (Eq.map₂ Int.add (dot_scale (row i) (.ofNat 2) w) hm))).trans
              (double_product q ((row i).dot w) m)))))⟩))

/-- The eight cyclic readings determine an integer vector. -/
theorem cyclic_readings_injective {v w : Vec5}
    (h : ∀ i, Cyclic i → Eq ((row i).dot v) ((row i).dot w)) : Eq v w :=
  let env := v.pairValues w
  let x := Form.variables
  let y := Form.secondVariables
  have all := with_readings env (fun i => (Form.constant (row i)).dot y)
    (tail := .nil) h True.intro
  Vec5.ext
    (equal env x.a y.a _ (.close 1 0 (digits 11 10001000110)) (.close 1 0 (digits 12
      100010001001)) rfl rfl all)
    (equal env x.b y.b _ (.close 1 0 (digits 13 2010000001000)) (.close 1 0 (digits 14
      20100000000100)) rfl rfl all)
    (equal env x.c y.c _ (.close 1 0 (digits 14 20000000001001)) (.close 1 0 (digits 13
      2000000000110)) rfl rfl all)
    (equal env x.d y.d _ (.close 1 0 (digits 12 100001000000)) (.close 1 0 (digits 11
      10010000000)) rfl rfl all)
    (equal env x.e y.e _ (.close 1 0 (digits 8 10000100)) (.close 1 0 (digits 7 1001000)) rfl rfl
      all)

/-- Eight integers are the cyclic readings of an integer vector exactly when the second minus the
sixth is even and the first, third and fourth are the combinations `y6+2y7+2y8`, `y1-y2` and
`y1-2y5` of the others. -/
theorem cyclic_readings_iff (y : Index → Int) :
    Iff (Exists (fun v : Vec5 => ∀ i, Cyclic i → Eq ((row i).dot v) (y i)))
      (And (Exists (fun k : Int => Eq ((y .i2).sub (y .i6)) ((Int.ofNat 2).mul k)))
        (And (Eq (y .i1) (((y .i6).add ((Int.ofNat 2).mul (y .i7))).add
            ((Int.ofNat 2).mul (y .i8))))
          (And (Eq (y .i3) ((y .i1).sub (y .i2)))
            (Eq (y .i4) ((y .i1).sub ((Int.ofNat 2).mul (y .i5))))))) :=
  Iff.intro
    (fun ⟨v, h⟩ =>
      let x := Form.variables
      let r := readingForm
      have two := fun i c => (h i c).symm
      have s2 := fun (i j : Index) (ci : Cyclic i) (cj : Cyclic j) =>
        Eq.map₂ Int.sub (two i ci) (two j cj)
      have double := fun (i : Index) (ci : Cyclic i) => congrArg (Int.ofNat 2).mul (two i ci)
      ⟨⟨v.d.add v.e, (s2 .i2 .i6 True.intro True.intro).trans
          (Expr.certify v.values ((r .i2).sub (r .i6)) (twice (x.d.add x.e)) rfl)⟩,
        (h .i1 True.intro).symm.trans ((Expr.certify v.values (r .i1)
          (((r .i6).add (twice (r .i7))).add (twice (r .i8))) rfl).trans
          (Eq.map₂ Int.add (Eq.map₂ Int.add (h .i6 True.intro) (double .i7 True.intro).symm)
            (double .i8 True.intro).symm)),
        (h .i3 True.intro).symm.trans ((Expr.certify v.values (r .i3) ((r .i1).sub (r .i2))
          rfl).trans (s2 .i1 .i2 True.intro True.intro).symm),
        (h .i4 True.intro).symm.trans ((Expr.certify v.values (r .i4)
          ((r .i1).sub (twice (r .i5))) rfl).trans
          (Eq.map₂ Int.sub (h .i1 True.intro) (double .i5 True.intro).symm))⟩)
    (fun ⟨⟨k, even⟩, h1, h3, h4⟩ =>
      let env := values (.cons (y .i1) (.cons (y .i2) (.cons (y .i3) (.cons (y .i4)
        (.cons (y .i5) (.cons (y .i6) (.cons (y .i7) (.cons (y .i8) (.cons k .nil)))))))))
      let z := indexVariable
      let d := ((z .i7).add (z .i8)).sub (z .i5)
      let e := (Expr.var 8).sub d
      let x : Form := ⟨(((z .i2).sub (z .i7)).sub (z .i8)).sub e, ((z .i5).sub (z .i8)).sub e,
        ((z .i5).sub (z .i7)).sub e, d, e⟩
      let r := fun i => (Form.constant (row i)).dot x
      have all := with_same env (s := (z .i2).sub (z .i6)) (t := twice (.var 8)) even
        (with_same env (s := z .i1)
          (t := ((z .i6).add (twice (z .i7))).add (twice (z .i8))) h1
        (with_same env (s := z .i3) (t := (z .i1).sub (z .i2)) h3
        (with_same env (s := z .i4) (t := (z .i1).sub (twice (z .i5))) h4
          (hs := .nil) True.intro)))
      ⟨x.eval env, fun i => Index.rec
          (motive := fun i => Cyclic i → Eq ((row i).dot (x.eval env)) (y i))
        (fun _ => equal env (r .i1) (.var 0) _ (.close 0 0 (digits 4 1001)) (.close 0 0 (digits 3
          110)) rfl rfl all)
        (fun _ => equal env (r .i2) (.var 1) _ (.close 0 0 .nil) (.close 0 0 .nil) rfl rfl all)
        (fun _ => equal env (r .i3) (.var 2) _ (.close 0 0 (digits 6 101001)) (.close 0 0 (digits
          5 10110)) rfl rfl all)
        (fun _ => equal env (r .i4) (.var 3) _ (.close 0 0 (digits 8 10001001)) (.close 0 0
          (digits 7 1000110)) rfl rfl all)
        (fun _ => equal env (r .i5) (.var 4) _ (.close 0 0 .nil) (.close 0 0 .nil) rfl rfl all)
        (fun _ => equal env (r .i6) (.var 5) _ (.close 0 0 (.cons 1 .nil)) (.close 0 0 (digits 2
          10)) rfl rfl all)
        (fun _ => equal env (r .i7) (.var 6) _ (.close 0 0 .nil) (.close 0 0 .nil) rfl rfl all)
        (fun _ => equal env (r .i8) (.var 7) _ (.close 0 0 .nil) (.close 0 0 .nil) rfl rfl all)
        False.elim False.elim False.elim False.elim False.elim False.elim False.elim
        False.elim False.elim i⟩)

end Omega.SevenInequalities
