/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
public import OmegaMath.Combinatorics.SevenInequalities.IntegralInverse
public import OmegaMath.Matrix.IntegerKernel

/-!
Omega original.

How many linear readings, and which total cost of tabulated readings, are needed to tell apart the
integer vectors that satisfy the seven inequalities.
-/

noncomputable section

@[expose] public section

namespace Omega.SevenInequalities

open Geometry.BargmannGram.Polynomial (Expr)
open NonnegativityCertificate

/-- The readings with the given rows tell apart any two admissible vectors. -/
def Separates (rows : List Vec5) : Prop :=
  ∀ v w : Vec5, Admissible v → Admissible w →
    (∀ r, List.Mem r rows → Eq (r.dot v) (r.dot w)) → Eq v w

/-- Every nonzero integer vector is the difference of two admissible vectors, which then have the
same reading for each row that reads zero on the vector. -/
theorem admissible_pair (z : Vec5) (nonzero : Not (Eq z .zero)) :
    Exists (fun v : Vec5 => Exists (fun w : Vec5 => And (Admissible v) (And (Admissible w)
      (And (Not (Eq v w)) (∀ r : Vec5, Eq (r.dot z) Int.zero → Eq (r.dot v) (r.dot w)))))) :=
  let part := fun t : Int => clamp t.neg
  let env := values (.cons z.a (.cons z.b (.cons z.c (.cons z.d (.cons z.e (.cons (part z.a)
    (.cons (part z.b) (.cons (part z.c) (.cons (part z.d) (.cons (part z.e) .nil))))))))))
  let x := Form.variables
  let y := Form.secondVariables
  let sum := y.a.add (y.b.add (y.c.add (y.d.add y.e)))
  let first : Form := ⟨sum, sum, sum, sum, sum⟩
  let n := first.eval env
  let hs : List Expr := .cons (y.a.sub x.a.neg) (.cons (y.b.sub x.b.neg)
    (.cons (y.c.sub x.c.neg) (.cons (y.d.sub x.d.neg) (.cons (y.e.sub x.e.neg)
      (.cons y.a (.cons y.b (.cons y.c (.cons y.d (.cons y.e .nil)))))))))
  have all : AllNonneg env hs := ⟨clamp_ge _, clamp_ge _, clamp_ge _, clamp_ge _, clamp_ge _,
    clamp_nonneg _, clamp_nonneg _, clamp_nonneg _, clamp_nonneg _, clamp_nonneg _, True.intro⟩
  have cancel : ∀ s t : Int, Eq s (s.add t) → Eq t Int.zero := fun s t h =>
    let env := values (.cons s (.cons t .nil))
    (Expr.certify env (.var 1) (((Expr.var 0).add (.var 1)).sub (.var 0)) rfl).trans
      ((congrArg (fun u : Int => u.sub s) h.symm).trans (Int.sub_self s))
  ⟨n, n.add z,
    (first.conditions_iff env).mp (all_nonneg env hs all first.conditions
      (.cons (.close 0 0 (digits 10 1111100000)) (.cons (.close 0 0 (digits 10 1111100000))
        (.cons (.close 0 0 (digits 10 2222200000)) (.cons (.close 0 0 (digits 10 2222200000))
        (.cons (.close 0 0 (digits 10 3333300000)) (.cons (.close 0 0 (digits 10 3333300000))
        (.cons (.close 0 0 (digits 10 3333300000)) .nil))))))) rfl),
    ((first.add x).conditions_iff env).mp (all_nonneg env hs all (first.add x).conditions
      (.cons (.close 0 0 (digits 10 1111000001)) (.cons (.close 0 0 (digits 9 111110000)) (.cons
        (.close 0 0 (digits 10 2122101001)) (.cons (.close 0 0 (digits 10 2211200110)) (.cons
        (.close 0 0 (digits 10 3222301110)) (.cons (.close 0 0 (digits 10 2232311010)) (.cons
        (.close 0 0 (digits 10 2223311100)) .nil))))))) rfl),
    fun h => nonzero (Vec5.ext (cancel _ _ (congrArg Vec5.a h)) (cancel _ _ (congrArg Vec5.b h))
      (cancel _ _ (congrArg Vec5.c h)) (cancel _ _ (congrArg Vec5.d h))
      (cancel _ _ (congrArg Vec5.e h))),
    fun r h => ((dot_add r n z).trans ((congrArg (r.dot n).add h).trans
      (Int.add_zero (r.dot n)))).symm⟩

private theorem below_five (P : Nat → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (i : Nat) (h : Nat.lt i 5) : P i :=
  let less := fun (k n : Nat) (h : Nat.lt k.succ n.succ) =>
    (Nat.le_of_succ_le_succ h : Nat.lt k n)
  Nat.casesOn (motive := fun i => Nat.lt i 5 → P i) i (fun _ => h0) (fun i h =>
    Nat.casesOn (motive := fun i => Nat.lt i 4 → P i.succ) i (fun _ => h1) (fun i h =>
      Nat.casesOn (motive := fun i => Nat.lt i 3 → P i.succ.succ) i (fun _ => h2) (fun i h =>
        Nat.casesOn (motive := fun i => Nat.lt i 2 → P i.succ.succ.succ) i (fun _ => h3)
          (fun i h => Nat.casesOn (motive := fun i => Nat.lt i 1 → P i.succ.succ.succ.succ) i
            (fun _ => h4) (fun _ h => False.elim (Nat.not_succ_le_zero _ (less _ _ h)))
            (less _ _ h)) (less _ _ h)) (less _ _ h)) (less _ _ h)) h

/-- Fewer than five integer rows give equal readings on two different admissible vectors. The same
holds for rational rows, since clearing a denominator does not change which readings agree. -/
theorem indistinguishable_of_length_lt_five (rows : List Vec5) (short : rows.length.lt 5) :
    Exists (fun v : Vec5 => Exists (fun w : Vec5 => And (Admissible v) (And (Admissible w)
      (And (Not (Eq v w)) (∀ r, List.Mem r rows → Eq (r.dot v) (r.dot w)))))) :=
  match IntegerKernel.exists_nonzero_solution 5 (List.map Vec5.values rows)
    (Eq.subst (motive := fun k => Nat.lt k 5) (List.length_map (as := rows) Vec5.values).symm
      short) with
  | ⟨z, ⟨i, below, nonzero⟩, solves⟩ =>
    let u : Vec5 := ⟨z 0, z 1, z 2, z 3, z 4⟩
    have ne : Not (Eq u .zero) := fun h => nonzero (below_five (fun i => Eq (z i) Int.zero)
      (congrArg Vec5.a h) (congrArg Vec5.b h) (congrArg Vec5.c h) (congrArg Vec5.d h)
      (congrArg Vec5.e h) i below)
    match admissible_pair u ne with
    | ⟨v, w, hv, hw, different, same⟩ =>
      let x := Form.variables
      let y := Form.secondVariables
      have zero : ∀ r : Vec5, List.Mem r rows → Eq (r.dot u) Int.zero := fun r h =>
        (Expr.certify (r.pairValues u) (x.dot y)
          (((((((Expr.const Int.zero).add (x.a.mul y.a)).add (x.b.mul y.b)).add
            (x.c.mul y.c)).add (x.d.mul y.d)).add (x.e.mul y.e))) rfl).trans
          (solves r.values (List.mem_map_of_mem h))
      ⟨v, w, hv, hw, different, fun r h => same r (zero r h)⟩

/-- Rows that tell apart the admissible vectors are at least five in number. -/
theorem five_le_length_of_separates {rows : List Vec5} (h : Separates rows) :
    Nat.le 5 rows.length :=
  (Nat.lt_or_ge rows.length 5).elim
    (fun short => match indistinguishable_of_length_lt_five rows short with
      | ⟨v, w, hv, hw, different, same⟩ => False.elim (different (h v w hv hw same)))
    (fun h => h)

/-- The cost of each tabulated reading, which is the index of the subgroup that it comes from. -/
def cost (i : Index) : Nat :=
  Index.rec 60 30 30 20 20 12 12 12 15 15 10 10 6 6 5 5 1 i

/-- The total cost of a list of tabulated readings, counting repetitions. -/
def totalCost (l : List Index) : Nat := List.rec 0 (fun i _ rest => (cost i).add rest) l

private def code (i : Index) : Nat :=
  Index.rec 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 i

private def has (l : List Index) (i : Index) : Bool :=
  List.rec .false (fun j _ rest => Bool.rec rest .true ((code i).beq (code j))) l

private def every : List Index :=
  (.cons .i1 (.cons .i2 (.cons .i3 (.cons .i4 (.cons .i5 (.cons .i6 (.cons .i7 (.cons .i8 (.cons
    .i9 (.cons .i10 (.cons .i11 (.cons .i12 (.cons .i13 (.cons .i14 (.cons .i15 (.cons .i16
    (.cons .i17 .nil)))))))))))))))))

private def kept (g : Index → Bool) (l : List Index) : List Index :=
  List.rec .nil (fun i _ rest => Bool.rec rest (.cons i rest) (g i)) l

private def bit (b : Bool) : Int := Bool.rec Int.zero Int.one b

private theorem mem_cases {a b : Index} {l : List Index} (h : List.Mem a (.cons b l)) :
    Or (Eq a b) (List.Mem a l) := List.mem_cons.mp h

private theorem has_of_mem {i : Index} (l : List Index) : List.Mem i l →
    Eq (has l i) Bool.true :=
  List.rec (motive := fun l => List.Mem i l → Eq (has l i) Bool.true)
    (fun h => False.elim (List.not_mem_nil h))
    (fun j l ih h => (mem_cases h).elim
      (fun e => Eq.subst (motive := fun j => Eq (has (.cons j l) i) Bool.true) e
        (Index.rec (motive := fun i => Eq (Bool.rec (motive := fun _ => Bool) (has l i) .true
          ((code i).beq (code i))) Bool.true)
          rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i))
      (fun h => Bool.rec (motive := fun b => Eq (Bool.rec (motive := fun _ => Bool) (has l i)
        .true b) Bool.true) (ih h) rfl ((code i).beq (code j)))) l

private theorem mem_every (i : Index) : List.Mem i every :=
  Index.rec (motive := fun i => List.Mem i every)
    (.head _)
    (.tail _ (.head _))
    (.tail _ (.tail _ (.head _)))
    (.tail _ (.tail _ (.tail _ (.head _))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head
      _))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.head _)))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.head _))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.head _)))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.head _))))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))
    (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
      (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))))))))) i

private theorem mem_kept (g : Index → Bool) {i : Index} (chosen : Eq (g i) Bool.true)
    (l : List Index) : List.Mem i l → List.Mem i (kept g l) :=
  List.rec (motive := fun l => List.Mem i l → List.Mem i (kept g l)) (fun h => h)
    (fun j l ih h => (mem_cases h).elim
      (fun e =>
        have result : List.Mem i (kept g (.cons i l)) :=
          Eq.subst (motive := fun b => List.Mem i
            (Bool.rec (motive := fun _ => List Index) (kept g l) (.cons i (kept g l)) b))
            chosen.symm (.head _)
        Eq.subst (motive := fun j => List.Mem i (kept g (.cons j l))) e result)
      (fun h => Bool.rec (motive := fun b => List.Mem i
        (Bool.rec (motive := fun _ => List Index) (kept g l) (.cons j (kept g l)) b))
        (ih h) (.tail _ (ih h)) (g j))) l

private def count (g : Index → Bool) (l : List Index) : Int :=
  List.rec Int.zero (fun i _ rest => (bit (g i)).add rest) l

private theorem length_kept (g : Index → Bool) (l : List Index) :
    Eq (Int.ofNat (kept g l).length) (count g l) :=
  List.rec (motive := fun l => Eq (Int.ofNat (kept g l).length) (count g l)) rfl
    (fun i l ih => Bool.rec (motive := fun b => Eq (Int.ofNat (Bool.rec
        (motive := fun _ => List Index) (kept g l) (.cons i (kept g l)) b).length)
        ((bit b).add (count g l)))
      (ih.trans (Int.zero_add _).symm)
      ((congrArg (fun t : Int => t.add Int.one) ih).trans (Int.add_comm _ _)) (g i)) l

private def bits (g : Index → Bool) (rest : List Int) : List Int :=
  (.cons (bit (g .i1)) (.cons (bit (g .i2)) (.cons (bit (g .i3)) (.cons (bit (g .i4)) (.cons (bit
    (g .i5)) (.cons (bit (g .i6)) (.cons (bit (g .i7)) (.cons (bit (g .i8)) (.cons (bit (g .i9))
    (.cons (bit (g .i10)) (.cons (bit (g .i11)) (.cons (bit (g .i12)) (.cons (bit (g .i13))
    (.cons (bit (g .i14)) (.cons (bit (g .i15)) (.cons (bit (g .i16)) (.cons (bit (g .i17))
    rest)))))))))))))))))

private def bitVariables : List Expr :=
  (.cons (.var 0) (.cons (.var 1) (.cons (.var 2) (.cons (.var 3) (.cons (.var 4) (.cons (.var 5)
    (.cons (.var 6) (.cons (.var 7) (.cons (.var 8) (.cons (.var 9) (.cons (.var 10) (.cons (.var
    11) (.cons (.var 12) (.cons (.var 13) (.cons (.var 14) (.cons (.var 15) (.cons (.var 16)
    .nil)))))))))))))))))

private def costOf (v : Index → Expr) : Expr :=
  (((Expr.const (.ofNat 60)).mul (v .i1)).add (((Expr.const (.ofNat 30)).mul (v .i2)).add
    (((Expr.const (.ofNat 30)).mul (v .i3)).add (((Expr.const (.ofNat 20)).mul (v .i4)).add
    (((Expr.const (.ofNat 20)).mul (v .i5)).add (((Expr.const (.ofNat 12)).mul (v .i6)).add
    (((Expr.const (.ofNat 12)).mul (v .i7)).add (((Expr.const (.ofNat 12)).mul (v .i8)).add
    (((Expr.const (.ofNat 15)).mul (v .i9)).add (((Expr.const (.ofNat 15)).mul (v .i10)).add
    (((Expr.const (.ofNat 10)).mul (v .i11)).add (((Expr.const (.ofNat 10)).mul (v .i12)).add
    (((Expr.const (.ofNat 6)).mul (v .i13)).add (((Expr.const (.ofNat 6)).mul (v .i14)).add
    (((Expr.const (.ofNat 5)).mul (v .i15)).add (((Expr.const (.ofNat 5)).mul (v .i16)).add
    (((Expr.const (.ofNat 1)).mul (v .i17)).add (.const Int.zero))))))))))))))))))

private def costForm : Expr := costOf (fun i => .var (code i))

private theorem bit_nonneg (b : Bool) : Int.NonNeg (bit b) :=
  Bool.rec (motive := fun b => Int.NonNeg (bit b)) (.mk 0) (.mk 1) b

private theorem bit_le (b : Bool) : Int.NonNeg (Int.one.sub (bit b)) :=
  Bool.rec (motive := fun b => Int.NonNeg (Int.one.sub (bit b))) (.mk 1) (.mk 0) b

private theorem bits_nonneg (g : Index → Bool) (rest : List Int) :
    AllNonneg (values (bits g rest)) bitVariables :=
  ⟨bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _,
    bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _,
    bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, True.intro⟩

private def raised (j i : Index) : Expr :=
  Bool.rec (.var (code i)) (.const Int.one) ((code i).beq (code j))

private def weighted (f : Index → Int) : Int :=
  (((Int.ofNat 60).mul (f .i1)).add (((Int.ofNat 30).mul (f .i2)).add (((Int.ofNat 30).mul (f
    .i3)).add (((Int.ofNat 20).mul (f .i4)).add (((Int.ofNat 20).mul (f .i5)).add (((Int.ofNat
    12).mul (f .i6)).add (((Int.ofNat 12).mul (f .i7)).add (((Int.ofNat 12).mul (f .i8)).add
    (((Int.ofNat 15).mul (f .i9)).add (((Int.ofNat 15).mul (f .i10)).add (((Int.ofNat 10).mul (f
    .i11)).add (((Int.ofNat 10).mul (f .i12)).add (((Int.ofNat 6).mul (f .i13)).add (((Int.ofNat
    6).mul (f .i14)).add (((Int.ofNat 5).mul (f .i15)).add (((Int.ofNat 5).mul (f .i16)).add
    (((Int.ofNat 1).mul (f .i17)).add Int.zero)))))))))))))))))

private theorem weighted_congr {f g : Index → Int} (h : ∀ i, Eq (f i) (g i)) :
    Eq (weighted f) (weighted g) :=
  have part := fun (k : Nat) (i : Index) => congrArg (Int.ofNat k).mul (h i)
  (Eq.map₂ Int.add (part 60 .i1) (Eq.map₂ Int.add (part 30 .i2) (Eq.map₂ Int.add (part 30 .i3)
    (Eq.map₂ Int.add (part 20 .i4) (Eq.map₂ Int.add (part 20 .i5) (Eq.map₂ Int.add (part 12 .i6)
    (Eq.map₂ Int.add (part 12 .i7) (Eq.map₂ Int.add (part 12 .i8) (Eq.map₂ Int.add (part 15 .i9)
    (Eq.map₂ Int.add (part 15 .i10) (Eq.map₂ Int.add (part 10 .i11) (Eq.map₂ Int.add (part 10
    .i12) (Eq.map₂ Int.add (part 6 .i13) (Eq.map₂ Int.add (part 6 .i14) (Eq.map₂ Int.add (part 5
    .i15) (Eq.map₂ Int.add (part 5 .i16) (Eq.map₂ Int.add (part 1 .i17) rfl)))))))))))))))))

private theorem costOf_eval (v : Index → Expr) (env : Nat → Int) :
    Eq ((costOf v).eval env) (weighted (fun i => (v i).eval env)) := rfl

private theorem bit_variable (g : Index → Bool) (rest : List Int) (i : Index) :
    Eq ((Expr.var (code i)).eval (values (bits g rest))) (bit (g i)) :=
  Index.rec (motive := fun i => Eq ((Expr.var (code i)).eval (values (bits g rest))) (bit (g i)))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl i

private theorem bit_or (a b : Bool) (e : Expr) (env : Nat → Int) (h : Eq (e.eval env) (bit a)) :
    Eq (Expr.eval env (Bool.rec (motive := fun _ => Expr) e (.const Int.one) b))
      (bit (Bool.rec (motive := fun _ => Bool) a .true b)) :=
  Bool.rec (motive := fun b => Eq
    (Expr.eval env (Bool.rec (motive := fun _ => Expr) e (.const Int.one) b))
    (bit (Bool.rec (motive := fun _ => Bool) a .true b))) h rfl b

/-- The cost of the distinct readings in a list is at most the total cost. -/
private theorem cost_of_bits_le (l : List Index) :
    Int.NonNeg ((Int.ofNat (totalCost l)).sub (weighted (fun i => bit (has l i)))) :=
  List.rec (motive := fun l => Int.NonNeg
      ((Int.ofNat (totalCost l)).sub (weighted (fun i => bit (has l i)))))
    (.mk 0)
    (fun j l ih =>
      let env := values (bits (has l) (.cons (Int.ofNat (totalCost l)) .nil))
      let hs : List Expr := .cons ((Expr.var 17).sub costForm) bitVariables
      let goal := fun j : Index => ((Expr.const (.ofNat (cost j))).add (.var 17)).sub
        (costOf (raised j))
      have all : AllNonneg env hs := And.intro ih (bits_nonneg (has l) _)
      let law := fun j : Index => Int.NonNeg ((goal j).eval env)
      have bound : law j := Index.rec (motive := law)
        (nonneg env (goal .i1) (.close 0 0 (.cons 1 (.cons 60 .nil))) hs rfl all)
        (nonneg env (goal .i2) (.close 0 0 (.cons 1 (.cons 0 (.cons 30 .nil)))) hs rfl all)
        (nonneg env (goal .i3) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 30 .nil))))) hs rfl
          all)
        (nonneg env (goal .i4) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 20
          .nil)))))) hs rfl all)
        (nonneg env (goal .i5) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 20
          .nil))))))) hs rfl all)
        (nonneg env (goal .i6) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 12 .nil)))))))) hs rfl all)
        (nonneg env (goal .i7) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 12 .nil))))))))) hs rfl all)
        (nonneg env (goal .i8) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 0 (.cons 12 .nil)))))))))) hs rfl all)
        (nonneg env (goal .i9) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 0 (.cons 0 (.cons 15 .nil))))))))))) hs rfl all)
        (nonneg env (goal .i10) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 15 .nil)))))))))))) hs rfl all)
        (nonneg env (goal .i11) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 10 .nil))))))))))))) hs rfl all)
        (nonneg env (goal .i12) (.close 0 0 (.cons 1 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
          (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 10 .nil)))))))))))))) hs
          rfl all)
        (nonneg env (goal .i13) (.close 0 0 (digits 14 60000000000001)) hs rfl all)
        (nonneg env (goal .i14) (.close 0 0 (digits 15 600000000000001)) hs rfl all)
        (nonneg env (goal .i15) (.close 0 0 (digits 16 5000000000000001)) hs rfl all)
        (nonneg env (goal .i16) (.close 0 0 (digits 17 50000000000000001)) hs rfl all)
        (nonneg env (goal .i17) (.close 0 0 (digits 18 100000000000000001)) hs rfl all) j
      have same : Eq ((goal j).eval env) (((Int.ofNat (cost j)).add (Int.ofNat (totalCost l))).sub
          (weighted (fun i => bit (has (.cons j l) i)))) :=
        congrArg ((Int.ofNat (cost j)).add (Int.ofNat (totalCost l))).sub
          ((costOf_eval (raised j) env).trans (weighted_congr (fun i =>
            (bit_or (has l i) ((code i).beq (code j)) (.var (code i)) env
              (bit_variable (has l) _ i)))))
      Eq.subst (motive := Int.NonNeg) same bound) l

private theorem one_of_two (a b : Bool) : Or (Int.NonNeg (((bit a).add (bit b)).sub Int.one))
    (And (Eq a Bool.false) (Eq b Bool.false)) :=
  Bool.rec (motive := fun a => Or (Int.NonNeg (((bit a).add (bit b)).sub Int.one))
      (And (Eq a Bool.false) (Eq b Bool.false)))
    (Bool.rec (motive := fun b => Or (Int.NonNeg (((bit .false).add (bit b)).sub Int.one))
      (And (Eq Bool.false Bool.false) (Eq b Bool.false))) (Or.inr ⟨rfl, rfl⟩) (Or.inl (.mk 0)) b)
    (Or.inl (Bool.rec (motive := fun b => Int.NonNeg (((bit .true).add (bit b)).sub Int.one))
      (.mk 0) (.mk 1) b)) a

private theorem false_ne_true {b : Bool} (h : Eq b Bool.false) (h' : Eq b Bool.true) : False :=
  Eq.subst (motive := fun b => Bool.rec (motive := fun _ => Prop) True False b)
    (h.symm.trans h') True.intro

/-- Tabulated readings that tell apart the admissible vectors have total cost at least 29. -/
theorem cost_ge_of_separates (l : List Index) (h : Separates (List.map row l)) :
    Nat.le 29 (totalCost l) :=
  let g := has l
  have reduced : Separates (List.map row (kept g every)) := fun v w hv hw same =>
    h v w hv hw (fun _ hr => match List.mem_map.mp hr with
      | ⟨i, hi, e⟩ => Eq.subst (motive := fun r => Eq (Vec5.dot r v) (Vec5.dot r w)) e
        (same (row i) (List.mem_map_of_mem (mem_kept g (has_of_mem l hi) every (mem_every i)))))
  have many : Int.NonNeg ((count g every).sub (.ofNat 5)) :=
    Eq.subst (motive := fun t : Int => Int.NonNeg (t.sub (.ofNat 5))) (length_kept g every)
      (Int.ofNat_le.mpr (Eq.subst (motive := Nat.le 5) (List.length_map row)
        (five_le_length_of_separates reduced)))
  have twelve : Int.NonNeg (((bit (g .i7)).add (bit (g .i8))).sub Int.one) :=
    (one_of_two (g .i7) (g .i8)).elim (fun h => h) (fun ⟨no7, no8⟩ =>
      let z : Vec5 := ⟨.ofNat 0, .ofNat 1, .negSucc 0, .ofNat 0, .ofNat 0⟩
      have reads : ∀ i, Eq (g i) Bool.true → Eq ((row i).dot z) Int.zero :=
        Index.rec (motive := fun i => Eq (g i) Bool.true → Eq ((row i).dot z) Int.zero)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun h => False.elim (false_ne_true no7 h)) (fun h => False.elim (false_ne_true no8 h))
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
          (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      match admissible_pair z (fun h => Int.ofNat_succ_ne_zero 0 (congrArg Vec5.b h)) with
      | ⟨v, w, hv, hw, different, same⟩ => False.elim (different (h v w hv hw (fun _ hr =>
        match List.mem_map.mp hr with
        | ⟨i, hi, e⟩ => Eq.subst (motive := fun r => Eq (Vec5.dot r v) (Vec5.dot r w)) e
          (same (row i) (reads i (has_of_mem l hi)))))))
  let env := values (bits g .nil)
  let x := Expr.var
  let sum :=
    ((x 0).add ((x 1).add ((x 2).add ((x 3).add ((x 4).add ((x 5).add ((x 6).add ((x 7).add ((x
      8).add ((x 9).add ((x 10).add ((x 11).add ((x 12).add ((x 13).add ((x 14).add ((x 15).add
      ((x 16).add (.const Int.zero))))))))))))))))))
  let bounds : List Expr := List.append bitVariables
    (.cons ((Expr.const Int.one).sub (x 0)) (.cons ((Expr.const Int.one).sub (x 1)) (.cons
      ((Expr.const Int.one).sub (x 2)) (.cons ((Expr.const Int.one).sub (x 3)) (.cons
      ((Expr.const Int.one).sub (x 4)) (.cons ((Expr.const Int.one).sub (x 5)) (.cons
      ((Expr.const Int.one).sub (x 6)) (.cons ((Expr.const Int.one).sub (x 7)) (.cons
      ((Expr.const Int.one).sub (x 8)) (.cons ((Expr.const Int.one).sub (x 9)) (.cons
      ((Expr.const Int.one).sub (x 10)) (.cons ((Expr.const Int.one).sub (x 11)) (.cons
      ((Expr.const Int.one).sub (x 12)) (.cons ((Expr.const Int.one).sub (x 13)) (.cons
      ((Expr.const Int.one).sub (x 14)) (.cons ((Expr.const Int.one).sub (x 15)) (.cons
      ((Expr.const Int.one).sub (x 16)) .nil)))))))))))))))))
  let hs : List Expr := .cons (sum.sub (.const (.ofNat 5)))
    (.cons (((x 6).add (x 7)).sub (.const Int.one)) bounds)
  have all : AllNonneg env hs := ⟨many, twelve,
    bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _,
    bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _,
    bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _, bit_nonneg _,
    bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _,
    bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, bit_le _, True.intro⟩
  have lower : (Int.ofNat 29).le (costForm.eval env) :=
    nonneg env (costForm.sub (.const (.ofNat 29)))
      (.close 0 0 (.cons 6 (.cons 6 (.cons 54 (.cons 24 (.cons 24 (.cons 14 (.cons 14 (.cons 6
        (.cons 0 (.cons 0 (.cons 9 (.cons 9 (.cons 4 (.cons 4 (.cons 0 (.cons 0 (.cons 0 (.cons 0
        (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0
        (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 0 (.cons 1 (.cons 1 (.cons 5
        .nil))))))))))))))))))))))))))))))))))))) hs rfl all
  Int.ofNat_le.mp (Int.le_trans lower (cost_of_bits_le l))

/-- The five readings `a`, `e`, `a+d`, `b+c` and `b+d+e` tell apart the admissible vectors, and
their total cost is 29. -/
theorem fiveReadings_optimal :
    let l : List Index := .cons .i17 (.cons .i16 (.cons .i15 (.cons .i14 (.cons .i7 .nil))))
    And (Separates (List.map row l)) (Eq (totalCost l) 29) :=
  And.intro
    (fun v w _ _ same => (recover_fiveReadings v).symm.trans ((congrArg recover (Vec5.ext
      (same _ (.head _)) (same _ (.tail _ (.head _))) (same _ (.tail _ (.tail _ (.head _))))
      (same _ (.tail _ (.tail _ (.tail _ (.head _)))))
      (same _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans
      (recover_fiveReadings w)))
    rfl

end Omega.SevenInequalities
