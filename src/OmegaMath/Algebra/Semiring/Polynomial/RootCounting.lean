/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude
import OmegaInit.Data.List.Lemmas
public import OmegaMath.Algebra.Semiring.Hasse
public import OmegaMath.Algebra.Semiring.Polynomial.Division
public import OmegaMath.Algebra.Semiring.Polynomial.RootFactorization

/-!
Omega original.

Counting the members of a list with a given property, and the uniqueness of a factorization into
linear factors. Two lists `L` and `M` over a commutative ring with `1 ≠ 0` may have the same product
of linear factors `X - c`. If each difference of a member of `L` and a member of `M` is zero or a
unit, then both lists have the same number of members with any property that equal elements share.
-/

noncomputable section

@[expose] public section

namespace Omega.CoeffList

/-- The list has exactly `k` members with the property `T`. For every member it is known whether it
has the property. -/
inductive Counts {B : Type} (T : B → Prop) : List B → Nat → Prop
  | nil : Counts T List.nil Nat.zero
  | yes {b : B} {L : List B} {k : Nat} : T b → Counts T L k → Counts T (List.cons b L) k.succ
  | no {b : B} {L : List B} {k : Nat} : Not (T b) → Counts T L k → Counts T (List.cons b L) k

namespace Counts

variable {B : Type} {T : B → Prop}

/-- The number for a list with a first member. -/
theorem cons_cases {b : B} {L : List B} {k : Nat} (h : Counts T (List.cons b L) k) :
    Or (And (T b) (Exists fun j => And (Eq k j.succ) (Counts T L j)))
      (And (Not (T b)) (Counts T L k)) :=
  Counts.rec (motive := fun L k _ => List.casesOn (motive := fun _ => Prop) L True (fun b L =>
      Or (And (T b) (Exists fun j => And (Eq k j.succ) (Counts T L j)))
        (And (Not (T b)) (Counts T L k)))) True.intro
    (fun t h _ => Or.inl ⟨t, _, rfl, h⟩) (fun f h _ => Or.inr ⟨f, h⟩) h

/-- The number for the empty list is zero. -/
theorem eq_zero {k : Nat} (h : Counts T List.nil k) : Eq k Nat.zero :=
  Counts.rec (motive := fun L k _ => List.casesOn (motive := fun _ => Prop) L (Eq k Nat.zero)
    (fun _ _ => True)) rfl (fun _ _ _ => True.intro) (fun _ _ _ => True.intro) h

/-- If it is known for every member whether it has the property, then the members with the property
can be counted. -/
theorem exists_of_decided (L : List B) (h : ∀ b, List.Mem b L → Or (T b) (Not (T b))) :
    Exists (Counts T L) :=
  List.rec (motive := fun L => (∀ b, List.Mem b L → Or (T b) (Not (T b))) → Exists (Counts T L))
    (fun _ => ⟨_, nil⟩)
    (fun b L ih h => (ih (fun c m => h c (List.Mem.tail b m))).elim (fun _ n =>
      (h b (List.Mem.head L)).elim (fun t => ⟨_, yes t n⟩) (fun f => ⟨_, no f n⟩))) L h

/-- The number for two lists one after the other is the sum of the numbers. -/
theorem append {K L : List B} {j k : Nat} (h : Counts T K j) (g : Counts T L k) :
    Counts T (List.append K L) (j.add k) :=
  Counts.rec (motive := fun K j _ => Counts T (List.append K L) (j.add k))
    (Eq.subst (motive := Counts T L) (Nat.zero_add k).symm g)
    (fun {b K j} t _ ih => Eq.subst (motive := Counts T (List.append (List.cons b K) L))
      (Nat.succ_add j k).symm (yes t ih))
    (fun f _ ih => no f ih) h

/-- If only members of the first part have the property, then the number is at most the length of
the first part. -/
theorem le_length {K L : List B} (none : ∀ b, List.Mem b L → Not (T b)) :
    ∀ {k}, Counts T (List.append K L) k → Nat.le k K.length :=
  List.rec (motive := fun K => ∀ {k}, Counts T (List.append K L) k → Nat.le k K.length)
    (List.rec (motive := fun L => (∀ b, List.Mem b L → Not (T b)) →
        ∀ {k}, Counts T L k → Nat.le k Nat.zero)
      (fun _ _ h => Nat.le_of_eq h.eq_zero)
      (fun b L ih none _ h => h.cons_cases.elim
        (fun t => False.elim (none b (List.Mem.head L) t.left))
        (fun f => ih (fun c m => none c (List.Mem.tail b m)) f.right)) L none)
    (fun _ _ ih _ h => h.cons_cases.elim
      (fun t => t.right.elim (fun _ e => Nat.le_trans (Nat.le_of_eq e.left)
        (Nat.succ_le_succ (ih e.right))))
      (fun f => Nat.le_trans (ih f.right) (Nat.le_succ _))) K

/-- If all members of the first part and the next member have the property, then the number is
larger than the length of the first part. -/
theorem length_lt {K L : List B} {c : B} (all : ∀ b, List.Mem b K → T b) (hc : T c) :
    ∀ {k}, Counts T (List.append K (List.cons c L)) k → Nat.lt K.length k :=
  List.rec (motive := fun K => (∀ b, List.Mem b K → T b) →
      ∀ {k}, Counts T (List.append K (List.cons c L)) k → Nat.lt K.length k)
    (fun _ _ h => h.cons_cases.elim
      (fun t => t.right.elim (fun j e => Nat.lt_of_lt_of_eq (Nat.succ_pos j) e.left.symm))
      (fun f => False.elim (f.left hc)))
    (fun b K ih all _ h => h.cons_cases.elim
      (fun t => t.right.elim (fun _ e => Nat.lt_of_lt_of_eq
        (Nat.succ_lt_succ (ih (fun d m => all d (List.Mem.tail b m)) e.right)) e.left.symm))
      (fun f => False.elim (f.left (all b (List.Mem.head K))))) K all

/-- Counting the images of the members of a list. -/
theorem map {D : Type} {S : D → Prop} (f : B → D) {L : List B} {k : Nat}
    (h : Counts (fun b => S (f b)) L k) : Counts S (List.map f L) k :=
  Counts.rec (motive := fun L k _ => Counts S (List.map f L) k) nil (fun t _ ih => yes t ih)
    (fun t _ ih => no t ih) h

end Counts

variable {B : Type} {relation : B → B → Prop} {r : CommRingOps B relation} (law : r.Laws)
include law

/-- A linear factor `X - c` can be cancelled, over every commutative ring. -/
theorem linear_mul_cancel (c : B) {p q : List B}
    (h : (polyRing r).eqv ((polyRing r).mul (linear r c) p) ((polyRing r).mul (linear r c) q)) :
    (polyRing r).eqv p q :=
  let R := r.toCommSemiringOps
  let N := Nat.add p.length q.length
  have step : ∀ k, r.eqv (coeff R p k.succ) (coeff R q k.succ) →
      r.eqv (coeff R p k) (coeff R q k) := fun k e =>
    have both := law.trans (law.symm (coeff_linear_mul_succ law c p k))
      (law.trans (h k.succ) (coeff_linear_mul_succ law c q k))
    have back : ∀ x y, r.eqv x (r.add (r.sub x (r.mul c y)) (r.mul c y)) := fun x y =>
      Polynomial.prove r law (.cons x (.cons y (.cons c (.nil r)))) Polynomial.e0
        ((Polynomial.e0.sub (Polynomial.e2.mul Polynomial.e1)).add
          (Polynomial.e2.mul Polynomial.e1)) rfl
    law.trans (back _ (coeff R p k.succ)) (law.trans
      (law.add_congr both (law.mul_congr (law.refl c) e)) (law.symm (back _ _)))
  have all : ∀ n k, Nat.le N (Nat.add k n) → r.eqv (coeff R p k) (coeff R q k) := fun n =>
    Nat.rec (motive := fun n => ∀ k, Nat.le N (Nat.add k n) → r.eqv (coeff R p k) (coeff R q k))
      (fun k l => law.trans
        (coeff_eq_zero_of_length_le law.toCommSemiringLaws p k
          (Nat.le_trans (Nat.le_add_right _ _) l))
        (law.symm (coeff_eq_zero_of_length_le law.toCommSemiringLaws q k
          (Nat.le_trans (Nat.le_add_left _ _) l))))
      (fun n ih k l => step k (ih k.succ (Eq.subst (motive := Nat.le N)
        (Nat.succ_add k n).symm l))) n
  fun k => all N k (Nat.le_add_left N k)

/-- Two monic polynomials of the same degree are equal if constant multiples of them are equal and
the first constant is a unit. -/
theorem IsMonic.eqv_of_scale {p q : List B} {n : Nat} (hp : IsMonic r p n) (hq : IsMonic r q n)
    {a b : B} (unit : r.Divides a r.one)
    (h : (polyRing r).eqv ((polyRing r).mul (C a) p) ((polyRing r).mul (C b) q)) :
    (polyRing r).eqv p q :=
  let s := law.toCommSemiringLaws
  let R := r.toCommSemiringOps
  have read : ∀ (c : B) (p : List B) k, r.eqv (coeff R ((polyRing r).mul (C c) p) k)
      (r.mul c (coeff R p k)) := fun c p k =>
    law.trans (law.symm (smul_eqv s c p k)) (coeff_smul s c p k)
  have each : ∀ k, r.eqv (r.mul a (coeff R p k)) (r.mul b (coeff R q k)) := fun k =>
    law.trans (law.symm (read a p k)) (law.trans (h k) (read b q k))
  have same : r.eqv a b := law.trans (law.symm (law.trans (law.mul_congr (law.refl a) hp.top)
    (law.mul_one a))) (law.trans (each n) (law.trans (law.mul_congr (law.refl b) hq.top)
      (law.mul_one b)))
  unit.elim (fun u hu k =>
    have back : ∀ x, r.eqv x (r.mul u (r.mul a x)) := fun x =>
      law.trans (law.symm (law.one_mul x)) (law.trans (law.mul_congr hu (law.refl x))
        (Polynomial.prove r law (.cons a (.cons u (.cons x (.nil r))))
          ((Polynomial.e0.mul Polynomial.e1).mul Polynomial.e2)
          (Polynomial.e1.mul (Polynomial.e0.mul Polynomial.e2)) rfl))
    law.trans (back _) (law.trans (law.mul_congr (law.refl u) (law.trans (each k)
      (law.mul_congr (law.symm same) (law.refl _)))) (law.symm (back _))))

/-- Let each difference `c - y` with a member `y` of the list `M` be zero or a unit. Then the value
at `c` of the product of the linear factors for `M` is a unit, or a factor `X - c` can be split off.
In the second case the product for a list `M'` remains, and for every property that equal elements
share the numbers for `M` and `M'` differ by the contribution of `c`. -/
theorem split_off_linear {T : B → Prop} (hT : ∀ x y, r.eqv x y → T x → T y) (c : B) (M : List B)
    (apart : ∀ y, List.Mem y M → Or (r.eqv c y) (r.Divides (r.sub c y) r.one)) :
    Or (r.Divides (eval r.toCommSemiringOps (rootProduct r M) c) r.one)
      (Exists fun M' => And ((polyRing r).eqv (rootProduct r M)
          ((polyRing r).mul (linear r c) (rootProduct r M')))
        (And (∀ y, List.Mem y M' → List.Mem y M)
          (∀ j, Counts T M j → And (T c → Exists fun i => And (Eq j i.succ) (Counts T M' i))
            (Not (T c) → Counts T M' j)))) :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  have hom := eval_isRingHom law c
  List.rec (motive := fun M => (∀ y, List.Mem y M → Or (r.eqv c y)
        (r.Divides (r.sub c y) r.one)) →
      Or (r.Divides (eval r.toCommSemiringOps (rootProduct r M) c) r.one)
        (Exists fun M' => And (P.eqv (rootProduct r M) (P.mul (linear r c) (rootProduct r M')))
          (And (∀ y, List.Mem y M' → List.Mem y M)
            (∀ j, Counts T M j → And (T c → Exists fun i => And (Eq j i.succ) (Counts T M' i))
              (Not (T c) → Counts T M' j)))))
    (fun _ => Or.inl (CommRingOps.Divides.of_eqv law hom.map_one))
    (fun y M ih apart => (apart y (List.Mem.head M)).elim
      (fun e => Or.inr ⟨M,
        lawP.mul_congr (fun k => Nat.casesOn (motive := fun k => r.eqv
            (coeff r.toCommSemiringOps (linear r y) k) (coeff r.toCommSemiringOps (linear r c) k)) k
          (law.neg_congr (law.symm e)) (fun _ => law.refl _)) (lawP.refl _),
        fun _ m => List.Mem.tail y m, fun _ h => h.cons_cases.elim
          (fun t => ⟨fun _ => t.right, fun f => False.elim (f (hT y c (law.symm e) t.left))⟩)
          (fun f => ⟨fun t => False.elim (f.left (hT c y e t)), fun _ => f.right⟩)⟩)
      (fun u => (ih (fun z m => apart z (List.Mem.tail y m))).elim
        (fun v => Or.inl (u.elim (fun a ha => v.elim (fun b hb => ⟨r.mul a b,
          law.trans (law.symm (law.one_mul r.one)) (law.trans (law.mul_congr ha hb)
            (law.trans (Polynomial.prove r law (.cons (r.sub c y) (.cons a (.cons
                (eval r.toCommSemiringOps (rootProduct r M) c) (.cons b (.nil r)))))
                ((Polynomial.e0.mul Polynomial.e1).mul (Polynomial.e2.mul Polynomial.e3))
                ((Polynomial.e0.mul Polynomial.e2).mul (Polynomial.e1.mul Polynomial.e3)) rfl)
              (law.mul_congr (law.symm (law.trans (hom.map_mul (linear r y) (rootProduct r M))
                (law.mul_congr (eval_linear law y c) (law.refl _)))) (law.refl _))))⟩))))
        (fun e => Or.inr (e.elim (fun M' h => ⟨List.cons y M',
          lawP.trans (lawP.mul_congr (lawP.refl _) h.left)
            (Polynomial.prove P lawP (.cons (linear r y) (.cons (linear r c)
                (.cons (rootProduct r M') (.nil P))))
              (Polynomial.e0.mul (Polynomial.e1.mul Polynomial.e2))
              (Polynomial.e1.mul (Polynomial.e0.mul Polynomial.e2)) rfl),
          fun z m => (List.mem_cons.mp m).elim
            (fun q => List.mem_cons.mpr (Or.inl q))
            (fun m => List.Mem.tail y (h.right.left z m)),
          fun j n => show And (T c → Exists fun i => And (Eq j i.succ)
              (Counts T (List.cons y M') i)) (Not (T c) → Counts T (List.cons y M') j) from
            n.cons_cases.elim
            (fun t => t.right.elim (fun i hi =>
              have rest := h.right.right i hi.right
              ⟨fun g => (rest.left g).elim (fun l hl => ⟨l.succ,
                  hi.left.trans (congrArg Nat.succ hl.left), Counts.yes t.left hl.right⟩),
                fun g => Eq.subst (motive := Counts T (List.cons y M')) hi.left.symm
                  (Counts.yes t.left (rest.right g))⟩))
            (fun f =>
              have rest := h.right.right j f.right
              ⟨fun g => (rest.left g).elim (fun l hl => ⟨l, hl.left, Counts.no f.left hl.right⟩),
                fun g => Counts.no f.left (rest.right g)⟩)⟩))))) M apart

/-- **Uniqueness of the linear factors.** Let `1 ≠ 0`, and let each difference of a member of `L`
and a member of `M` be zero or a unit. If the products of the linear factors `X - c` for the two
lists are equal, then the lists have the same number of members with any property that equal
elements share. -/
theorem counts_unique {T : B → Prop} (hT : ∀ x y, r.eqv x y → T x → T y)
    (nontrivial : Not (r.eqv r.one r.zero)) (L : List B) : ∀ M : List B,
      (∀ x y, List.Mem x L → List.Mem y M → Or (r.eqv x y) (r.Divides (r.sub x y) r.one)) →
      (polyRing r).eqv (rootProduct r L) (rootProduct r M) →
        ∀ k j, Counts T L k → Counts T M j → Eq k j :=
  let P := polyRing r
  have lawP : P.Laws := polyRingLaws law
  List.rec (motive := fun L => ∀ M : List B,
      (∀ x y, List.Mem x L → List.Mem y M → Or (r.eqv x y) (r.Divides (r.sub x y) r.one)) →
      P.eqv (rootProduct r L) (rootProduct r M) →
        ∀ k j, Counts T L k → Counts T M j → Eq k j)
    (fun M _ => List.casesOn (motive := fun M => P.eqv (rootProduct r List.nil)
          (rootProduct r M) → ∀ k j, Counts T List.nil k → Counts T M j → Eq k j) M
      (fun _ _ _ h g => h.eq_zero.trans g.eq_zero.symm)
      (fun y M e => False.elim (nontrivial (law.trans
        (law.symm (isMonic_rootProduct law (List.cons y M)).top)
        (law.trans (law.symm (e (List.cons y M).length))
          ((IsMonic.one (r := r) law).above _ (Nat.succ_pos M.length)))))))
    (fun x L ih M apart e k j h g =>
      (split_off_linear law hT x M (fun y m => apart x y (List.Mem.head L) m)).elim
        (fun u => False.elim (u.elim (fun a ha =>
          have hom := eval_isRingHom law x
          have root : r.eqv (eval r.toCommSemiringOps (rootProduct r M) x) r.zero :=
            law.trans (hom.congr (lawP.symm e))
              (law.trans (hom.map_mul (linear r x) (rootProduct r L))
                (law.trans (law.mul_congr (law.trans (eval_linear law x x) (law.add_neg x))
                  (law.refl _)) (law.zero_mul _)))
          nontrivial (law.trans ha (law.trans (law.mul_congr root (law.refl a))
            (law.zero_mul a))))))
        (fun s => s.elim (fun M' hM =>
          have rest := ih M' (fun y z my mz => apart y z (List.Mem.tail x my)
              (hM.right.left z mz))
            (linear_mul_cancel law x (lawP.trans e hM.left))
          have numbers := hM.right.right j g
          h.cons_cases.elim
            (fun t => t.right.elim (fun i hi => (numbers.left t.left).elim (fun l hl =>
              hi.left.trans ((congrArg Nat.succ (rest i l hi.right hl.right)).trans
                hl.left.symm))))
            (fun f => rest k j f.right (numbers.right f.left))))) L

end Omega.CoeffList
