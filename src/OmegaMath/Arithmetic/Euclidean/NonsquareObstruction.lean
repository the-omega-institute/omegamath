/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division

/-!
Omega original.

The square root of a natural number that is not a square is not a quotient of natural numbers, in
denominator-cleared form.
-/

noncomputable section

@[expose] public section

namespace Omega.Arithmetic

/-- From `m² = D n²` with `n > 0`, division with remainder `m = n q + r` gives `w² = D r²` for
`w = D n - q m`, and `r = 0` makes `D` the square of `q`. -/
private theorem descent {D m n : Nat} (hn : Nat.lt Nat.zero n)
    (h : Eq (m.mul m) (D.mul (n.mul n))) :
    Exists (fun r : Nat => Exists (fun w : Nat => And (Nat.lt r n)
      (And (Eq (w.mul w) (D.mul (r.mul r)))
      (Eq r Nat.zero → Exists (fun q : Nat => Eq (q.mul q) D))))) :=
  let q := (divMod m n).quotient
  let r := (divMod m n).remainder
  have spec := divMod_spec m n hn
  have hnn : Nat.lt Nat.zero (n.mul n) := mul_pos hn hn
  have split : Eq ((n.mul (q.mul m)).add (m.mul r)) (n.mul (D.mul n)) :=
    (congrArg (fun x : Nat => x.add (m.mul r))
      ((congrArg n.mul (Nat.mul_comm q m)).trans (Nat.mul_left_comm n m q))).trans
      ((Nat.mul_add m (n.mul q) r).symm.trans
        ((congrArg m.mul spec.left.symm).trans (h.trans (Nat.mul_left_comm D n n))))
  (Nat.le.dest (Nat.le_of_mul_le_mul_left (Nat.le.intro split) hn)).elim (fun w hw =>
    have cross : Eq (n.mul w) (m.mul r) := Nat.add_left_cancel
      ((Nat.mul_add n (q.mul m) w).symm.trans ((congrArg n.mul hw).trans split.symm))
    have square : Eq (w.mul w) (D.mul (r.mul r)) := Nat.eq_of_mul_eq_mul_left hnn
      ((Nat.square_mul n w).symm.trans ((congrArg (fun x : Nat => x.mul x) cross).trans
        ((Nat.square_mul m r).trans ((congrArg (fun x : Nat => x.mul (r.mul r)) h).trans
          ((Nat.mul_assoc D (n.mul n) (r.mul r)).trans
            (Nat.mul_left_comm D (n.mul n) (r.mul r)))))))
    Exists.intro r (Exists.intro w (And.intro spec.right (And.intro square (fun z =>
      have whole : Eq m (n.mul q) := spec.left.trans (congrArg (n.mul q).add z)
      Exists.intro q (Nat.eq_of_mul_eq_mul_left hnn ((Nat.square_mul n q).symm.trans
        ((congrArg (fun x : Nat => x.mul x) whole.symm).trans
          (h.trans (Nat.mul_comm D (n.mul n)))))))))))

/-- A natural number `D` is not a square exactly when `m² = D n²` has only solutions with
`n = 0`. -/
theorem nonsquare_iff {D : Nat} : Iff (∀ q : Nat, Not (Eq (q.mul q) D))
    (∀ m n : Nat, Eq (m.mul m) (D.mul (n.mul n)) → Eq n Nat.zero) :=
  Iff.intro
    (fun hD m n => strongInduction
      (P := fun n => ∀ m : Nat, Eq (m.mul m) (D.mul (n.mul n)) → Eq n Nat.zero)
      (fun n smaller _ h => (Nat.eq_zero_or_pos n).elim (fun z => z)
        (fun hn => (descent hn h).elim (fun r e => e.elim (fun w g =>
          (g.right.right (smaller r g.left w g.right.left)).elim
            (fun q hq => False.elim (hD q hq)))))) n m)
    (fun h q e => Nat.succ_ne_zero Nat.zero (h q Nat.one (e.trans
      ((Nat.mul_one D).symm.trans (congrArg D.mul (Nat.one_mul Nat.one).symm)))))

/-- Two is not a square. -/
theorem two_nonsquare (q : Nat) : Not (Eq (q.mul q) Nat.one.succ) :=
  Nat.rec (motive := fun q : Nat => Not (Eq (q.mul q) Nat.one.succ))
    (fun h => Nat.succ_ne_zero Nat.one h.symm)
    (fun q _ => Nat.rec (motive := fun q : Nat => Not (Eq (q.succ.mul q.succ) Nat.one.succ))
      (fun h => Nat.succ_ne_zero Nat.zero (Nat.succ.inj h.symm))
      (fun q _ h =>
        have big : Nat.le Nat.one.succ.succ (q.succ.succ.mul q.succ.succ) :=
          have two : Nat.le Nat.one.succ q.succ.succ :=
            Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le q))
          Nat.le_trans (Nat.le.step (Nat.le_refl Nat.one.succ.succ)) (Nat.mul_le_mul two two)
        lt_irrefl Nat.one.succ (Eq.subst (motive := Nat.le Nat.one.succ.succ) h big)) q) q

/-- If `m² = 2 n²`, then `n = 0`. -/
theorem eq_zero_of_square_eq_two_mul_square {m n : Nat}
    (h : Eq (m.mul m) (Nat.one.succ.mul (n.mul n))) : Eq n Nat.zero :=
  nonsquare_iff.mp two_nonsquare m n h

end Omega.Arithmetic
