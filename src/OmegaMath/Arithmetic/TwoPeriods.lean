/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Arithmetic.Euclidean.Division
import OmegaInit.Data.Nat.Dvd
public import OmegaInit.Data.Nat.Gcd
import OmegaInit.Data.Nat.Lemmas

/-! Omega original.

The Fine–Wilf theorem for sequences up to an equivalence relation. A finite segment with two
periods `p` and `q` and length at least `p + q - gcd p q` has the period `gcd p q`. Equality is
replaced by an arbitrary equivalence relation, so nothing has to be decided.
-/

@[expose] public section

namespace Omega.Arithmetic
open Omega

variable {A : Type u} (E : A → A → Prop) (f : Nat → A)

/-- The terms with index below `length` repeat with the given period, up to `E`. -/
def PeriodicBelow (length period : Nat) : Prop :=
  ∀ k, Nat.lt (k.add period) length → E (f (k.add period)) (f k)

/-- Two periods of a segment that is long enough force agreement on the residue classes of their
greatest common divisor. -/
def ResiduesAgree (p q : Nat) : Prop :=
  ∀ length, Nat.le (p.add q) (length.add (Nat.gcd p q)) →
    PeriodicBelow E f length p → PeriodicBelow E f length q →
    ∀ i j, Nat.lt i length → Nat.lt j length →
      Eq (i.mod (Nat.gcd p q)) (j.mod (Nat.gcd p q)) → E (f i) (f j)

variable {E f} (refl : ∀ a, E a a) (symm : ∀ {a b}, E a b → E b a)
  (trans : ∀ {a b c}, E a b → E b c → E a c)

include refl trans in
private theorem to_residue {length period : Nat} (h : PeriodicBelow E f length period) {i : Nat}
    (inside : Nat.lt i length) : E (f i) (f (i.mod period)) :=
  let r := i.mod period
  have down : ∀ k, Nat.lt (r.add (period.mul k)) length →
      E (f (r.add (period.mul k))) (f r) := fun k =>
    Nat.rec (motive := fun k => Nat.lt (r.add (period.mul k)) length →
        E (f (r.add (period.mul k))) (f r)) (fun _ => refl _)
      (fun k ih small =>
        have split : Eq (r.add (period.mul k.succ)) ((r.add (period.mul k)).add period) :=
          (Nat.add_assoc r (period.mul k) period).symm
        have small := Eq.subst (motive := fun n => Nat.lt n length) split small
        Eq.subst (motive := fun n => E (f n) (f r)) split.symm
          (trans (h _ small) (ih (Nat.lt_of_le_of_lt (Nat.le_add_right _ period) small)))) k
  have parts : Eq (r.add (period.mul (i.div period))) i := Nat.mod_add_div i period
  Eq.subst (motive := fun n => E (f n) (f r)) parts
    (down _ (Eq.subst (motive := fun n => Nat.lt n length) parts.symm inside))

include refl symm trans in
private theorem agree_same (p : Nat) : ResiduesAgree E f p p := fun _ _ h _ i j hi hj same =>
  have same : Eq (i.mod p) (j.mod p) :=
    Eq.subst (motive := fun g => Eq (i.mod g) (j.mod g)) (Nat.gcd_self p) same
  trans (to_residue refl trans h hi)
    (Eq.subst (motive := fun r => E (f r) (f j)) same.symm (symm (to_residue refl trans h hj)))

private theorem agree_swap {p q : Nat} (h : ResiduesAgree E f p q) : ResiduesAgree E f q p :=
  fun length enough hq hp i j hi hj same =>
    h length (Eq.subst (motive := fun t => Nat.le t _) (Nat.add_comm q p)
        (Eq.subst (motive := fun g => Nat.le (q.add p) (length.add g)) (Nat.gcd_comm q p) enough))
      hp hq i j hi hj
      (Eq.subst (motive := fun g => Eq (i.mod g) (j.mod g)) (Nat.gcd_comm q p) same)

include refl symm trans in
private theorem agree_step {d q : Nat} (hd : Nat.lt Nat.zero d) (hq : Nat.lt Nat.zero q)
    (h : ResiduesAgree E f d q) : ResiduesAgree E f (q.add d) q :=
  fun length enough perSum perQ i j hi hj same =>
    let g := Nat.gcd d q
    have sameGcd : Eq (Nat.gcd (q.add d) q) g := Nat.gcd_self_add_left q d
    have enough : Nat.le ((q.add d).add q) (length.add g) :=
      Eq.subst (motive := fun t => Nat.le ((q.add d).add q) (length.add t)) sameGcd enough
    have same : Eq (i.mod g) (j.mod g) :=
      Eq.subst (motive := fun t => Eq (i.mod t) (j.mod t)) sameGcd same
    have small : Nat.le g d := Nat.gcd_le_left q hd
    have long : Nat.le q length := Nat.le_of_add_le_add_right (Nat.le_trans
      (Nat.add_le_add_right (Nat.le_add_right q d) q)
      (Nat.le_trans enough (Nat.add_le_add_left (Nat.gcd_le_right d hq) length)))
    (Nat.exists_eq_add_of_le long).elim (fun rest hrest =>
      have enoughRest : Nat.le (d.add q) (rest.add g) := Nat.le_of_add_le_add_left (a := q)
        (Eq.subst (motive := fun t => Nat.le t (q.add (rest.add g))) (Nat.add_assoc q d q)
          (Eq.subst (motive := Nat.le ((q.add d).add q)) (Nat.add_assoc q rest g)
            (Eq.subst (motive := fun t => Nat.le ((q.add d).add q) (t.add g)) hrest enough)))
      have qRest : Nat.le q rest := Nat.le_of_add_le_add_left (a := d)
        (Nat.le_trans enoughRest (Eq.subst (motive := Nat.le (rest.add g)) (Nat.add_comm rest d)
          (Nat.add_le_add_left small rest)))
      have inside : ∀ {k}, Nat.lt k rest → Nat.lt (k.add q) length := fun {k} hk =>
        Eq.subst (motive := Nat.lt (k.add q)) ((Nat.add_comm rest q).trans hrest.symm)
          (Nat.add_lt_add_right hk q)
      have perRest : PeriodicBelow E f rest d := fun k hk =>
        have whole : Eq ((k.add d).add q) (k.add (q.add d)) :=
          (Nat.add_assoc k d q).trans (congrArg k.add (Nat.add_comm d q))
        trans (symm (perQ (k.add d) (inside hk)))
          (Eq.subst (motive := fun n => E (f n) (f k)) whole.symm
            (perSum k (Eq.subst (motive := fun n => Nat.lt n length) whole (inside hk))))
      have perRestQ : PeriodicBelow E f rest q := fun k hk => perQ k
        (Nat.lt_of_lt_of_le hk (Nat.le_trans (Nat.le_add_left rest q)
          (Nat.le_of_eq hrest.symm)))
      have shift : ∀ i, Nat.lt i length → Exists (fun k => And (Nat.lt k rest)
          (And (Eq (k.mod g) (i.mod g)) (E (f i) (f k)))) := fun i hi =>
        (Nat.lt_or_ge i rest).elim
          (fun l => Exists.intro i (And.intro l (And.intro rfl (refl _))))
          (fun late => (Nat.exists_eq_add_of_le' (Nat.le_trans qRest late)).elim (fun k hk =>
            Exists.intro k (And.intro
              (Nat.lt_of_add_lt_add_right (Eq.subst (motive := Nat.lt (k.add q))
                (hrest.trans (Nat.add_comm q rest))
                (Eq.subst (motive := fun n => Nat.lt n length) hk hi)))
              (And.intro
                ((Nat.gcd_dvd_right d q).elim (fun c hc =>
                  (Nat.add_mul_mod_self_left k g c).symm.trans
                    (congrArg (fun n : Nat => n.mod g) ((congrArg k.add hc).symm.trans hk.symm))))
                (Eq.subst (motive := fun n => E (f n) (f k)) hk.symm
                  (perQ k (Eq.subst (motive := fun n => Nat.lt n length) hk hi)))))))
      (shift i hi).elim (fun i' hi' => (shift j hj).elim (fun j' hj' =>
        trans hi'.right.right (trans
          (h rest enoughRest perRest perRestQ i' j' hi'.left hj'.left
            (hi'.right.left.trans (same.trans hj'.right.left.symm)))
          (symm hj'.right.right)))))

include refl symm trans in
/-- **Two periods up to an equivalence relation.** If a segment of length at least
`p + q - gcd p q` has the periods `p` and `q` up to `E`, then its terms agree up to `E` whenever
their indices agree modulo `gcd p q`. -/
theorem residuesAgree {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q) :
    ResiduesAgree E f p q :=
  strongInduction (P := fun size => ∀ p q, Eq (p.add q) size → Nat.lt Nat.zero p →
      Nat.lt Nat.zero q → ResiduesAgree E f p q)
    (fun _ ih p q hs hp hq =>
      have larger : ∀ {a b : Nat}, Nat.lt Nat.zero b → Nat.lt b a → Eq (a.add b) (p.add q) →
          ResiduesAgree E f a b := fun {_ b} hb l sum =>
        (Nat.exists_eq_add_of_le (Nat.le_of_lt l)).elim (fun d hd =>
          have positive : Nat.lt Nat.zero d := Nat.pos_of_lt_add_right
            (Eq.subst (motive := Nat.lt b) hd l)
          have less : Nat.lt (d.add b) (p.add q) := Eq.subst (motive := Nat.lt (d.add b)) sum
            (Nat.add_lt_add_right (Eq.subst (motive := Nat.lt d) hd.symm
              (Nat.lt_add_of_pos_left hb)) b)
          Eq.subst (motive := fun a => ResiduesAgree E f a b) hd.symm
            (agree_step refl symm trans positive hb
              (ih _ (Eq.subst (motive := Nat.lt (d.add b)) hs less) d b rfl positive hb)))
      (Nat.lt_trichotomy p q).elim
        (fun l => agree_swap (larger hp l (Nat.add_comm q p)))
        (fun rest => rest.elim
          (fun e => Eq.subst (motive := ResiduesAgree E f p) e (agree_same refl symm trans p))
          (fun l => larger hq l rfl))) (p.add q) p q rfl hp hq

/-- The window `p + q - gcd p q` and the greatest common divisor add up to `p + q`. -/
theorem window_add_gcd {p q : Nat} (hp : Nat.lt Nat.zero p) :
    Eq (((p.add q).sub (Nat.gcd p q)).add (Nat.gcd p q)) (p.add q) :=
  Nat.sub_add_cancel (Nat.le_trans (Nat.gcd_le_left q hp) (Nat.le_add_right p q))

/-- Every position of the first period lies in the window. -/
theorem left_le_window {p q : Nat} (hq : Nat.lt Nat.zero q) :
    Nat.le p ((p.add q).sub (Nat.gcd p q)) :=
  Nat.le_sub_of_add_le (Nat.add_le_add_left (Nat.gcd_le_right p hq) p)

/-- Every position of the second period lies in the window. -/
theorem right_le_window {p q : Nat} (hp : Nat.lt Nat.zero p) :
    Nat.le q ((p.add q).sub (Nat.gcd p q)) :=
  Nat.le_sub_of_add_le (Eq.subst (motive := Nat.le (q.add (Nat.gcd p q))) (Nat.add_comm q p)
    (Nat.add_le_add_left (Nat.gcd_le_left q hp) q))

include refl symm trans in
/-- **Agreement from a finite window.** Two sequences with the periods `p` and `q` that agree up
to `E` on the first `p + q - gcd p q` terms agree up to `E` everywhere. -/
theorem agree_of_window {p q : Nat} (hp : Nat.lt Nat.zero p) (hq : Nat.lt Nat.zero q)
    {l r : Nat → A} (hl : ∀ k, Eq (l (k.mod p)) (l k)) (hr : ∀ k, Eq (r (k.mod q)) (r k))
    (window : ∀ k, Nat.lt k ((p.add q).sub (Nat.gcd p q)) → E (l k) (r k)) (n : Nat) :
    E (l n) (r n) :=
  let size := (p.add q).sub (Nat.gcd p q)
  have same : ∀ {a b : A}, Eq a b → E a b := fun {a _} h =>
    Eq.subst (motive := E a) h (refl a)
  have shiftL : ∀ k, Eq (l (k.add p)) (l k) := fun k =>
    (hl (k.add p)).symm.trans ((congrArg l (Nat.add_mod_right k p)).trans (hl k))
  have shiftR : ∀ k, Eq (r (k.add q)) (r k) := fun k =>
    (hr (k.add q)).symm.trans ((congrArg r (Nat.add_mod_right k q)).trans (hr k))
  have second : PeriodicBelow E l size q := fun k hk =>
    trans (window _ hk) (trans (same (shiftR k))
      (symm (window k (Nat.lt_of_le_of_lt (Nat.le_add_right k q) hk))))
  have insideP := Nat.lt_of_lt_of_le (Nat.mod_lt n hp) (left_le_window (p := p) hq)
  have insideQ := Nat.lt_of_lt_of_le (Nat.mod_lt n hq) (right_le_window (q := q) hp)
  trans (same (hl n).symm) (trans
    (residuesAgree refl symm trans hp hq size (Nat.le_of_eq (window_add_gcd hp).symm)
      (fun k _ => same (shiftL k)) second (n.mod p) (n.mod q) insideP insideQ
      ((Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left p q)).trans
        (Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right p q)).symm))
    (trans (window _ insideQ) (same (hr n))))

end Omega.Arithmetic
