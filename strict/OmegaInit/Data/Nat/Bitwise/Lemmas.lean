module
prelude
public import OmegaInit.Core
public import OmegaInit.Tactics
public import OmegaInit.Data.NeZero
public import OmegaInit.Data.Nat.Bitwise.Basic
import all OmegaInit.Data.Nat.Bitwise.Basic
import OmegaInit.Data.Nat.Basic
import OmegaInit.Data.Nat.Lemmas
import OmegaInit.Data.Nat.Log2
import OmegaInit.Data.Nat.Div.Basic
import OmegaInit.Data.Nat.Dvd
import OmegaInit.Data.Nat.Mod
import OmegaInit.SimpLemmas
import OmegaInit.Data.Bool
import OmegaInit.WF
import all OmegaInit.Prelude

noncomputable section

@[expose] public section

namespace Omega.Nat

attribute [local semireducible] Nat.bitwise Nat.div

private def steps (f : Bool → Bool → Bool) : Nat → Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => Nat.zero)
    (fun _ prev a b => Nat.casesOn (motive := fun _ => Nat) a
      (Bool.casesOn (motive := fun _ => Nat) (f Bool.false Bool.true) Nat.zero b)
      (fun i => Nat.casesOn (motive := fun _ => Nat) b
        (Bool.casesOn (motive := fun _ => Nat) (f Bool.true Bool.false) Nat.zero (Nat.succ i))
        (fun j =>
          let x := Nat.succ i
          let y := Nat.succ j
          let one := Nat.succ Nat.zero
          let two := Nat.succ one
          let r := prev (Nat.div x two) (Nat.div y two)
          let bit := f (Nat.beq (Nat.mod x two) one) (Nat.beq (Nat.mod y two) one)
          Bool.casesOn (motive := fun _ => Nat) bit (Nat.add r r) (Nat.succ (Nat.add r r)))))

private theorem choose_lt (b : Bool) {u v limit : Nat} (hu : Nat.lt u limit) (hv : Nat.lt v limit) :
    Nat.lt (Bool.casesOn (motive := fun _ => Nat) b u v) limit :=
  Bool.casesOn (motive := fun t => Nat.lt (Bool.casesOn (motive := fun _ => Nat) t u v) limit) b hu hv

private theorem zero_lt_bound {x lim : Nat} (h : Nat.lt x lim) : Nat.lt zero lim :=
  Nat.le_trans (succ_le_succ (zero_le x)) h

private theorem half_lt {x n : Nat} (h : Nat.lt x (Nat.pow (succ (succ zero)) (succ n))) :
    Nat.lt (Nat.div x (succ (succ zero))) (Nat.pow (succ (succ zero)) n) :=
  (div_lt_iff_lt_mul (succ_le_succ (zero_le (succ zero)))).mpr h

private theorem doubled_lt {r limit : Nat} (h : Nat.lt r limit) :
    Nat.lt (succ (Nat.add r r)) (Nat.mul limit (succ (succ zero))) :=
  Eq.subst (motive := fun k => Nat.lt (succ (Nat.add r r)) k) (Nat.mul_two limit).symm
    (Eq.subst (motive := fun k => Nat.le k (Nat.add limit limit)) (succ_add r (succ r))
      (add_le_add h h))

/-- The bound on the left operand is needed only when the operation can return that operand at a zero right argument. -/
private def left_bound (f : Bool → Bool → Bool) (x limit : Nat) : Prop :=
  Eq (f Bool.true Bool.false) Bool.true → Nat.lt x limit

private theorem steps_small (f : Bool → Bool → Bool) (fuel : Nat) :
    ∀ n x y, left_bound f x (Nat.pow (succ (succ zero)) n) → Nat.lt y (Nat.pow (succ (succ zero)) n) →
      Nat.lt (steps f fuel x y) (Nat.pow (succ (succ zero)) n) :=
  Nat.rec (motive := fun fuel => ∀ n x y, left_bound f x (Nat.pow (succ (succ zero)) n) →
      Nat.lt y (Nat.pow (succ (succ zero)) n) → Nat.lt (steps f fuel x y) (Nat.pow (succ (succ zero)) n))
    (fun _ _ _ _ hy => zero_lt_bound hy)
    (fun fuel previous n x y =>
      let two := succ (succ zero)
      let limit := Nat.pow two n
      Nat.casesOn (motive := fun x => left_bound f x limit → Nat.lt y limit →
          Nat.lt (steps f (succ fuel) x y) limit) x
        (fun _ hy => choose_lt (f Bool.false Bool.true) (zero_lt_bound hy) hy)
        (fun i => Nat.casesOn (motive := fun y => left_bound f (succ i) limit → Nat.lt y limit →
            Nat.lt (steps f (succ fuel) (succ i) y) limit) y
          (fun hx hy =>
            Bool.casesOn (motive := fun b => Eq (f Bool.true Bool.false) b →
                Nat.lt (Bool.casesOn (motive := fun _ => Nat) b zero (succ i)) limit)
              (f Bool.true Bool.false) (fun _ => hy) hx Omega.rfl)
          (fun j =>
            Nat.casesOn (motive := fun n => left_bound f (succ i) (Nat.pow two n) → Nat.lt (succ j) (Nat.pow two n) →
                Nat.lt (steps f (succ fuel) (succ i) (succ j)) (Nat.pow two n)) n
              (fun _ hy => False.elim (not_succ_le_zero j (le_of_succ_le_succ hy)))
              (fun k hx hy =>
                let x := succ i
                let y := succ j
                let r := steps f fuel (Nat.div x two) (Nat.div y two)
                let bit := f (Nat.beq (Nat.mod x two) (succ zero)) (Nat.beq (Nat.mod y two) (succ zero))
                have recursive := previous k (Nat.div x two) (Nat.div y two) (fun e => half_lt (hx e)) (half_lt hy)
                have hi := doubled_lt recursive
                choose_lt bit (Nat.le_trans (Nat.le.step (Nat.le_refl (succ (Nat.add r r)))) hi) hi)))) fuel

theorem bitwise_lt_two_pow {x n y : Nat} {f : Bool → Bool → Bool}
    (left : Nat.lt x (Nat.pow (succ (succ zero)) n)) (right : Nat.lt y (Nat.pow (succ (succ zero)) n)) :
    Nat.lt (bitwise f x y) (Nat.pow (succ (succ zero)) n) :=
  steps_small f (succ x) n x y (fun _ => left) right

theorem and_lt_two_pow (x : Nat) {y n : Nat} (right : Nat.lt y (Nat.pow (succ (succ zero)) n)) :
    Nat.lt (Nat.land x y) (Nat.pow (succ (succ zero)) n) :=
  steps_small Bool.and (succ x) n x y (fun e => False.elim (Bool.ne_false_of_eq_true e Omega.rfl)) right

theorem or_lt_two_pow {x y n : Nat} (left : Nat.lt x (Nat.pow (succ (succ zero)) n))
    (right : Nat.lt y (Nat.pow (succ (succ zero)) n)) : Nat.lt (Nat.lor x y) (Nat.pow (succ (succ zero)) n) :=
  bitwise_lt_two_pow left right

private theorem shift_inside (x n : Nat) : Eq (Nat.shiftRight x (succ n)) (Nat.shiftRight (Nat.div x (succ (succ zero))) n) :=
  Nat.rec (motive := fun n => Eq (Nat.shiftRight x (succ n)) (Nat.shiftRight (Nat.div x (succ (succ zero))) n))
    Omega.rfl (fun _ ih => congrArg (fun z => Nat.div z (succ (succ zero))) ih) n

theorem testBit_succ (x i : Nat) : Eq (testBit x (succ i)) (testBit (Nat.div x (succ (succ zero))) i) :=
  congrArg (fun k => Bool.not (Nat.beq (Nat.land (succ zero) k) zero)) (shift_inside x i)

private theorem one_bit : Eq (testBit (succ zero) zero) Bool.true := Omega.rfl

theorem testBit_add_one (x i : Nat) : Eq (testBit x (Nat.add i (succ zero)))
    (testBit (Nat.div x (succ (succ zero))) i) := testBit_succ x i

theorem testBit_div_two (x i : Nat) : Eq (testBit (Nat.div x (succ (succ zero))) i)
    (testBit x (Nat.add i (succ zero))) := (testBit_add_one x i).symm

private theorem set_bit_of_pos (fuel : Nat) : ∀ x, Nat.lt x fuel → Nat.lt zero x →
    Exists (fun i => Eq (testBit x i) Bool.true) :=
  Nat.rec (motive := fun fuel => ∀ x, Nat.lt x fuel → Nat.lt zero x → Exists (fun i => Eq (testBit x i) Bool.true))
    (fun x h _ => False.elim (not_succ_le_zero x h))
    (fun fuel ih x bound =>
      Nat.casesOn (motive := fun x => Nat.lt x (succ fuel) → Nat.lt zero x →
          Exists (fun i => Eq (testBit x i) Bool.true)) x
        (fun _ h => False.elim (not_succ_le_zero zero h))
        (fun a => Nat.casesOn (motive := fun a => Nat.lt (succ a) (succ fuel) → Nat.lt zero (succ a) →
            Exists (fun i => Eq (testBit (succ a) i) Bool.true)) a
          (fun _ _ => Exists.intro zero one_bit)
          (fun k h pos =>
            let two := succ (succ zero)
            let n := succ (succ k)
            have q_bound : Nat.lt (Nat.div n two) fuel :=
              Nat.le_trans (div_lt_self pos Nat.one_lt_two) (le_of_succ_le_succ h)
            have q_pos : Nat.lt zero (Nat.div n two) := (le_div_iff_mul_le Nat.zero_lt_two).mpr
              (Eq.subst (motive := fun t => Nat.le t n) (Nat.one_mul two).symm
                (succ_le_succ (succ_le_succ (zero_le k))))
            (ih (Nat.div n two) q_bound q_pos).elim fun i bit =>
              Exists.intro (succ i) ((testBit_succ n i).trans bit))) bound) fuel

theorem exists_testBit_of_ne_zero {x : Nat} (xnz : Ne x zero) : Exists (fun i => Eq (testBit x i) Bool.true) :=
  set_bit_of_pos (succ x) x (Nat.le_refl _) (Nat.lt_of_not_ge (fun h => xnz (Nat.le_antisymm h (zero_le x))))

theorem exists_ge_and_testBit_of_ge_two_pow {n x : Nat} (p : Nat.le (Nat.pow (succ (succ zero)) n) x) :
    Exists (fun i => And (Nat.le n i) (Eq (testBit x i) Bool.true)) :=
  (Nat.rec (motive := fun n => ∀ x, Nat.le (Nat.pow (succ (succ zero)) n) x →
      Exists (fun i => And (Nat.le n i) (Eq (testBit x i) Bool.true)))
    (fun x h => (set_bit_of_pos (succ x) x (Nat.le_refl _) h).elim fun i bit =>
      Exists.intro i (And.intro (zero_le i) bit))
    (fun n ih x h =>
      let two := succ (succ zero)
      have lower : Nat.le (Nat.pow two n) (Nat.div x two) := (le_div_iff_mul_le Nat.zero_lt_two).mpr h
      (ih (Nat.div x two) lower).elim fun i b =>
        Exists.intro (succ i) (And.intro (succ_le_succ b.left) ((testBit_succ x i).trans b.right))) n) x p

theorem lt_pow_two_of_testBit {n : Nat} (x : Nat)
    (p : ∀ i, Nat.le n i → Eq (testBit x i) Bool.false) : Nat.lt x (Nat.pow (succ (succ zero)) n) :=
  Nat.lt_of_not_ge (fun h => (exists_ge_and_testBit_of_ge_two_pow h).elim fun i b =>
    Bool.ne_false_of_eq_true b.right (p i b.left))

theorem zero_testBit (i : Nat) : Eq (testBit zero i) Bool.false :=
  Nat.rec (motive := fun i => Eq (testBit zero i) Bool.false) Omega.rfl
    (fun j ih => (testBit_succ zero j).trans
      ((congrArg (fun q => testBit q j) (Nat.zero_div (succ (succ zero)))).trans ih)) i

theorem ge_two_pow_of_testBit {i x : Nat} (p : Eq (testBit x i) Bool.true) :
    Nat.le (Nat.pow (succ (succ zero)) i) x :=
  (Nat.rec (motive := fun i => ∀ x, Eq (testBit x i) Bool.true → Nat.le (Nat.pow (succ (succ zero)) i) x)
    (fun x => Nat.casesOn (motive := fun x => Eq (testBit x zero) Bool.true → Nat.le (succ zero) x) x
      (fun h => False.elim (Bool.ne_false_of_eq_true h (zero_testBit zero)))
      (fun k _ => succ_le_succ (zero_le k)))
    (fun i ih x h => (le_div_iff_mul_le Nat.zero_lt_two).mp
      (ih (Nat.div x (succ (succ zero))) ((testBit_succ x i).symm.trans h))) i) x p

theorem testBit_lt_two_pow {x i : Nat} (lt : Nat.lt x (Nat.pow (succ (succ zero)) i)) :
    Eq (testBit x i) Bool.false :=
  Bool.casesOn (motive := fun bit => Eq (testBit x i) bit → Eq bit Bool.false) (testBit x i)
    (fun _ => Omega.rfl) (fun h => False.elim (Nat.not_le_of_lt lt (ge_two_pow_of_testBit h))) Omega.rfl

theorem testBit_of_two_pow_le_and_two_pow_add_one_gt {n i : Nat}
    (hle : Nat.le (Nat.pow (succ (succ zero)) i) n)
    (hgt : Nat.lt n (Nat.pow (succ (succ zero)) (Nat.add i (succ zero)))) : Eq (testBit n i) Bool.true :=
  (exists_ge_and_testBit_of_ge_two_pow hle).elim fun j witness =>
    have atMost : Nat.le j i := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge (fun higher =>
      Nat.not_le_of_lt hgt (Nat.le_trans (Nat.pow_le_pow_right Nat.zero_lt_two higher)
        (ge_two_pow_of_testBit witness.right))))
    (congrArg (testBit n) (Nat.le_antisymm witness.left atMost)).trans witness.right

private theorem bool_of_binary (r : Nat) (small : Nat.lt r (succ (succ zero))) :
    Eq (Bool.casesOn (motive := fun _ => Nat) (Nat.beq r (succ zero)) zero (succ zero)) r :=
  (Nat.casesOn (motive := fun r => Nat.lt r (succ (succ zero)) →
      Eq (Bool.casesOn (motive := fun _ => Nat) (Nat.beq r (succ zero)) zero (succ zero)) r) r
    (fun _ => Omega.rfl)
    (fun d => Nat.casesOn (motive := fun d => Nat.lt (succ d) (succ (succ zero)) →
        Eq (Bool.casesOn (motive := fun _ => Nat) (Nat.beq (succ d) (succ zero)) zero (succ zero)) (succ d)) d
      (fun _ => Omega.rfl) (fun k h => False.elim (not_succ_le_zero k (le_of_succ_le_succ (le_of_succ_le_succ h)))))) small

theorem one_and_eq_mod_two (n : Nat) : Eq (Nat.land (succ zero) n) (Nat.mod n (succ (succ zero))) :=
  Nat.casesOn (motive := fun n => Eq (Nat.land (succ zero) n) (Nat.mod n (succ (succ zero)))) n
    Omega.rfl (fun k => bool_of_binary _ (Nat.mod_lt (succ k) Nat.zero_lt_two))

/-- Append a single low bit to the binary representation of the quotient. -/
private def pack (r : Nat) (b : Bool) : Nat :=
  Bool.casesOn (motive := fun _ => Nat) b (Nat.add r r) (succ (Nat.add r r))

private def digit (b : Bool) : Nat := Bool.casesOn (motive := fun _ => Nat) b zero (succ zero)

private theorem pack_as_sum (r : Nat) (b : Bool) : Eq (pack r b) (Nat.add (Nat.add r r) (digit b)) :=
  Bool.casesOn (motive := fun b => Eq (pack r b) (Nat.add (Nat.add r r) (digit b))) b Omega.rfl Omega.rfl

private theorem and_digit_le (a b : Bool) : Nat.le (digit (Bool.and a b)) (digit a) :=
  Bool.casesOn (motive := fun a => Nat.le (digit (Bool.and a b)) (digit a)) a (zero_le zero)
    (Bool.casesOn (motive := fun b => Nat.le (digit (Bool.and Bool.true b)) (succ zero)) b
      (zero_le _) (Nat.le_refl _))

private theorem steps_and_le (fuel : Nat) : ∀ x y, Nat.le (steps Bool.and fuel x y) x :=
  Nat.rec (motive := fun fuel => ∀ x y, Nat.le (steps Bool.and fuel x y) x)
    (fun x _ => zero_le x)
    (fun fuel ih x y => Nat.casesOn (motive := fun x => Nat.le (steps Bool.and (succ fuel) x y) x) x
      (zero_le zero)
      (fun i => Nat.casesOn (motive := fun y => Nat.le (steps Bool.and (succ fuel) (succ i) y) (succ i)) y
        (zero_le _)
        (fun j =>
          let x := succ i
          let y := succ j
          let q := Nat.div x 2
          let r := steps Bool.and fuel q (Nat.div y 2)
          let a := Nat.beq (Nat.mod x 2) 1
          let b := Nat.beq (Nat.mod y 2) 1
          have hr := ih q (Nat.div y 2)
          have low : Nat.le (digit (Bool.and a b)) (Nat.mod x 2) :=
            Eq.subst (motive := Nat.le (digit (Bool.and a b)))
              (bool_of_binary _ (Nat.mod_lt x Nat.zero_lt_two)) (and_digit_le a b)
          have upper : Eq (Nat.add (Nat.add q q) (Nat.mod x 2)) x :=
            (congrArg (fun t => Nat.add t (Nat.mod x 2)) (Nat.two_mul q).symm).trans (div_add_mod x 2)
          Eq.subst (motive := fun v => Nat.le v x) (pack_as_sum r (Bool.and a b)).symm
            (Eq.subst (motive := Nat.le _) upper (Nat.add_le_add (Nat.add_le_add hr hr) low))))) fuel

theorem and_le_left {n m : Nat} : Nat.le (Nat.land n m) n := steps_and_le (succ n) n m

private theorem packed_bounds (r : Nat) (b : Bool) :
    And (Nat.le (Nat.mul r (succ (succ zero))) (pack r b))
      (Nat.lt (pack r b) (Nat.mul (succ r) (succ (succ zero)))) :=
  let two := succ (succ zero)
  let base := Nat.add r r
  have upper : Eq (Nat.mul (succ r) two) (succ (succ base)) :=
    (succ_mul r two).trans (congrArg (fun z => succ (succ z)) (Nat.mul_two r))
  Bool.casesOn (motive := fun b => And (Nat.le (Nat.mul r two) (pack r b))
      (Nat.lt (pack r b) (Nat.mul (succ r) two))) b
    (And.intro (Eq.subst (motive := fun k => Nat.le k base) (Nat.mul_two r).symm (Nat.le_refl base))
      (Eq.subst (motive := Nat.lt base) upper.symm (Nat.le.step (Nat.le_refl (succ base)))))
    (And.intro (Eq.subst (motive := fun k => Nat.le k (succ base)) (Nat.mul_two r).symm (Nat.le.step (Nat.le_refl base)))
      (Eq.subst (motive := Nat.lt (succ base)) upper.symm (Nat.le_refl (succ (succ base)))))

private theorem packed_div (r : Nat) (b : Bool) : Eq (Nat.div (pack r b) (succ (succ zero))) r :=
  let bounds := packed_bounds r b
  Nat.le_antisymm (le_of_succ_le_succ ((div_lt_iff_lt_mul Nat.zero_lt_two).mpr bounds.right))
    ((le_div_iff_mul_le Nat.zero_lt_two).mpr bounds.left)

private theorem packed_mod (r : Nat) (b : Bool) : Eq (Nat.mod (pack r b) (succ (succ zero))) (digit b) :=
  let two := succ (succ zero)
  let p := pack r b
  have split := div_add_mod p two
  have canonical : Eq (Nat.add (Nat.mul two r) (digit b)) p :=
    Bool.casesOn (motive := fun b => Eq (Nat.add (Nat.mul two r) (digit b)) (pack r b)) b
      ((Nat.add_zero (Nat.mul two r)).trans (Nat.two_mul r)) (congrArg succ (Nat.two_mul r))
  Nat.add_left_cancel ((congrArg (fun q => Nat.add (Nat.mul two q) (Nat.mod p two)) (packed_div r b).symm).trans
    (split.trans canonical.symm))

private theorem bit_as_parity (x : Nat) : Eq (testBit x zero) (Nat.beq (Nat.mod x (succ (succ zero))) (succ zero)) :=
  let r := Nat.mod x (succ (succ zero))
  let P := fun r => Eq (Bool.not (Nat.beq r zero)) (Nat.beq r (succ zero))
  have parity : ∀ v, Nat.lt v (succ (succ zero)) → P v :=
    fun v => Nat.casesOn (motive := fun v => Nat.lt v (succ (succ zero)) → P v) v (fun _ => Omega.rfl)
      (fun d => Nat.casesOn (motive := fun d => Nat.lt (succ d) (succ (succ zero)) → P (succ d)) d
        (fun _ => Omega.rfl) (fun k h => False.elim (not_succ_le_zero k (le_of_succ_le_succ (le_of_succ_le_succ h)))))
  (congrArg (fun t => Bool.not (Nat.beq t zero)) (one_and_eq_mod_two x)).trans (parity r (Nat.mod_lt x Nat.zero_lt_two))

private theorem packed_test_zero (r : Nat) (b : Bool) : Eq (testBit (pack r b) zero) b :=
  (bit_as_parity (pack r b)).trans ((congrArg (fun t => Nat.beq t (succ zero)) (packed_mod r b)).trans
    (Bool.casesOn (motive := fun b => Eq (Nat.beq (digit b) (succ zero)) b) b Omega.rfl Omega.rfl))

private theorem packed_test_succ (r : Nat) (b : Bool) (i : Nat) : Eq (testBit (pack r b) (succ i)) (testBit r i) :=
  (testBit_succ (pack r b) i).trans (congrArg (fun t => testBit t i) (packed_div r b))

private theorem bit_congr (f : Bool → Bool → Bool) {a b c d : Bool} (left : Eq a b) (right : Eq c d) :
    Eq (f a c) (f b d) := (congrArg (fun t => f t c) left).trans (congrArg (f b) right)

private theorem test_zero_or (f : Bool → Bool) (h : Eq (f Bool.false) Bool.false) (x i : Nat) :
    Eq (testBit (Bool.casesOn (motive := fun _ => Nat) (f Bool.true) zero x) i) (f (testBit x i)) :=
  Bool.casesOn (motive := fun b => Eq (f Bool.true) b →
      Eq (testBit (Bool.casesOn (motive := fun _ => Nat) b zero x) i) (f (testBit x i))) (f Bool.true)
    (fun no => (zero_testBit i).trans (Bool.casesOn (motive := fun bit => Eq Bool.false (f bit))
      (testBit x i) h.symm no.symm))
    (fun yes => Bool.casesOn (motive := fun bit => Eq bit (f bit)) (testBit x i) h.symm yes.symm) Omega.rfl

private theorem steps_test (f : Bool → Bool → Bool) (h : Eq (f Bool.false Bool.false) Bool.false) (fuel : Nat) :
    ∀ x y i, Nat.lt x fuel → Eq (testBit (steps f fuel x y) i) (f (testBit x i) (testBit y i)) :=
  Nat.rec (motive := fun fuel => ∀ x y i, Nat.lt x fuel →
      Eq (testBit (steps f fuel x y) i) (f (testBit x i) (testBit y i)))
    (fun x _ _ bound => False.elim (not_succ_le_zero x bound))
    (fun fuel ih x y i => Nat.casesOn (motive := fun x => Nat.lt x (succ fuel) →
        Eq (testBit (steps f (succ fuel) x y) i) (f (testBit x i) (testBit y i))) x
      (fun _ => (test_zero_or (f Bool.false) h y i).trans (bit_congr f (zero_testBit i).symm Omega.rfl))
      (fun a => Nat.casesOn (motive := fun y => Nat.lt (succ a) (succ fuel) →
          Eq (testBit (steps f (succ fuel) (succ a) y) i) (f (testBit (succ a) i) (testBit y i))) y
        (fun _ => (test_zero_or (fun b => f b Bool.false) h (succ a) i).trans (bit_congr f Omega.rfl (zero_testBit i).symm))
        (fun b bound =>
          let x := succ a
          let y := succ b
          let two := succ (succ zero)
          let r := steps f fuel (Nat.div x two) (Nat.div y two)
          let bit := f (Nat.beq (Nat.mod x two) (succ zero)) (Nat.beq (Nat.mod y two) (succ zero))
          have smaller := Nat.le_trans (div_lt_self (succ_le_succ (zero_le a)) Nat.one_lt_two) (le_of_succ_le_succ bound)
          Nat.casesOn (motive := fun i => Eq (testBit (pack r bit) i) (f (testBit x i) (testBit y i))) i
            ((packed_test_zero r bit).trans (bit_congr f (bit_as_parity x).symm (bit_as_parity y).symm))
            (fun j => (packed_test_succ r bit j).trans
              ((ih (Nat.div x two) (Nat.div y two) j smaller).trans
                (bit_congr f (testBit_succ x j).symm (testBit_succ y j).symm)))))) fuel

theorem testBit_bitwise {f : Bool → Bool → Bool} (of_false_false : Eq (f Bool.false Bool.false) Bool.false)
    (x y i : Nat) : Eq (testBit (bitwise f x y) i) (f (testBit x i) (testBit y i)) :=
  steps_test f of_false_false (succ x) x y i (Nat.le_refl _)

theorem testBit_and (x y i : Nat) : Eq (testBit (Nat.land x y) i) (Bool.and (testBit x i) (testBit y i)) :=
  testBit_bitwise (f := Bool.and) Omega.rfl x y i

theorem testBit_or (x y i : Nat) : Eq (testBit (Nat.lor x y) i) (Bool.or (testBit x i) (testBit y i)) :=
  testBit_bitwise (f := Bool.or) Omega.rfl x y i

end Omega.Nat

public section
namespace Nat
export _root_.Omega.Nat (and_le_left and_lt_two_pow bitwise_lt_two_pow exists_ge_and_testBit_of_ge_two_pow exists_testBit_of_ne_zero ge_two_pow_of_testBit lt_pow_two_of_testBit one_and_eq_mod_two or_lt_two_pow testBit_add_one testBit_and testBit_bitwise testBit_div_two testBit_lt_two_pow testBit_of_two_pow_le_and_two_pow_add_one_gt testBit_or testBit_succ zero_testBit)
end Nat

namespace Omega.Nat

private theorem highestBit {n : Nat} (nz : Not (Eq n 0)) : Eq (testBit n (log2 n)) Bool.true :=
  let bounds := (log2_eq_iff nz).mp rfl
  testBit_of_two_pow_le_and_two_pow_add_one_gt bounds.left bounds.right

private theorem lowerBits (k : Nat) : ∀ i, Nat.lt i k → Eq (testBit (Nat.pow 2 k) i) Bool.false :=
  Nat.rec (motive := fun k => ∀ i, Nat.lt i k → Eq (testBit (Nat.pow 2 k) i) Bool.false)
    (fun i h => False.elim (not_succ_le_zero i h))
    (fun k ih i => Nat.casesOn (motive := fun i => Nat.lt i (Nat.succ k) →
      Eq (testBit (Nat.pow 2 k.succ) i) Bool.false) i
      (fun _ => (bit_as_parity (Nat.pow 2 k.succ)).trans
        (congrArg (fun r => Nat.beq r 1) ((congrArg (fun y => Nat.mod y 2) (Nat.mul_comm (Nat.pow 2 k) 2)).trans (Nat.mul_mod_right 2 (Nat.pow 2 k)))))
      (fun i hi => (testBit_succ (Nat.pow 2 k.succ) i).trans
        ((congrArg (fun r => testBit r i) (Nat.mul_div_cancel (Nat.pow 2 k) Nat.zero_lt_two)).trans
          (ih i (Nat.le_of_succ_le_succ hi))))) k

private theorem offBit {n m : Nat} (ne : Not (Eq n m)) : Eq (testBit (Nat.pow 2 n) m) Bool.false :=
  Decidable.byCases (dec := Nat.decLt m n) (fun lt => lowerBits n m lt)
    (fun no =>
      let h : Nat.lt n m := Nat.lt_of_not_ge (fun rev => ne (Nat.le_antisymm (Nat.le_of_not_gt no) rev))
      let scale : Nat.lt (Nat.pow 2 n) (Nat.mul (Nat.pow 2 n) 2) :=
        Eq.subst (motive := fun a => Nat.lt a (Nat.mul (Nat.pow 2 n) 2)) (Nat.mul_one _)
          (Nat.mul_lt_mul_of_pos_left Nat.one_lt_two (Nat.two_pow_pos n))
      let pos : Nat.lt (Nat.pow 2 n) (Nat.pow 2 m) := Nat.lt_of_lt_of_le scale (Nat.pow_le_pow_right Nat.zero_lt_two h)
      testBit_lt_two_pow pos)

end Omega.Nat
port_proof Nat.testBit_log2 using Omega.Nat.highestBit
port_proof Nat.testBit_two_pow_of_ne using Omega.Nat.offBit

namespace Nat
export _root_.Omega.Nat (testBit_log2 testBit_two_pow_of_ne)
end Nat

port_proof Nat.xor_lt_two_pow

namespace Nat
export _root_.Omega.Nat (xor_lt_two_pow)
end Nat

namespace Omega.Nat
attribute [local semireducible] Nat.bitwise
theorem zero_and (x : Nat) : Eq (Nat.land zero x) zero := Omega.rfl
theorem and_zero (x : Nat) : Eq (Nat.land x zero) zero :=
  Nat.casesOn (motive := fun n => Eq (Nat.land n zero) zero) x Omega.rfl (fun _ => Omega.rfl)
end Omega.Nat

port_proof Nat.testBit_add by_constructive_casts
port_proof Nat.testBit_div_two_pow by_constructive_casts
port_proof Nat.testBit_one_zero by_constructive_casts
port_proof Nat.testBit_shiftRight by_constructive_casts
port_alternative_proof Nat.mod_two_pow_shiftLeft_mod_two_pow from OmegaChecks.InitPort.Alternatives.StringPattern.Encoding
port_proof Nat.le_shiftLeft by_constructive_casts
port_proof Nat.lt_of_shiftLeft_lt by_constructive_casts
port_proof Nat.shiftLeft_eq_zero_iff by_constructive_casts
port_proof Nat.shiftLeft_pos_iff by_constructive_casts
port_proof Nat.testBit.eq_1 by_constructive_casts
port_alternative_definition Nat.div2Induction from OmegaChecks.InitPort.Alternatives.NatBits
port_proof Nat.testBit_zero using Omega.Nat.bit_as_parity
port_alternative_proof Nat.testBit_eq_decide_div_mod_eq from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.exists_testBit_ne_of_ne from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.eq_of_testBit_eq from OmegaChecks.InitPort.Alternatives.NatBits

port_proof Nat.eq_iff_testBit_eq by_constructive_casts
port_proof Nat.and_self by_constructive_casts
port_proof Nat.and_comm by_constructive_casts
port_alternative_proof Nat.zero_or from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.or_zero from OmegaChecks.InitPort.Alternatives.NatBits
port_proof Nat.or_comm by_constructive_casts
port_proof Nat.and_or_distrib_left by_constructive_casts
port_proof Nat.and_or_distrib_right by_constructive_casts
port_proof Nat.or_and_distrib_left by_constructive_casts
port_proof Nat.or_and_distrib_right by_constructive_casts
port_proof Nat.or_eq_zero_iff by_constructive_casts
port_proof Nat.or_pos_iff by_constructive_casts
port_proof Nat.instCommutativeHAnd by_constructive_casts
port_proof Nat.instCommutativeHOr by_constructive_casts
port_proof Nat.instIdempotentOpHAnd by_constructive_casts

namespace Omega.Nat
attribute [local semireducible] _root_.Nat.xor
private theorem xor_bits (x y i : Nat) :
    Eq (testBit (Nat.xor x y) i) (Bool.xor (testBit x i) (testBit y i)) :=
  let op := @Omega.bne Bool (@Omega.instBEqOfDecidableEq Bool Omega.instDecidableEqBool)
  let same : ∀ a b : Bool, Eq (op a b) (Bool.xor a b) := fun a =>
    Bool.casesOn (motive := fun a => ∀ b, Eq (op a b) (Bool.xor a b)) a
      (fun b => Bool.casesOn (motive := fun b => Eq (op Bool.false b) (Bool.xor Bool.false b)) b Omega.rfl Omega.rfl)
      (fun b => Bool.casesOn (motive := fun b => Eq (op Bool.true b) (Bool.xor Bool.true b)) b Omega.rfl Omega.rfl)
  (testBit_bitwise (f := op) Omega.rfl x y i).trans (same (testBit x i) (testBit y i))
end Omega.Nat
port_proof Nat.testBit_xor using Omega.Nat.xor_bits

port_proof Nat.zero_xor by_constructive_casts
port_proof Nat.xor_zero by_constructive_casts
port_proof Nat.xor_comm by_constructive_casts
port_proof Nat.xor_assoc by_constructive_casts
port_proof Nat.and_xor_distrib_right by_constructive_casts
port_proof Nat.and_xor_distrib_left by_constructive_casts
port_proof Nat.instCommutativeHXor by_constructive_casts
port_proof Nat.instAssociativeHXor by_constructive_casts

namespace Nat
export _root_.Omega.Nat (
  and_comm and_or_distrib_left and_or_distrib_right and_self and_xor_distrib_left
  and_xor_distrib_right and_zero div2Induction eq_iff_testBit_eq eq_of_testBit_eq
  exists_testBit_ne_of_ne instAssociativeHXor instCommutativeHAnd instCommutativeHOr
  instCommutativeHXor instIdempotentOpHAnd le_shiftLeft lt_of_shiftLeft_lt
  mod_two_pow_shiftLeft_mod_two_pow or_and_distrib_left or_and_distrib_right or_comm or_eq_zero_iff
  or_pos_iff or_zero shiftLeft_eq_zero_iff shiftLeft_pos_iff testBit_add testBit_div_two_pow
  testBit_eq_decide_div_mod_eq testBit_one_zero testBit_shiftRight testBit_xor testBit_zero xor_assoc
  xor_comm xor_zero zero_and zero_or zero_xor)
end Nat

port_alternative_proof Nat.mod_two_eq_one_iff_testBit_zero from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.mod_two_eq_zero_iff_testBit_zero from OmegaChecks.InitPort.Alternatives.NatBits
port_proof Nat.testBit_two_pow_add_gt by_constructive_casts
port_alternative_proof Nat.not_decide_mod_two_eq_one from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.testBit_two_pow_sub_one from OmegaChecks.InitPort.Alternatives.StringPattern.Encoding
port_proof Nat.and_mod_two_eq_one by_constructive_casts
port_alternative_proof Nat.or_mod_two_eq_one from OmegaChecks.InitPort.Alternatives.NatBits

namespace Nat
export _root_.Omega.Nat (
  and_mod_two_eq_one mod_two_eq_one_iff_testBit_zero mod_two_eq_zero_iff_testBit_zero
  not_decide_mod_two_eq_one or_mod_two_eq_one testBit_two_pow_add_gt testBit_two_pow_sub_one)
end Nat

port_alternative_proof Nat.testBit_mod_two_pow from OmegaChecks.InitPort.Alternatives.StringPattern.Encoding
port_proof Nat.mod_two_pos_mod_two_eq_one by_constructive_casts
port_proof Nat.and_assoc by_constructive_casts
port_proof Nat.and_two_pow_sub_one_eq_mod by_constructive_casts
port_proof Nat.and_two_pow_sub_one_of_lt_two_pow by_constructive_casts
port_proof Nat.or_self by_constructive_casts
port_proof Nat.or_assoc by_constructive_casts
port_proof Nat.decide_shiftRight_mod_two_eq_one by_constructive_casts
port_proof Nat.instAssociativeHAnd by_constructive_casts
port_proof Nat.instAssociativeHOr by_constructive_casts
port_proof Nat.instIdempotentOpHOr by_constructive_casts
port_alternative_proof Nat.and_one_is_mod from OmegaChecks.InitPort.Alternatives.NatBits

namespace Omega.Nat

private theorem powerSelf {n : Nat} :
    Eq (testBit (Nat.pow 2 n) n) Bool.true :=
  Eq.subst (motive := fun i => Eq (testBit (Nat.pow 2 n) i) Bool.true) (Nat.log2_two_pow (n := n))
    (Nat.testBit_log2 (Nat.ne_of_gt (Nat.two_pow_pos n)))

private theorem powerBit {n m : Nat} : Eq (testBit (Nat.pow 2 n) m) (@Decidable.decide (Eq n m) (instDecidableEqNat n m)) :=
  Decidable.byCases (dec := instDecidableEqNat n m)
    (fun e => (Eq.subst (motive := fun i => Eq (testBit (Nat.pow 2 n) i) Bool.true) e powerSelf).trans
      (decide_eq_true e).symm)
    (fun h => (testBit_two_pow_of_ne h).trans (decide_eq_false h).symm)

private theorem oneBit {i : Nat} : Iff (Eq (testBit 1 i) Bool.true) (Eq i 0) :=
  Nat.casesOn (motive := fun i => Iff (Eq (testBit 1 i) Bool.true) (Eq i 0)) i
    (Iff.intro (fun _ => Omega.rfl) (fun _ => testBit_one_zero))
    (fun j => Iff.intro
      (fun bit => False.elim (Bool.false_ne_true ((zero_testBit j).symm.trans ((testBit_succ 1 j).symm.trans bit))))
      (fun impossible => False.elim (Nat.succ_ne_zero j impossible)))

end Omega.Nat
port_proof Nat.testBit_two_pow_self using Omega.Nat.powerSelf
port_proof Nat.testBit_two_pow using Omega.Nat.powerBit
port_proof Nat.testBit_one_eq_true_iff_self_eq_zero using Omega.Nat.oneBit

namespace Nat
export _root_.Omega.Nat (
  and_assoc and_one_is_mod and_two_pow_sub_one_eq_mod and_two_pow_sub_one_of_lt_two_pow
  decide_shiftRight_mod_two_eq_one instAssociativeHAnd instAssociativeHOr instIdempotentOpHOr
  mod_two_pos_mod_two_eq_one or_assoc or_self testBit_mod_two_pow
  testBit_one_eq_true_iff_self_eq_zero testBit_two_pow testBit_two_pow_self)
end Nat

namespace Omega.Nat

private theorem xorSelf (x : Nat) : Eq (Nat.xor x x) 0 :=
  eq_of_testBit_eq fun i =>
    (xor_bits x x i).trans ((Bool.xor_self _).trans (zero_testBit i).symm)

private theorem andBound {n m : Nat} : Nat.le (Nat.land n m) m :=
  Eq.subst (motive := fun k => Nat.le k m) (Nat.and_comm m n) (and_le_left (n := m) (m := n))

private theorem boolBit (b : Bool) (i : Nat) :
    Eq (testBit (Bool.toNat b) i) (Bool.and (@Decidable.decide (Eq i 0) (instDecidableEqNat i 0)) b) :=
  Bool.casesOn (motive := fun b => Eq (testBit (Bool.toNat b) i)
    (Bool.and (@Decidable.decide (Eq i 0) (instDecidableEqNat i 0)) b)) b
    ((zero_testBit i).trans (Bool.and_false _).symm)
    (Nat.casesOn (motive := fun j => Eq (testBit 1 j)
      (Bool.and (@Decidable.decide (Eq j 0) (instDecidableEqNat j 0)) Bool.true)) i
      testBit_one_zero (fun j => (testBit_succ 1 j).trans (zero_testBit j)))

private theorem parityAsNat (x i : Nat) :
    Eq (Bool.toNat (testBit x i)) (Nat.mod (Nat.div x (Nat.pow 2 i)) 2) :=
  let rem := Nat.mod (Nat.div x (Nat.pow 2 i)) 2
  let bitEq := testBit_eq_decide_div_mod_eq (x := x) (i := i)
  Or.elim (mod_two_eq_zero_or_one (Nat.div x (Nat.pow 2 i)))
    (fun hz => (congrArg Bool.toNat (bitEq.trans (decide_eq_false (fun (one : Eq rem 1) => Nat.zero_ne_one (hz.symm.trans one))))).trans hz.symm)
    (fun ho => (congrArg Bool.toNat (bitEq.trans (decide_eq_true ho))).trans ho.symm)

end Omega.Nat
port_proof Nat.xor_self using Omega.Nat.xorSelf
port_proof Nat.and_le_right using Omega.Nat.andBound
port_proof Nat.testBit_bool_toNat using Omega.Nat.boolBit
port_proof Nat.toNat_testBit using Omega.Nat.parityAsNat

namespace Nat
export _root_.Omega.Nat (and_le_right testBit_bool_toNat toNat_testBit xor_self)
end Nat

namespace Omega.Nat

private def bitsInclude (x y : Nat) : Prop :=
  ∀ i, Eq (testBit x i) Bool.true → Eq (testBit y i) Bool.true

private theorem lowBitLe {x y : Nat} (h : bitsInclude x y) : Nat.le (Nat.mod x 2) (Nat.mod y 2) :=
  Or.elim (mod_two_eq_zero_or_one x)
    (fun z => Eq.subst (motive := fun k => Nat.le k (Nat.mod y 2)) z.symm (Nat.zero_le _))
    (fun o =>
      let p := (mod_two_eq_one_iff_testBit_zero).mpr (h 0 ((mod_two_eq_one_iff_testBit_zero).mp o))
      Nat.le_of_eq (o.trans p.symm))

private theorem bitsOrder {n m : Nat} (h : bitsInclude n m) : Nat.le n m :=
  div2Induction (motive := fun x => ∀ y, bitsInclude x y → Nat.le x y) n (fun x ih =>
    Nat.casesOn (motive := fun k => (Nat.lt 0 k → ∀ y, bitsInclude (Nat.div k 2) y → Nat.le (Nat.div k 2) y)
      → ∀ y, bitsInclude k y → Nat.le k y) x
      (fun _ y _ => Nat.zero_le y)
      (fun k rec y bits =>
        let x := Nat.succ k
        let q := rec (Nat.zero_lt_succ k) (Nat.div y 2) (fun i bit =>
          (testBit_succ y i).symm.trans (bits (Nat.succ i) ((testBit_succ x i).trans bit)))
        let total := add_le_add (Nat.mul_le_mul_left 2 q) (lowBitLe bits)
        Eq.subst (motive := fun b => Nat.le x b) (div_add_mod y 2)
          (Eq.subst (motive := fun a => Nat.le a _) (div_add_mod x 2) total)) ih) m h

end Omega.Nat
port_proof Nat.le_of_testBit using Omega.Nat.bitsOrder
port_alternative_proof Nat.left_le_or from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.right_le_or from OmegaChecks.InitPort.Alternatives.NatBits

namespace Nat
export _root_.Omega.Nat (le_of_testBit left_le_or right_le_or)
end Nat

namespace Omega.Nat

private theorem bothArgs (f : Bool → Bool → Bool) {a b c d : Bool}
    (left : Eq a c) (right : Eq b d) : Eq (f a b) (f c d) :=
  (congrArg (fun z => f z b) left).trans (congrArg (f c) right)

private theorem binaryDiv (op : Nat → Nat → Nat) (f : Bool → Bool → Bool)
    (bits : ∀ x y i, Eq (testBit (op x y) i) (f (testBit x i) (testBit y i)))
    {a b n : Nat} : Eq (Nat.div (op a b) (Nat.pow 2 n)) (op (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  eq_of_testBit_eq fun i =>
    (testBit_div_two_pow (n := n) (op a b) i).trans ((bits a b (Nat.add i n)).trans
      ((bothArgs f (testBit_div_two_pow (n := n) a i).symm (testBit_div_two_pow (n := n) b i).symm).trans
        (bits _ _ i).symm))

private theorem maskFunction (f : Bool → Bool → Bool) (ff : Eq (f Bool.false Bool.false) Bool.false)
    (mask a b : Bool) : Eq (Bool.and mask (f a b)) (f (Bool.and mask a) (Bool.and mask b)) :=
  Bool.casesOn (motive := fun m => Eq (Bool.and m (f a b)) (f (Bool.and m a) (Bool.and m b)))
    mask ff.symm Omega.rfl

private theorem binaryMod (op : Nat → Nat → Nat) (f : Bool → Bool → Bool)
    (bits : ∀ x y i, Eq (testBit (op x y) i) (f (testBit x i) (testBit y i)))
    (ff : Eq (f Bool.false Bool.false) Bool.false) {a b n : Nat} :
    Eq (Nat.mod (op a b) (Nat.pow 2 n)) (op (Nat.mod a (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) :=
  eq_of_testBit_eq fun i =>
    let mask := @Decidable.decide (Nat.lt i n) (Nat.decLt i n)
    (testBit_mod_two_pow (op a b) n i).trans ((congrArg (Bool.and mask) (bits a b i)).trans
      ((maskFunction f ff mask (testBit a i) (testBit b i)).trans
        ((bothArgs f (testBit_mod_two_pow a n i).symm (testBit_mod_two_pow b n i).symm).trans
          (bits _ _ i).symm)))

private theorem andDiv {a b n : Nat} :
    Eq (Nat.div (Nat.land a b) (Nat.pow 2 n)) (Nat.land (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  @binaryDiv Nat.land Bool.and testBit_and a b n
private theorem orDiv {a b n : Nat} :
    Eq (Nat.div (Nat.lor a b) (Nat.pow 2 n)) (Nat.lor (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  @binaryDiv Nat.lor Bool.or testBit_or a b n
private theorem xorDiv {a b n : Nat} :
    Eq (Nat.div (Nat.xor a b) (Nat.pow 2 n)) (Nat.xor (Nat.div a (Nat.pow 2 n)) (Nat.div b (Nat.pow 2 n))) :=
  @binaryDiv Nat.xor Bool.xor xor_bits a b n
private theorem andMod {a b n : Nat} :
    Eq (Nat.mod (Nat.land a b) (Nat.pow 2 n)) (Nat.land (Nat.mod a (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) :=
  @binaryMod Nat.land Bool.and testBit_and Omega.rfl a b n
private theorem orMod {a b n : Nat} :
    Eq (Nat.mod (Nat.lor a b) (Nat.pow 2 n)) (Nat.lor (Nat.mod a (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) :=
  @binaryMod Nat.lor Bool.or testBit_or Omega.rfl a b n
private theorem xorMod {a b n : Nat} :
    Eq (Nat.mod (Nat.xor a b) (Nat.pow 2 n)) (Nat.xor (Nat.mod a (Nat.pow 2 n)) (Nat.mod b (Nat.pow 2 n))) :=
  @binaryMod Nat.xor Bool.xor xor_bits Omega.rfl a b n

end Omega.Nat
port_proof Nat.and_div_two_pow using Omega.Nat.andDiv
port_proof Nat.or_div_two_pow using Omega.Nat.orDiv
port_proof Nat.xor_div_two_pow using Omega.Nat.xorDiv
port_proof Nat.and_mod_two_pow using Omega.Nat.andMod
port_proof Nat.or_mod_two_pow using Omega.Nat.orMod
port_proof Nat.xor_mod_two_pow using Omega.Nat.xorMod
port_proof Nat.and_div_two by_constructive_casts
port_proof Nat.or_div_two by_constructive_casts
port_proof Nat.xor_div_two by_constructive_casts

namespace Nat
export _root_.Omega.Nat (
  and_div_two and_div_two_pow and_mod_two_pow or_div_two or_div_two_pow or_mod_two_pow
  xor_div_two xor_div_two_pow xor_mod_two_pow)
end Nat

port_alternative_proof Nat.testBit_two_pow_mul_add from OmegaChecks.InitPort.Alternatives.NatBits
namespace Nat
export _root_.Omega.Nat (testBit_two_pow_mul_add)
end Nat

port_alternative_proof Nat.two_pow_add_eq_or_of_lt from OmegaChecks.InitPort.Alternatives.UTF8
port_proof Nat.or_two_pow_eq_add_of_lt by_constructive_casts
port_alternative_proof Nat.shiftLeft_or_distrib from OmegaChecks.InitPort.Alternatives.StringPattern.Encoding
port_proof Nat.shiftLeft_add_eq_or_of_lt by_constructive_casts
namespace Nat
export _root_.Omega.Nat (
  or_two_pow_eq_add_of_lt shiftLeft_add_eq_or_of_lt shiftLeft_or_distrib two_pow_add_eq_or_of_lt)
end Nat

port_proof Nat.instLawfulCommIdentityHOrOfNat by_constructive_casts
port_proof Nat.instLawfulCommIdentityHXorOfNat by_constructive_casts
port_proof Nat.instNeZeroHShiftLeft by_constructive_casts

attribute [instance] Omega.Nat.instAssociativeHAnd Omega.Nat.instCommutativeHAnd Omega.Nat.instIdempotentOpHAnd
  Omega.Nat.instAssociativeHOr Omega.Nat.instCommutativeHOr Omega.Nat.instIdempotentOpHOr
  Omega.Nat.instLawfulCommIdentityHOrOfNat Omega.Nat.instAssociativeHXor Omega.Nat.instCommutativeHXor
  Omega.Nat.instLawfulCommIdentityHXorOfNat Omega.Nat.instNeZeroHShiftLeft

namespace Nat
export _root_.Omega.Nat (instLawfulCommIdentityHOrOfNat instLawfulCommIdentityHXorOfNat instNeZeroHShiftLeft)
end Nat

port_alternative_proof Nat.testBit_two_pow_mul from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.two_pow_sub_one_mod_two from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.xor_mod_two_eq_one from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftRight_and_distrib from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftRight_or_distrib from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftRight_xor_distrib from OmegaChecks.InitPort.Alternatives.NatBits
namespace Nat
export _root_.Omega.Nat (
  shiftRight_and_distrib shiftRight_or_distrib shiftRight_xor_distrib testBit_two_pow_mul two_pow_sub_one_mod_two xor_mod_two_eq_one)
end Nat

port_proof Nat.testBit_mul_two_pow by_constructive_casts
port_alternative_proof Nat.testBit_shiftLeft from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftLeft_mod_two_eq_one from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftLeft_and_distrib from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.shiftLeft_xor_distrib from OmegaChecks.InitPort.Alternatives.NatBits
namespace Nat
export _root_.Omega.Nat (
  testBit_mul_two_pow shiftLeft_and_distrib shiftLeft_mod_two_eq_one shiftLeft_xor_distrib testBit_shiftLeft)
end Nat

port_alternative_proof Nat.testBit_two_pow_add_eq from OmegaChecks.InitPort.Alternatives.NatBits
port_alternative_proof Nat.testBit_mul_two_pow_add_eq from OmegaChecks.InitPort.Alternatives.NatBits

namespace Nat
export _root_.Omega.Nat (testBit_mul_two_pow_add_eq testBit_two_pow_add_eq)
end Nat

port_alternative_proof Nat.testBit_two_pow_sub_succ from OmegaChecks.InitPort.Alternatives.NatBits

namespace Nat
export _root_.Omega.Nat (testBit_two_pow_sub_succ)
end Nat

namespace Omega.Nat

private theorem maskedBits {f : Bool → Bool → Bool} {x y n : Nat}
    (ff : Eq (f Bool.false Bool.false) Bool.false) :
    Eq (Nat.mod (Nat.bitwise f x y) (Nat.pow 2 n))
      (Nat.bitwise f (Nat.mod x (Nat.pow 2 n)) (Nat.mod y (Nat.pow 2 n))) :=
  binaryMod (Nat.bitwise f) f (testBit_bitwise ff) ff

private theorem scaledBits {f : Bool → Bool → Bool} {x y n : Nat}
    (ff : Eq (f Bool.false Bool.false) Bool.false) :
    Eq (Nat.mul (Nat.bitwise f x y) (Nat.pow 2 n))
      (Nat.bitwise f (Nat.mul x (Nat.pow 2 n)) (Nat.mul y (Nat.pow 2 n))) :=
  eq_of_testBit_eq fun i =>
    let mask := @Decidable.decide (Nat.le n i) (Nat.decLe n i)
    (testBit_mul_two_pow _ i n).trans ((congrArg (Bool.and mask) (testBit_bitwise ff x y (Nat.sub i n))).trans
      ((maskFunction f ff mask _ _).trans
        ((bothArgs f (testBit_mul_two_pow x i n).symm (testBit_mul_two_pow y i n).symm).trans
          (testBit_bitwise ff _ _ i).symm)))

end Omega.Nat

port_definition Nat.bitwise_div_two_pow._auto_9
port_proof Nat.bitwise_div_two_pow by_constructive_casts
port_definition Nat.bitwise_mod_two_pow._auto_9
port_proof Nat.bitwise_mod_two_pow using Omega.Nat.maskedBits
port_definition Nat.bitwise_mul_two_pow._auto_9
port_proof Nat.bitwise_mul_two_pow using Omega.Nat.scaledBits
port_definition Nat.shiftLeft_bitwise_distrib._auto_5
port_proof Nat.shiftLeft_bitwise_distrib by_constructive_casts
port_definition Nat.shiftRight_bitwise_distrib._auto_5
port_proof Nat.shiftRight_bitwise_distrib by_constructive_casts

namespace Nat
export _root_.Omega.Nat (bitwise_div_two_pow bitwise_mod_two_pow bitwise_mul_two_pow
  shiftLeft_bitwise_distrib shiftRight_bitwise_distrib)
end Nat
