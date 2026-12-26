/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
import all OmegaInit.Prelude

public import OmegaMath.Computability.Machine
public import OmegaMath.Arithmetic.LimbExpansion

/-!
Omega original.

The machine of repeated division: its state is a natural number, it emits the remainder modulo the
base and hands over the quotient, and it stops when the quotient is zero. Its items are the digits
of the start, lowest first.
-/

noncomputable section

@[expose] public section

namespace Omega.Machine

open Omega OptionCases Arithmetic

/-- The machine of repeated division by `B`, started in `N`. In the state `q` it emits `q mod B`,
and stops if `q / B` is zero, or hands over `q / B`. -/
def division (B N : Nat) : Machine Nat Nat :=
  ⟨N, fun q => Prod.mk (divMod q B).remainder
    (Bool.rec (motive := fun _ => Option Nat) (Option.some (divMod q B).quotient) Option.none
      (natEq (divMod q B).quotient Nat.zero))⟩

private theorem state_division (B N k : Nat) :
    Or (And (Or (Eq k Nat.zero) (Nat.lt Nat.zero (limbQuotient B N k)))
        (Eq ((division B N).state k) (Option.some (limbQuotient B N k))))
      (And (And (Not (Eq k Nat.zero)) (Eq (limbQuotient B N k) Nat.zero))
        (Eq ((division B N).state k) Option.none)) :=
  let M := division B N
  let q := limbQuotient B N
  Nat.rec (motive := fun k => Or (And (Or (Eq k Nat.zero) (Nat.lt Nat.zero (q k)))
        (Eq (M.state k) (Option.some (q k))))
      (And (And (Not (Eq k Nat.zero)) (Eq (q k) Nat.zero)) (Eq (M.state k) Option.none)))
    (Or.inl (And.intro (Or.inl rfl) rfl))
    (fun k ih => ih.elim
      (fun h => natEq_cases (q k.succ) Nat.zero (fun b => Eq (M.state k.succ)
            (Bool.rec (motive := fun _ => Option Nat) (Option.some (q k.succ)) Option.none b) →
          Or (And (Or (Eq k.succ Nat.zero) (Nat.lt Nat.zero (q k.succ)))
            (Eq (M.state k.succ) (Option.some (q k.succ))))
          (And (And (Not (Eq k.succ Nat.zero)) (Eq (q k.succ) Nat.zero))
            (Eq (M.state k.succ) Option.none)))
        (fun e s => Or.inr (And.intro (And.intro (Nat.succ_ne_zero k) e) s))
        (fun e s => Or.inl (And.intro (Or.inr (Arithmetic.pos_of_ne_zero e)) s))
        (congrArg M.advance h.right))
      (fun h => Or.inr (And.intro (And.intro (Nat.succ_ne_zero k)
          (congrArg (fun x => (divMod x B).quotient) h.left.right))
        (congrArg M.advance h.right)))) k

/-- **The division machine always stops.** For a base of at least two it emits the digits of `N` at
the indices below `K`, and nothing from index `K` on, where `K` is the number of digits of `N`,
counted as one for `N = 0`. -/
theorem readout_division {B : Nat} (hB : Nat.le Nat.one.succ B) (N k : Nat) :
    let K := Nat.max Nat.one (limbCount B N)
    And (Nat.lt k K → Eq ((division B N).readout k) (Option.some (limbDigit B N k)))
      (Nat.le K k → Eq ((division B N).readout k) Option.none) :=
  let M := division B N
  have count := limbQuotient_pos_iff_lt_count hB N k
  (state_division B N k).elim
    (fun h => And.intro (fun _ => congrArg (Option.map M.output) h.right)
      (fun l => h.left.elim
        (fun z => False.elim (Nat.not_succ_le_zero Nat.zero
          (Eq.subst (motive := Nat.le Nat.one) z (Nat.le_trans (Nat.le_max_left _ _) l))))
        (fun p => False.elim (Nat.not_le_of_lt (count.mp p)
          (Nat.le_trans (Nat.le_max_right _ _) l)))))
    (fun h => And.intro
      (fun l => False.elim (Nat.not_le_of_lt l (Nat.max_le.mpr (And.intro
        (Arithmetic.pos_of_ne_zero h.left.left)
        ((Nat.lt_or_ge k (limbCount B N)).elim
          (fun g => False.elim (Arithmetic.ne_of_lt (count.mpr g) h.left.right.symm))
          (fun g => g))))))
      (fun _ => congrArg (Option.map M.output) h.right))

private theorem quotient_one (n : Nat) : Eq (divMod n Nat.one).quotient n :=
  have spec := divMod_spec n Nat.one Nat.zero_lt_one
  have rest : Eq (divMod n Nat.one).remainder Nat.zero :=
    Nat.le_antisymm (Nat.le_of_lt_succ spec.right) (Nat.zero_le _)
  (spec.left.trans ((congrArg (Nat.add _) rest).trans (Nat.one_mul _))).symm

private theorem quotient_zero (n : Nat) : Eq (divMod n Nat.zero).quotient Nat.zero :=
  Nat.rec (motive := fun n => Eq (divMod n Nat.zero).quotient Nat.zero) rfl (fun _ ih => ih) n

/-- **When repeated division stops.** Started in `N`, repeated division by `B` stops exactly when
`B` is not one or `N` is zero. Division by one never changes a state, and division by zero has the
quotient zero here. -/
theorem division_stops_from_iff (B N : Nat) :
    Iff (Exists (fun k => Eq ((division B N).readout k) Option.none))
      (Or (Not (Eq B Nat.one)) (Eq N Nat.zero)) :=
  have at_one : ∀ {k}, Eq B Nat.one → Eq (limbQuotient B N k) N := fun {k} e =>
    Eq.subst (motive := fun B => Eq (limbQuotient B N k) N) e.symm
      (Nat.rec (motive := fun k => Eq (limbQuotient Nat.one N k) N) rfl
        (fun _ ih => (quotient_one _).trans ih) k)
  have stops : Eq (limbQuotient B N Nat.one) Nat.zero →
      Exists (fun k => Eq ((division B N).readout k) Option.none) := fun z =>
    Exists.intro Nat.one ((state_division B N Nat.one).elim
      (fun g => g.left.elim (fun e => False.elim (Nat.succ_ne_zero Nat.zero e))
        (fun p => False.elim (Arithmetic.ne_of_lt p z.symm)))
      (fun g => congrArg (Option.map (division B N).output) g.right))
  Iff.intro
    (fun h => h.elim (fun k hk => (state_division B N k).elim
      (fun g => False.elim (some_ne_none (g.right.symm.trans
        (((division B N).readout_eq_none_iff k).mp hk))))
      (fun g => natEq_cases B Nat.one (fun _ => Or (Not (Eq B Nat.one)) (Eq N Nat.zero))
        (fun e => Or.inr ((at_one e).symm.trans g.left.right)) Or.inl)))
    (fun h => h.elim
      (fun ne => (Nat.lt_or_ge Nat.one B).elim
        (fun big => Exists.intro _ ((readout_division big N _).right (Nat.le_refl _)))
        (fun small => stops (Eq.subst (motive := fun B => Eq (limbQuotient B N Nat.one) Nat.zero)
          (Nat.le_antisymm (Nat.le_of_lt_succ (Arithmetic.lt_of_le_of_ne small ne))
            (Nat.zero_le B)).symm (quotient_zero N))))
      (fun z => stops (Eq.subst (motive := fun N => Eq (limbQuotient B N Nat.one) Nat.zero) z.symm
        rfl)))

/-- Repeated division by `B` stops from every start exactly when `B` is not one. -/
theorem division_stops_iff (B : Nat) :
    Iff (∀ N, Exists (fun k => Eq ((division B N).readout k) Option.none)) (Not (Eq B Nat.one)) :=
  Iff.intro
    (fun h => ((division_stops_from_iff B Nat.one).mp (h Nat.one)).elim (fun ne => ne)
      (fun z => False.elim (Nat.succ_ne_zero Nat.zero z)))
    (fun h N => (division_stops_from_iff B N).mpr (Or.inl h))

end Omega.Machine
