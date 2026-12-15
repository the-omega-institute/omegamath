/-
Copyright (c) 2026 The Omega Institute and contributors.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude

public import Init
import OmegaBuild.Commands
import Init.Omega

compile_only_with_mathlib

@[expose] public section

/-! Omega original.

Cell weights and sharp three-cell bounds. Adapted from LongCoreUpper and
ClosedHighCycle in the-omega-institute/subquorum-colorings at
48728b42d39ab3de5de251c61da5a404ec418a69 (Apache-2.0).
The caller supplies the within-cell and adjacent-cell constraints.
-/

namespace Omega.StarForming.CellScore
structure Cell where
  highLeft : Nat
  highRight : Nat
  leafLeft : Nat
  leafRight : Nat
  cut : Nat

def Cell.weight (cell : Cell) : Nat :=
  cell.highLeft + cell.highRight + cell.leafLeft + cell.leafRight + cell.cut

def Valid (cell : Cell) (evenHub oddHub : Nat) : Prop :=
  cell.highLeft ≤ 1 ∧ cell.highRight ≤ 1 ∧
  cell.leafLeft ≤ 1 ∧ cell.leafRight ≤ 1 ∧ cell.cut ≤ 1 ∧
  cell.highLeft + cell.highRight + cell.leafLeft ≤ 2 ∧
  cell.highLeft + cell.highRight + cell.leafRight ≤ 2 ∧
  cell.leafLeft + cell.highLeft + cell.cut ≤ 2 ∧
  cell.leafRight + cell.highRight + cell.cut ≤ 2 ∧
  cell.leafLeft + cell.highLeft + evenHub ≤ 2 ∧
  cell.leafRight + cell.highRight + oddHub ≤ 2 ∧
  cell.leafLeft + cell.cut + evenHub ≤ 2 ∧
  cell.leafRight + cell.cut + oddHub ≤ 2

def Across (first second : Cell) : Prop :=
  first.highLeft + first.highRight + second.highLeft ≤ 2 ∧
  first.leafRight + first.highRight + second.highLeft ≤ 2 ∧
  first.highRight + second.highLeft + second.highRight ≤ 2 ∧
  first.cut + first.leafRight + second.cut ≤ 2

theorem cell_cap (cell : Cell) (evenHub oddHub : Nat)
    (hvalid : Valid cell evenHub oddHub) : cell.weight ≤ 3 := by
  rcases hvalid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold Cell.weight
  omega

theorem one_hub_tight (cell : Cell) (hvalid : Valid cell 1 0)
    (htight : cell.weight = 3) :
    (cell.cut = 0 ∧ cell.leafLeft = 1 ∧ cell.leafRight = 1 ∧
      cell.highLeft = 0 ∧ cell.highRight = 1) ∨
    (cell.cut = 1 ∧ cell.leafLeft = 0 ∧ cell.highLeft = 1 ∧
      cell.highRight + cell.leafRight = 1) := by
  rcases hvalid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold Cell.weight at htight
  omega

theorem two_hub_tight (cell : Cell) (hvalid : Valid cell 1 1)
    (htight : cell.weight = 3) :
    cell.cut = 1 ∧ cell.leafLeft = 0 ∧ cell.leafRight = 0 ∧
      cell.highLeft = 1 ∧ cell.highRight = 1 := by
  rcases hvalid with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _⟩
  unfold Cell.weight at htight
  omega

theorem one_hub_next_cut (first second : Cell)
    (hfirst : Valid first 1 0) (hsecond : Valid second 1 0)
    (htightFirst : first.weight = 3) (htightSecond : second.weight = 3)
    (hacross : Across first second) : second.cut = 0 := by
  have hshapeFirst := one_hub_tight first hfirst htightFirst
  have hshapeSecond := one_hub_tight second hsecond htightSecond
  rcases hacross with ⟨_, _, _, _⟩
  rcases hshapeFirst with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;>
    rcases hshapeSecond with ⟨_, _, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega

theorem one_hub_block (first middle last : Cell)
    (hfirst : Valid first 1 0) (hmiddle : Valid middle 1 0)
    (hlast : Valid last 1 0) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last)
    (hhub : middle.leafLeft + last.leafLeft + 1 ≤ 2) :
    3 + first.weight + middle.weight + last.weight + 1 ≤ 12 := by
  have hcapFirst := cell_cap first 1 0 hfirst
  have hcapMiddle := cell_cap middle 1 0 hmiddle
  have hcapLast := cell_cap last 1 0 hlast
  by_cases hall : first.weight = 3 ∧ middle.weight = 3 ∧ last.weight = 3
  · obtain ⟨htightFirst, htightMiddle, htightLast⟩ := hall
    have hcutMiddle := one_hub_next_cut first middle hfirst hmiddle
      htightFirst htightMiddle hfirstAcross
    have hcutLast := one_hub_next_cut middle last hmiddle hlast
      htightMiddle htightLast hlastAcross
    have hshapeMiddle := one_hub_tight middle hmiddle htightMiddle
    have hshapeLast := one_hub_tight last hlast htightLast
    omega
  · omega

theorem two_hub_block (first middle last : Cell)
    (hfirst : Valid first 1 1) (hmiddle : Valid middle 1 1)
    (hlast : Valid last 1 1) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last) :
    3 + first.weight + middle.weight + last.weight + 2 ≤ 13 ∧
    (3 + first.weight + middle.weight + last.weight + 2 = 13 →
      first.weight = 3 ∧ middle.weight = 2 ∧ last.weight = 3) := by
  have hcapFirst := cell_cap first 1 1 hfirst
  have hcapMiddle := cell_cap middle 1 1 hmiddle
  have hcapLast := cell_cap last 1 1 hlast
  have hnonadjacentFirst : ¬ (first.weight = 3 ∧ middle.weight = 3) := by
    rintro ⟨htightFirst, htightMiddle⟩
    have hshapeFirst := two_hub_tight first hfirst htightFirst
    have hshapeMiddle := two_hub_tight middle hmiddle htightMiddle
    rcases hfirstAcross with ⟨_, _, _, _⟩
    omega
  have hnonadjacentLast : ¬ (middle.weight = 3 ∧ last.weight = 3) := by
    rintro ⟨htightMiddle, htightLast⟩
    have hshapeMiddle := two_hub_tight middle hmiddle htightMiddle
    have hshapeLast := two_hub_tight last hlast htightLast
    rcases hlastAcross with ⟨_, _, _, _⟩
    omega
  omega

theorem zero_hub_score (first middle last : Cell)
    (hfirst : Valid first 0 0) (hmiddle : Valid middle 0 0)
    (hlast : Valid last 0 0) :
    3 + first.weight + middle.weight + last.weight ≤ 12 := by
  have hcapFirst := cell_cap first 0 0 hfirst
  have hcapMiddle := cell_cap middle 0 0 hmiddle
  have hcapLast := cell_cap last 0 0 hlast
  omega

theorem closed_two_hub_score (first middle last : Cell)
    (hfirst : Valid first 1 1) (hmiddle : Valid middle 1 1)
    (hlast : Valid last 1 1) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last)
    (hclosedHigh : last.highRight + first.highLeft + first.highRight ≤ 2) :
    3 + first.weight + middle.weight + last.weight + 2 ≤ 12 := by
  obtain ⟨hupper, hequality⟩ :=
    two_hub_block first middle last hfirst hmiddle hlast hfirstAcross hlastAcross
  by_cases hequal : 3 + first.weight + middle.weight + last.weight + 2 = 13
  · obtain ⟨htightFirst, _, htightLast⟩ := hequality hequal
    have hshapeFirst := two_hub_tight first hfirst htightFirst
    have hshapeLast := two_hub_tight last hlast htightLast
    omega
  · omega

end Omega.StarForming.CellScore
