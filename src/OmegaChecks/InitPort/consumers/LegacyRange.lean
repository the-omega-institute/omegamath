module
prelude
import OmegaInit.Data.Range.Basic

open Omega in
private example : Eq (([:8] : Std.Legacy.Range).stop) 8 := Omega.rfl
open Omega in
private example : Eq (([2:8] : Std.Legacy.Range).start) 2 := Omega.rfl
open Omega in
private example : Eq (([:8:3] : Std.Legacy.Range).step) 3 := Omega.rfl
open Omega in
private example : Eq (([2:8:3] : Std.Legacy.Range).step) 3 := Omega.rfl

private example {i : Omega.Nat} {r : Omega.Std.Legacy.Range}
    (inside : Omega.Membership.mem r i) : Omega.Nat.lt i r.stop := by
  get_elem_tactic_extensible
