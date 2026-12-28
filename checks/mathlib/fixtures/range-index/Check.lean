module
prelude
import OmegaInit.Data.Range.Polymorphic.GetElemTactic

example (xs : Omega.Array Nat) (i : Nat) (h : Omega.Membership.mem (Omega.Std.Rio.mk xs.size) i) : Nat :=
  @Omega.GetElem.getElem _ _ _ _ Omega.Array.instGetElemNatLtSize xs i (by get_elem_tactic_extensible)

example {n : Nat} (xs : Omega.Vector Nat n) (i : Nat) (h : Omega.Membership.mem (Omega.Std.Rio.mk xs.size) i) :
    Omega.LT.lt i n := by get_elem_tactic_extensible

example (xs : Omega.Array Nat) (i j : Nat) (h : Omega.Membership.mem (Omega.Std.Rco.mk j xs.size) i) : Nat :=
  @Omega.GetElem.getElem _ _ _ _ Omega.Array.instGetElemNatLtSize xs i (by get_elem_tactic_extensible)

example (xs : Omega.Array Nat) (i j : Nat) (h : Omega.Membership.mem (Omega.Std.Roo.mk j xs.size) i) : Nat :=
  @Omega.GetElem.getElem _ _ _ _ Omega.Array.instGetElemNatLtSize xs i (by get_elem_tactic_extensible)
