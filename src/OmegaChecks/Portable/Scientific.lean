module
prelude
import OmegaInit.Data.OfScientific.Basic

/-! Exercise the pinned decimal literal elaborator and class constructor on both backends. -/
namespace OmegaChecks.Portable.Scientific

local instance : Omega.OfScientific Omega.Nat where
  ofScientific mantissa sign exponent :=
    match sign with
    | .false => mantissa.add exponent
    | .true => mantissa.sub exponent

example : Omega.Eq (1.23 : Omega.Nat) 121 := rfl
example : Omega.Eq (121e100 : Omega.Nat) 221 := rfl
example : Omega.Eq (1.230e2 : Omega.Nat) 1229 := rfl
example : Omega.Eq (0.0 : Omega.Nat) 0 := rfl

end OmegaChecks.Portable.Scientific
