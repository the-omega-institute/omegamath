module
public import Init.Data.Rat.Basic
public import OmegaInit.Data.Int.DivMod.Basic
public import OmegaInit.Data.Nat.Coprime
public import OmegaInit.Data.OfScientific.Basic
public import OmegaInit.Data.String.Defs
public import OmegaInit.Data.ToString.Extra
public import OmegaInit.Data.ToString.Macro

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Nat.divExact.congr_simp Rat Rat.add.aux Rat.divInt.match_1 Rat.divInt.match_3 Rat.mk'.inj Rat.mk'.noConfusion Rat.mk'.sizeOf_spec Rat.normalize.den_nz Rat.normalize.dvd_den Rat.normalize.dvd_num Rat.normalize.reduced Rat.sub.aux Rat.zpow.match_1 instDecidableEqRat instDecidableEqRat.decEq instDecidableEqRat.decEq.match_1 instHashableRat instHashableRat.hash instInhabitedRat instReprRat instToStringRat mkRat)
end Omega
namespace Omega.Rat
export _root_.Rat (abs add blt casesOn ceil ctorIdx den den_nz den_pos div divInt floor instAdd instDecidableLe instDecidableLt instDiv instIntCast instInv instLE instLT instMax instMin instMul instNatCast instNeg instOfNat instOfScientific instPowInt instPowNat instSub inv isInt maybeNormalize mk' mul neg noConfusion noConfusionType normalize num ofInt ofScientific pow rec recOn reduced sub zpow «term_/._»)
end Omega.Rat
