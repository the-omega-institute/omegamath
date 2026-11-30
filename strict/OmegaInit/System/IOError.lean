/-
Copyright (c) 2019 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon
-/

module
prelude
public import OmegaInit.Data.ToString.Basic

port_inductive IO.Error

/- Open proposition equalities at the official constructor sites.

IO.Error.alreadyExists.injEq, IO.Error.hardwareFault.injEq,
IO.Error.illegalOperation.injEq, IO.Error.inappropriateType.injEq,
IO.Error.interrupted.injEq, IO.Error.invalidArgument.injEq,
IO.Error.noFileOrDirectory.injEq, IO.Error.noSuchThing.injEq,
IO.Error.otherError.injEq, IO.Error.permissionDenied.injEq,
IO.Error.protocolError.injEq, IO.Error.resourceBusy.injEq,
IO.Error.resourceExhausted.injEq, IO.Error.resourceVanished.injEq,
IO.Error.timeExpired.injEq, IO.Error.unsatisfiedConstraints.injEq,
IO.Error.unsupportedOperation.injEq and IO.Error.userError.injEq.

Each .inj theorem recovers the field equalities. The inventory also checks
both implications of each .injEq after replacing the outer Eq by Iff. In
OmegaChecks.InitInventory.ErrorInjection, equality on errors and equality
on fields have distinct tags. Decoding recovers the original operands on
all inputs and supports transport by equality. The official outer equality
fails for the tagged codes of all eighteen declarations. The interpretation
covers these carriers, equality and conjunction. The unrestricted original
types remain open. -/
