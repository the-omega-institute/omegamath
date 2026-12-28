/-
Copyright (c) 2022 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Ebner
-/
module
prelude
public import OmegaInit.Prelude
import all OmegaInit.Core

port_dynamic_model TypeNameData

namespace Omega
@[nospecialize] public class TypeName (α : Type u) where private mk' ::
  private data : (TypeNameData α).type
end Omega

port_dynamic_model instNonemptyTypeName
/- TypeName.mk remains unsafe: its caller must supply the declaration name of α. -/
port_dynamic_model TypeName.mk
port_dynamic_model TypeName.typeNameImpl
port_dynamic_model TypeName.typeName

port_dynamic_model DynamicPointed
port_dynamic_model Dynamic
port_dynamic_model instNonemptyDynamic
port_dynamic_model Dynamic.typeName
port_dynamic_model Dynamic.get?
port_dynamic_model Dynamic.mk

port_dynamic_model Dynamic.typeNameImpl
port_dynamic_model Dynamic.get?Impl
port_dynamic_model Dynamic.mkImpl

attribute [instance] Omega.instNonemptyTypeName Omega.instNonemptyDynamic

set_option allowUnsafeReducibility true in
attribute [irreducible] Omega.TypeName.noConfusionType Omega.TypeName.noConfusion
  Omega.TypeName.casesOn Omega.TypeName.recOn Omega.TypeName.ctorIdx
