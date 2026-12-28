module
prelude
public import OmegaInit.ShareCommon

/-- Insert into each table of a factory's actual state and look up the requested key. -/
@[export omega_share_common_factory_lookup]
public unsafe def factoryLookup (factory : Omega.ShareCommon.StateFactory)
    (key value query : Omega.ShareCommon.Object) :
    Omega.Prod (Omega.Option Omega.ShareCommon.Object) (Omega.Option Omega.ShareCommon.Object) :=
  let impl := Omega.ShareCommon.StateFactory.get factory
  let initial := impl.mkState Omega.PUnit.unit
  ⟨impl.mapFind? (impl.mapInsert initial.fst key value) query,
   impl.setFind? (impl.setInsert initial.snd key) query⟩
