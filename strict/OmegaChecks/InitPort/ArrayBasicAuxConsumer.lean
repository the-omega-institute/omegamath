module
prelude
public import OmegaInit.Data.Array.BasicAux

namespace Omega
@[export omega_test_sized_map]
public def testSizedMap {α : Type} {m : Type → Type} [Monad m] (xs : Array α) (f : α → m α) :=
  Array.mapM' f xs

@[export omega_test_mono_map_m]
public def testMonoMapM {α : Type} {m : Type → Type} [Monad m] (xs : Array α) (f : α → m α) :=
  Array.mapMonoM xs f

@[export omega_test_mono_map]
public def testMonoMap {α : Type} (xs : Array α) (f : α → α) :=
  Array.mapMono xs f
end Omega
