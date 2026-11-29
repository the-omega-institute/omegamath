module
import all OmegaChecks.InitInventory.Scan
public import OmegaChecks.InitInventory.Scan
public import Init.Data.Iterators.Internal.LawfulMonadLiftFunction

public section
namespace OmegaChecks.InitBoundaries.MonadLift
open Std.Internal
universe u v w
variable {m : Type u → Type v} {n : Type u → Type w} [Monad m] [Monad n]
  [LawfulMonad m] [LawfulMonad n] {lift : ⦃α : Type u⦄ → m α → n α}
  [LawfulMonadLiftFunction lift] (congr : Scan.BindCongr n)

include congr

theorem mapOfBindCongr (f : α → β) (x : m α) : lift (f <$> x) = f <$> (lift x : n α) := by
  rw [← bind_pure_comp, ← bind_pure_comp, LawfulMonadLiftFunction.lift_bind (lift := lift)]
  exact congr _ _ _ fun a => LawfulMonadLiftFunction.lift_pure (lift := lift) (f a)

theorem seqOfBindCongr (f : m (α → β)) (x : m α) : lift (f <*> x) = lift f <*> (lift x : n α) := by
  rw [seq_eq_bind_map, seq_eq_bind_map, LawfulMonadLiftFunction.lift_bind (lift := lift)]
  exact congr _ _ _ fun g => mapOfBindCongr (lift := lift) congr g x

theorem seqLeftOfBindCongr (x : m α) (y : m β) : lift (x <* y) = (lift x : n α) <* (lift y : n β) := by
  rw [seqLeft_eq, seqLeft_eq, seqOfBindCongr (lift := lift) congr, mapOfBindCongr (lift := lift) congr]

open Lean InitKernelPort OmegaChecks.InitPort

public def replay (source strictEnv : Environment) : IO Unit := do
  let roots := #[``mapOfBindCongr, ``seqOfBindCongr, ``seqLeftOfBindCongr]
  let mut kernel := strictEnv.toKernelEnv
  for root in roots do kernel ← restoreEvidence source kernel root
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.MonadLift
