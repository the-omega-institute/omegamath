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

omit congr in
/-- Preservation of sequencing also preserves maps, by sequencing a pure function. -/
theorem mapOfSeq (seq : type_of% @LawfulMonadLiftFunction.lift_seq.{u,v,w}) :
    type_of% @LawfulMonadLiftFunction.lift_map.{u,v,w} := by
  intro m n _ _ lift _ _ _ α β f x
  calc
    lift (f <$> x) = lift (pure f <*> x) := congrArg _ (pure_seq f x).symm
    _ = lift (pure f) <*> lift x := seq (lift := lift) (pure f) x
    _ = pure f <*> lift x := congrArg (· <*> lift x) (LawfulMonadLiftFunction.lift_pure (lift := lift) f)
    _ = f <$> lift x := pure_seq _ _

omit congr in
/-- The left-sequencing equation follows from sequencing and its pure-function case. -/
theorem seqLeftOfSeq (seq : type_of% @LawfulMonadLiftFunction.lift_seq.{u,v,w}) :
    type_of% @LawfulMonadLiftFunction.lift_seqLeft.{u,v,w} := by
  intro m n _ _ lift _ _ _ α β x y
  rw [seqLeft_eq, seqLeft_eq, seq (lift := lift), mapOfSeq seq (lift := lift)]

open Lean InitKernelPort OmegaChecks.InitPort

public def replay (source strictEnv : Environment) : IO Unit := do
  let roots := #[``mapOfBindCongr, ``seqOfBindCongr, ``seqLeftOfBindCongr, ``mapOfSeq, ``seqLeftOfSeq]
  let mut kernel := strictEnv.toKernelEnv
  for root in roots do kernel ← restoreEvidence source kernel root
  discard <| replayStrict kernel (roots.map portName)

end OmegaChecks.InitBoundaries.MonadLift
