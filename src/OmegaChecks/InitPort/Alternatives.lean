module

public import OmegaChecks.InitPort.Alternatives.IteratorAttach
public import OmegaChecks.InitPort.Alternatives.IteratorTake
public import OmegaChecks.InitPort.Alternatives.Postcondition
public import OmegaChecks.InitCompiler.AlternativeProofs
public import OmegaChecks.InitPort.Alternatives.AC
public import OmegaChecks.InitPort.Alternatives.Array
public import OmegaChecks.InitPort.Alternatives.ArrayLiterals
public import OmegaChecks.InitPort.Alternatives.ByteBootstrap
public import OmegaChecks.InitPort.Alternatives.ArrayFold
public import OmegaChecks.InitPort.Alternatives.ArrayPredicates
public import OmegaChecks.InitPort.Alternatives.ArrayReverse
public import OmegaChecks.InitPort.Alternatives.ArraySort
public import OmegaChecks.InitPort.Alternatives.ArrayWord
public import OmegaChecks.InitPort.Alternatives.ArrayZip
public import OmegaChecks.InitPort.Alternatives.BorrowedIndex
public import OmegaChecks.InitPort.Alternatives.Collect
public import OmegaChecks.InitPort.Alternatives.Constraint
public import OmegaChecks.InitPort.Alternatives.Extract
public import OmegaChecks.InitPort.Alternatives.FilePath
public import OmegaChecks.InitPort.Alternatives.Fin
public import OmegaChecks.InitPort.Alternatives.Float
public import OmegaChecks.InitPort.Alternatives.FloatFraction
public import OmegaChecks.InitPort.Alternatives.FloatPacking
public import OmegaChecks.InitPort.Alternatives.GeneratedProofs
public import OmegaChecks.InitPort.Alternatives.GrindAC
public import OmegaChecks.InitPort.Alternatives.GrindField
public import OmegaChecks.InitPort.Alternatives.GrindFieldNorm
public import OmegaChecks.InitPort.Alternatives.GrindLinear
public import OmegaChecks.InitPort.Alternatives.GrindNatModule
public import OmegaChecks.InitPort.Alternatives.GrindOrder
public import OmegaChecks.InitPort.Alternatives.GrindRing
public import OmegaChecks.InitPort.Alternatives.Indexing
public import OmegaChecks.InitPort.Alternatives.Integer
public import OmegaChecks.InitPort.Alternatives.InternalOrder
public import OmegaChecks.InitPort.Alternatives.List
public import OmegaChecks.InitPort.Alternatives.ListBEq
public import OmegaChecks.InitPort.Alternatives.ListMinMaxIdx
public import OmegaChecks.InitPort.Alternatives.ListRange
public import OmegaChecks.InitPort.Alternatives.ListZip
public import OmegaChecks.InitPort.Alternatives.Logic
public import OmegaChecks.InitPort.Alternatives.Monad
public import OmegaChecks.InitPort.Alternatives.Name
public import OmegaChecks.InitPort.Alternatives.Word.BitwiseEquation
public import OmegaChecks.InitPort.Alternatives.NatBits
public import OmegaChecks.InitPort.Alternatives.NatDigits
public import OmegaChecks.InitPort.Alternatives.NatFold
public import OmegaChecks.InitPort.Alternatives.NatLinear
public import OmegaChecks.InitPort.Alternatives.NatSOM
public import OmegaChecks.InitPort.Alternatives.NatOrder
public import OmegaChecks.InitPort.Alternatives.NatPowMod
public import OmegaChecks.InitPort.Alternatives.NatSqrt
public import OmegaChecks.InitPort.Alternatives.OmegaIntList
public import OmegaChecks.InitPort.Alternatives.Option
public import OmegaChecks.InitPort.Alternatives.OrderMinMaxOn
public import OmegaChecks.InitPort.Alternatives.OrderPackages
public import OmegaChecks.InitPort.Alternatives.Powers
public import OmegaChecks.InitPort.Alternatives.Range
public import OmegaChecks.InitPort.Alternatives.Range.Finite
public import OmegaChecks.InitPort.Alternatives.ReferenceSwap
public import OmegaChecks.InitPort.Alternatives.Rational
public import OmegaChecks.InitPort.Alternatives.UTF8
public import OmegaChecks.InitPort.Alternatives.Uri
public import OmegaChecks.InitPort.Alternatives.StateToken
public import OmegaChecks.InitPort.Alternatives.StringSlice
public import OmegaChecks.InitPort.Alternatives.SubarrayFold
public import OmegaChecks.InitPort.Alternatives.SyntaxArray
public import OmegaChecks.InitPort.Alternatives.Word
public import OmegaChecks.InitPort.Alternatives.WordFold
public import OmegaChecks.InitPort.Alternatives.WordForIn

open Lean
namespace OmegaChecks.InitPort

/-- Load the pinned package's complete catalog of constructive implementations. -/
public def loadAlternatives : IO (NameMap ConstantInfo) := do
  let env ← importModules #[{module := `OmegaChecks.InitPort.Alternatives}] {} (level := .private)
  alternativesIn env

end OmegaChecks.InitPort
