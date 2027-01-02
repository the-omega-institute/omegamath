module
public import Lean

open Lean

namespace OmegaChecks.InitCompiler.RootNames

/-- Syntax owners that expose their pinned parser and macro registrations. -/
public def pinnedGrammarModule (owner : Name) : Bool :=
  #[`OmegaInit.Grind.Annotated, `OmegaInit.Grind.Propagator, `OmegaInit.Grind.Lint, `OmegaInit.Grind.Attr, `OmegaInit.Grind.Interactive, `OmegaInit.Grind.Tactics, `OmegaInit.Sym.Simp.SimprocDSL, `OmegaInit.Sym.DSimp.DSimprocDSL, `OmegaInit.Simproc, `OmegaInit.Internal.Order.Tactic, `OmegaInit.CbvSimproc, `OmegaInit.MacroTrace, `OmegaInit.Try, `OmegaInit.Guard, `OmegaInit.Meta, `OmegaInit.GetElem, `OmegaInit.Control.Basic, `OmegaInit.Data.Range.Polymorphic.PRange, `OmegaInit.Data.Array.Basic, `OmegaInit.Data.List.Notation, `OmegaInit.Conv, `OmegaInit.NotationExtra,
    `OmegaInit.BinderPredicates, `OmegaInit.RCases, `OmegaInit.TacticsExtra].contains owner

/-- Modules that install the pinned range parser using strict array or range operations. -/
public def rangeGrammarModule (owner : Name) : Bool :=
  #[`OmegaInit.Data.Array.Subarray, `OmegaInit.Data.Range.Basic].contains owner

/-- Runtime bitwise entry points over two borrowed kernel naturals. -/
public def natBitwiseExtern? (n : Name) : Option String :=
  match n with
  | `Nat.land => some "lean_nat_land"
  | `Nat.lor => some "lean_nat_lor"
  | `Nat.xor => some "lean_nat_lxor"
  | `Nat.shiftLeft => some "lean_nat_shiftl"
  | `Nat.shiftRight => some "lean_nat_shiftr"
  | _ => none

/-- Source module, runtime entry point and argument count for operations on borrowed kernel naturals. -/
public def borrowedNatExtern? (n : Name) : Option (Name × String × Nat) :=
  if n == `Nat.log2 then some (`OmegaInit.Data.Nat.Log2, "lean_nat_log2", 1)
  else (natBitwiseExtern? n).map fun symbol => (`OmegaInit.Data.Nat.Bitwise.Basic, symbol, 2)

/-- The compiler recognizes the primitive task type, constructor, projection and eliminators
by their root names. These objects remain inductives, constructors and recursors in their owner. -/
public def taskPrimitives : Array Name :=
  #[`Task, `Task.pure, `Task.get, `Task.rec, `Task.recOn, `Task.casesOn]

/-- Decimal literal elaboration constructs the root class and its projection directly. -/
public def scientificPrimitives : Array Name :=
  #[`OfScientific, `OfScientific.mk, `OfScientific.rec, `OfScientific.recOn,
    `OfScientific.casesOn, `OfScientific.ofScientific, `OfScientific.mk._flat_ctor]

/-- The compiler lowers raw thunk case analysis to the memoizing root getter. -/
public def thunkPrimitives : Array Name :=
  #[`Thunk, `Thunk.mk, `Thunk.fn, `Thunk.get, `Thunk.pure, `Thunk.rec, `Thunk.recOn, `Thunk.casesOn]

/-- The elaborator consults these three classes and their projections by literal name. -/
public def coercionPrimitives : Array Name := Id.run do
  let mut names := #[]
  for cls in #[`CoeT, `CoeFun, `CoeSort] do
    names := names.push cls
    for memberName in #[`mk, `rec, `recOn, `casesOn, `coe] do
      names := names.push (cls ++ memberName)
  return names

/-- The elaborator detects these constant names when generating the no-confusion API for enums. -/
public def enumPrimitives :=
  #[`noConfusionTypeEnum, `noConfusionEnum, `noConfusionEnum._proof_1, `noConfusionEnum._proof_2]

/-- Lean recognizes these annotations by their literal head constants before reduction. -/
public def binderAnnotations := #[`optParam, `outParam, `semiOutParam]

/-- These literal kernel names preserve numeral evaluation and the runtime Nat representation. -/
public def natPrimitives := #[
  `id, `congrArg,
  -- The simplifier constructs these congruence certificates by their physical kernel names.
  `congr, `congrFun, `congrFun',
  `PProd.fst, `PProd.snd,
  -- The elaborator builds constructor eliminators using these literal names once Nat is available.
  `PULift, `PULift.up, `PULift.down, `PULift.rec, `PULift.recOn, `PULift.casesOn,
  `Add, `Add.add, `Add.mk, `Add.rec, `Bool, `Bool.Reflects, `Bool.Reflects.match_1, `Bool.casesOn,
  `Bool.false, `Bool.noConfusion, `Bool.noConfusionType, `Bool.rec, `Bool.true, `Decidable,
  `dite, `Decidable.decide, `Decidable.reflects_decide, `Decidable.casesOn, `Decidable.intro, `Decidable.rec, `Eq, `Eq.casesOn, `Eq.recOn, `Eq.ndrec,
  `Eq.ndrec_symm, `Eq.rec, `Eq.refl, `Eq.subst, `Eq.symm, `Eq.trans, `False, `False.casesOn,
  `False.rec, `HAdd, `HAdd.hAdd, `HAdd.mk, `HAdd.rec, `HEq, `HEq.casesOn, `HEq.rec, `HEq.refl,
  -- The induction elaborator constructs this reflexivity alias by its literal name.
  `HEq.rfl,
  `Nat.ble, `Nat.ble._f, `Nat.ble.match_1,
  `Nat, `Nat.add, `Nat.add._f, `Nat.add.match_1, `Nat.below, `Nat.beq, `Nat.beq._f,
  `Nat.beq.match_1, `Nat.brecOn, `Nat.brecOn.go, `Nat.casesOn, `Nat.decEq, `Nat.decEq._proof_1,
  `Nat.decEq.match_1, `Nat.eq_of_beq_eq_true, `Nat.eq_of_beq_eq_true._f, `Nat.mul, `Nat.mul._f,
  `Nat.mul.match_1, `Nat.ne_of_beq_eq_false, `Nat.ne_of_beq_eq_false._f, `Nat.noConfusion,
  `Nat.noConfusionType, `Nat.pow, `Nat.pow._f, `Nat.pow.match_1, `Nat.pred, `Nat.rec, `Nat.recOn,
  `Nat.sub, `Nat.sub._f, `Nat.succ, `Nat.zero, `Not, `OfNat, `OfNat.mk, `OfNat.ofNat, `OfNat.rec,
  `PProd, `PProd.casesOn, `PProd.mk, `PProd.rec, `PUnit, `PUnit.casesOn, `PUnit.rec, `PUnit.unit,
  `Unit, `Unit.unit, `absurd, `cast, `cond, `cond.match_1, `eq_of_heq, `heq_of_eq, `instAddNat,
  `instHAdd, `instOfNatNat, `rfl]

/-- Rewrite tactics construct these equality certificates by name. -/
public def rewriteCasts := #[`Eq.mp, `Eq.mpr]
private def primitiveName (name : Name) :=
  rewriteCasts.contains name ||
  [`Nat.div, `Nat.mod, `Nat.gcd, `Nat.land, `Nat.xor, `binderNameHint].contains name || taskPrimitives.contains name || thunkPrimitives.contains name ||
    coercionPrimitives.contains name || scientificPrimitives.contains name || binderAnnotations.contains name || natPrimitives.contains name || enumPrimitives.contains name

/-- The resolver looks up generated theorem names under their physical parent before consulting aliases. -/
private def reservedEquation : Name → Bool
  | .str parent suffix =>
    primitiveName parent && (Meta.isEqnLikeSuffix suffix || suffix == "congr_simp")
  | _ => false

/-- Smart unfolding looks up the helper under the kernel name of the recursive definition. -/
private def primitiveUnfolding (name : Name) : Bool :=
  name == Meta.mkSmartUnfoldingNameFor name.getPrefix && primitiveName name.getPrefix

public def usesRoot (name : Name) := primitiveName name || reservedEquation name || primitiveUnfolding name

/-- Modules whose pinned defeq and backward-defeq theorem registrations are reproduced at each visibility. -/
public def defeqTagModule (owner : Name) : Bool :=
  #[`OmegaInit.Data.Iterators.Consumers.Monadic.Loop,
    `OmegaInit.Data.String.Decode,
    `OmegaInit.Grind.Norm,
    `OmegaInit.Grind.Lemmas,
    `OmegaInit.Data.String.Lemmas.Basic,
    `OmegaInit.Grind.Ring.Envelope,
    `OmegaInit.SizeOf,
    `OmegaInit.GetElem,
    `OmegaInit.Data.Range.Polymorphic.NatLemmas,
    `OmegaInit.Data.Range.Polymorphic.IntLemmas,
    `OmegaInit.Prelude,
    `OmegaInit.Core,
    `OmegaInit.PropLemmas,
    `OmegaInit.Data.String.Defs,
    `OmegaInit.Data.String.Basic,
    `OmegaInit.Data.String.Slice,
    `OmegaInit.Data.Slice.Array.Lemmas,
    `OmegaInit.Grind.Ring.CommSolver,
    `OmegaInit.Data.List.Find,
    `OmegaInit.Data.List.Scan.Lemmas, `OmegaInit.Data.List.ToArray, `OmegaInit.Data.Array.Bootstrap,
    `OmegaInit.Data.List.Control,
    `OmegaInit.Data.List.Attach,
    `OmegaInit.Data.Array.Attach,
    `OmegaInit.Data.Fin.Fold,
    `OmegaInit.Control.Basic,
    `OmegaInit.WF,
    `OmegaInit.Data.List.Impl,
    `OmegaInit.Data.List.MinMax,
    `OmegaInit.Data.String.Lemmas.Pattern.Char,
    `OmegaInit.Data.String.Lemmas.Pattern.Pred,
    `OmegaInit.SimpLemmas,
    `OmegaInit.Internal.Order.Basic,
    `OmegaInit.Data.Order.Ord,
    `OmegaInit.Data.Nat.Basic,
    `OmegaInit.Data.Nat.Div.Basic,
    `OmegaInit.Data.Float.Model.Unpacked.Pack.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.Iterators,
    `OmegaInit.Data.List.Lemmas,
    `OmegaInit.Data.List.Sublist,
    `OmegaInit.Data.Array.Basic,
    `OmegaInit.Data.Array.DecidableEq,
    `OmegaInit.Data.Array.Lemmas,
    `OmegaInit.Data.Int.Basic,
    `OmegaInit.Data.List.Basic,
    `OmegaInit.Data.List.BasicAux,
    `OmegaInit.Data.Bool,
    `OmegaInit.Data.Ord.Basic,
    `OmegaInit.Data.Order.Lemmas,
    `OmegaInit.WFComputable,
    `OmegaInit.Data.UInt.Bitwise,
    `OmegaInit.Data.Int.Order,
    `OmegaInit.Data.Int.DivMod.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.RangeIterator,
    `OmegaInit.Data.Int.Linear,
    `OmegaInit.Data.BitVec.Bitblast,
    `OmegaInit.Data.Nat.Internal.Linear,
    `OmegaInit.Data.Int.LemmasAux,
    `OmegaInit.Data.Int.Pow,
    `OmegaInit.Data.String.Lemmas.Order,
    `OmegaInit.Data.String.Lemmas.FindPos,
    `OmegaInit.Data.String.Termination,
    `OmegaInit.Data.String.Lemmas.Pattern.String.ForwardPattern,
    `OmegaInit.Data.String.Lemmas.Pattern.Find.String,
    `OmegaInit.Data.String.Lemmas.Pattern.String.ForwardSearcher,
    `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.Basic,
    `OmegaInit.Data.Vector.Basic, `OmegaInit.Data.Vector.Lemmas,
    `OmegaInit.Data.Vector.Perm,
    `OmegaInit.Data.Vector.Count, `OmegaInit.Data.Vector.Find,
    `OmegaInit.Data.Vector.Attach, `OmegaInit.Data.Vector.MapIdx, `OmegaInit.Data.Vector.Range,
    `OmegaInit.Data.Array.Count, `OmegaInit.Data.Array.Find, `OmegaInit.Data.Array.Range,
    `OmegaInit.Data.Dyadic.Basic, `OmegaInit.Data.Array.Sort.Lemmas, `OmegaInit.Data.Array.MapIdx, `OmegaInit.Data.List.MapIdx,
    `OmegaInit.Data.List.Sort.Impl, `OmegaInit.Data.List.Nat.Range, `OmegaInit.Data.List.Range, `OmegaInit.Data.List.Zip,
    `OmegaInit.Data.Array.Zip, `OmegaInit.Data.Array.Nat, `OmegaInit.Data.Vector.Nat, `OmegaInit.Data.Vector.Int, `OmegaInit.Data.Array.Int,
    `OmegaInit.Data.Array.TakeDrop, `OmegaInit.Data.List.Nat.Pairwise,
    `OmegaInit.Data.List.MinMaxIdx, `OmegaInit.Data.List.MinMaxOn, `OmegaInit.Data.Fin.Package, `OmegaInit.BinderNameHint, `OmegaInit.MethodSpecsSimp, `OmegaInit.Data.Nat.Sqrt.Lemmas, `OmegaInit.Data.Array.GetLit,
    `OmegaInit.Data.ByteArray.Basic, `OmegaInit.Data.ByteArray.Bootstrap, `OmegaInit.Data.ByteArray.Lemmas,
    `OmegaInit.Data.BitVec.Bootstrap, `OmegaInit.Data.BitVec.Lemmas, `OmegaInit.Data.Int.Lemmas, `OmegaInit.Data.Char.Lemmas, `OmegaInit.Data.Int.ToString, `OmegaInit.Data.String.Substring, `OmegaInit.Data.String.Lemmas.Search, `OmegaInit.Data.String.Iterate, `OmegaInit.Data.String.Subslice, `OmegaInit.Data.String.PosRaw,
    `OmegaInit.Data.String.Lemmas.Intercalate, `OmegaInit.Data.Fin.Lemmas,
    `OmegaInit.Grind.FieldNormNum,
    `OmegaInit.Data.SInt.IntToBitVec, `OmegaInit.Data.UInt.IntToBitVec,
    `OmegaInit.Data.SInt.Bitwise, `OmegaInit.Data.SInt.Lemmas, `OmegaInit.Data.UInt.Lemmas, `OmegaInit.GrindInstances.Ring.UInt,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Append,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.FilterMap,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.Take,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Monadic.ULift,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap, `OmegaInit.Data.Iterators.Lemmas.Combinators.FlatMap,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Take, `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift, `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect,
    `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop,
    `OmegaInit.Data.List.Erase,
    `OmegaInit.Data.List.Monadic,
    `OmegaInit.Data.List.Nat.Basic,
    `OmegaInit.Data.List.Nat.InsertIdx,
    `OmegaInit.Data.List.Perm,
    `OmegaInit.Data.List.Sort.Lemmas,
    `OmegaInit.Data.List.SplitOn.Lemmas,
    `OmegaInit.Data.List.TakeDrop,
    `OmegaInit.Data.OfScientific,
    `OmegaInit.Data.Option.Attach,
    `OmegaInit.Data.Option.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.BitVec,
    `OmegaInit.Data.Range.Polymorphic.Int,
    `OmegaInit.Data.Rat.Lemmas,
    `OmegaInit.Data.Slice.Array.Iterator, `OmegaInit.Data.Slice.List.Lemmas,
    `OmegaInit.Data.Slice.InternalLemmas,
    `OmegaInit.Data.String.Lemmas.Iterate, `OmegaInit.Data.String.Substring, `OmegaInit.Data.String.Lemmas.Search, `OmegaInit.Data.String.Iterate,
    `OmegaInit.Data.String.Modify,
    `OmegaInit.Data.String.Lemmas.Modify,
    `OmegaInit.Data.String.Lemmas.Slice,
    `OmegaInit.Data.String.Lemmas.Splits,
    `OmegaInit.Data.String.Lemmas.Pattern.String.Basic,
    `OmegaInit.Data.String.Lemmas.Pattern.Find.Basic,
    `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic,
    `OmegaInit.Data.String.Lemmas.Pattern.Basic,
    `OmegaInit.Data.String.Pattern.Basic].contains owner

/-- Modules that publish direct, named simp theorems at their defining sites. -/
public def directSimpModule (owner : Name) : Bool :=
  [`OmegaInit.Data.Iterators.Lemmas.Combinators.Take, `OmegaInit.Data.Iterators.Lemmas.Consumers.Monadic.Collect, `OmegaInit.Data.Iterators.Lemmas.Consumers.Collect,
    `OmegaInit.Data.String.Decode,
    `OmegaInit.Data.List.Nat.TakeDrop,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.ULift,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.Attach,
    `OmegaInit.Data.Iterators.Lemmas.Combinators.FilterMap,
    `OmegaInit.Data.String.Lemmas.Basic,
    `OmegaInit.SizeOf,
    `OmegaInit.GetElem,
    `OmegaInit.Data.RArray,
    `OmegaInit.Data.Range.Polymorphic.NatLemmas,
    `OmegaInit.Data.Iterators.Lemmas.Consumers.Loop,
    `OmegaInit.Data.Range.Polymorphic.Lemmas,
    `OmegaInit.Data.Range.Polymorphic.IntLemmas,
    `OmegaInit.Prelude,
    `OmegaInit.Core,
    `OmegaInit.PropLemmas,
    `OmegaInit.System.IOError,
    `OmegaInit.Data.String.Slice,
    `OmegaInit.Data.Slice.Array.Lemmas,
    `OmegaInit.Grind.Ring.CommSolver,
    `OmegaInit.Data.List.Find,
    `OmegaInit.Data.List.Scan.Lemmas, `OmegaInit.Data.List.ToArray, `OmegaInit.Data.Array.Bootstrap,
    `OmegaInit.Data.List.Control,
    `OmegaInit.Data.List.Attach,
    `OmegaInit.Data.List.Monadic,
    `OmegaInit.Data.List.Perm,
    `OmegaInit.Data.List.TakeDrop,
    `OmegaInit.Data.List.Erase,
    `OmegaInit.Data.Array.Attach,
    `OmegaInit.Data.Option.Attach,
    `OmegaInit.Data.Fin.Fold,
    `OmegaInit.Control.Basic,
    `OmegaInit.WF,
    `OmegaInit.Data.List.Impl,
    `OmegaInit.Data.List.MinMax,
    `OmegaInit.Data.String.Lemmas.Pattern.Basic,
    `OmegaInit.Data.String.Pattern.Basic,
    `OmegaInit.Data.Float.Float32,
    `OmegaInit.Data.Float.Float,
    `OmegaInit.System.IO,
    `OmegaInit.SimpLemmas,
    `OmegaInit.Internal.Order.Basic,
    `OmegaInit.Data.Order.Ord,
    `OmegaInit.Data.Nat.Basic,
    `OmegaInit.Data.Nat.Div.Basic,
    `OmegaInit.Data.SInt.Basic,
    `OmegaInit.Data.List.Sublist,
    `OmegaInit.Data.Array.Basic,
    `OmegaInit.Data.Array.Lemmas,
    `OmegaInit.Data.Array.DecidableEq,
    `OmegaInit.Data.Int.Basic,
    `OmegaInit.Data.Ord.Basic,
    `OmegaInit.Data.Order.Lemmas,
    `OmegaInit.Data.Format.Basic,
    `OmegaInit.Data.UInt.Bitwise,
    `OmegaInit.Data.Range.Polymorphic.RangeIterator,
    `OmegaInit.Data.Int.Linear,
    `OmegaInit.Data.Nat.Internal.Linear,
    `OmegaInit.Data.Option.Lemmas,
    `OmegaInit.Data.Fin.Lemmas,
    `OmegaInit.Data.Int.LemmasAux,
    `OmegaInit.Data.String.Lemmas.IsEmpty,
    `OmegaInit.Data.String.Lemmas.Order,
    `OmegaInit.Data.String.Lemmas.FindPos,
    `OmegaInit.Data.String.Termination,
    `OmegaInit.Data.String.Lemmas.Pattern.Find.String,
    `OmegaInit.Data.String.Lemmas.Pattern.String.ForwardSearcher,
    `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.String,
    `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.Char,
    `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.Pred,
    `OmegaInit.Data.String.Lemmas.Pattern.TakeDrop.Basic,
    `OmegaInit.Data.Vector.Basic, `OmegaInit.Data.Vector.Lemmas,
    `OmegaInit.Data.Vector.Algebra, `OmegaInit.Data.Vector.Perm,
    `OmegaInit.Data.Vector.Count, `OmegaInit.Data.Vector.Find, `OmegaInit.Data.Vector.Monadic,
    `OmegaInit.Data.Vector.Attach, `OmegaInit.Data.Vector.MapIdx, `OmegaInit.Data.Vector.Range, `OmegaInit.Data.Vector.Zip,
    `OmegaInit.Data.Array.Count, `OmegaInit.Data.Array.Find, `OmegaInit.Data.Array.Range,
    `OmegaInit.Data.Dyadic.Basic, `OmegaInit.Data.Array.Sort.Lemmas, `OmegaInit.Data.Array.MapIdx, `OmegaInit.Data.List.MapIdx,
    `OmegaInit.Data.Rat.Lemmas, `OmegaInit.Data.List.Sort.Lemmas,
    `OmegaInit.Data.List.Nat.Range, `OmegaInit.Data.List.Nat.Sublist,
    `OmegaInit.Data.List.Nat.Sum, `OmegaInit.Data.List.Range, `OmegaInit.Data.List.Zip,
    `OmegaInit.Data.Array.Zip, `OmegaInit.Data.Array.Nat, `OmegaInit.Data.Vector.Erase, `OmegaInit.Data.Vector.Nat, `OmegaInit.Data.Vector.Int, `OmegaInit.Data.Array.Int, `OmegaInit.Data.String.Lemmas.TakeDrop,
    `OmegaInit.Data.List.Nat.Pairwise, `OmegaInit.Grind.Ordered.Linarith, `OmegaInit.System.FilePath, `OmegaInit.Data.List.MinMaxIdx,
    `OmegaInit.Data.List.MinMaxOn, `OmegaInit.Data.Array.MinMax, `OmegaInit.Data.Nat.ToString,
    `OmegaInit.Data.Fin.Package, `OmegaInit.Data.Bool, `OmegaInit.Data.Order.PackageFactories,
    `OmegaInit.Data.Array.Erase, `OmegaInit.Data.Array.InsertIdx, `OmegaInit.Data.Vector.Extract, `OmegaInit.Data.Vector.InsertIdx, `OmegaInit.Data.BitVec.Bootstrap, `OmegaInit.Data.BitVec.Bitblast, `OmegaInit.Data.BitVec.Lemmas, `OmegaInit.Data.ByteArray.Basic, `OmegaInit.Data.ByteArray.Lemmas,
    `OmegaInit.Data.List.Basic,
    `OmegaInit.Data.List.BasicAux, `OmegaInit.Data.List.Lemmas, `OmegaInit.Data.List.Nat.Basic, `OmegaInit.Data.List.Nat.Erase,
    `OmegaInit.Data.String.Lemmas.Iterate, `OmegaInit.Data.List.Nat.InsertIdx, `OmegaInit.Data.List.Nat.Modify, `OmegaInit.Data.List.Sort.Basic, `OmegaInit.Data.List.SplitOn.Lemmas, `OmegaInit.Data.String.Substring, `OmegaInit.Data.String.Lemmas.Search, `OmegaInit.Data.String.Iterate, `OmegaInit.Data.String.Subslice, `OmegaInit.Data.String.Basic,
    `OmegaInit.Data.String.Lemmas.Length, `OmegaInit.Data.String.Lemmas.Modify,
    `OmegaInit.Data.String.Lemmas.Pattern.Find.Basic,
    `OmegaInit.Data.String.Lemmas.Pattern.Split.Basic,
    `OmegaInit.Data.String.Lemmas.Intercalate, `OmegaInit.Data.String.Lemmas.Splits, `OmegaInit.Data.String.Lemmas.Slice, `OmegaInit.Data.String.Modify, `OmegaInit.Data.String.Defs, `OmegaInit.Data.Int.Lemmas, `OmegaInit.Data.Int.Order, `OmegaInit.Data.Int.Pow,
    `OmegaInit.Data.UInt.Lemmas, `OmegaInit.Data.SInt.Bitwise, `OmegaInit.Data.SInt.Lemmas,
    `OmegaInit.Data.Int.DivMod.Lemmas, `OmegaInit.Data.Int.Gcd, `OmegaInit.Data.Int.ToString, `OmegaInit.Data.String.PosRaw,
    `OmegaInit.Data.Nat.Lcm, `OmegaInit.Data.List.Int.Sum, `OmegaInit.Data.List.Int.Prod, `OmegaInit.Data.List.Nat.Prod,
    `OmegaInit.Data.Float.Model.Unpacked.Pack.Lemmas, `OmegaInit.Data.Option.List, `OmegaInit.Data.Char.Lemmas, `OmegaInit.Data.Char.Ordinal,
    `OmegaInit.Data.Option.Array, `OmegaInit.Data.Vector.DecidableEq, `OmegaInit.Data.Iterators.Combinators.Monadic.Append,
    `OmegaInit.Data.Iterators.Combinators.Monadic.Attach, `OmegaInit.Data.Iterators.Producers.Monadic.List,
    `OmegaInit.Data.Iterators.Combinators.Monadic.Take, `OmegaInit.Data.Iterators.Combinators.Monadic.ULift,
    `OmegaInit.Data.Iterators.PostconditionMonad, `OmegaInit.Data.Range.Basic, `OmegaInit.Data.Range.Lemmas,
    `OmegaInit.Data.Slice.Array.Iterator, `OmegaInit.Data.Slice.List.Basic, `OmegaInit.Data.Slice.List.Lemmas].contains owner

/-- Keep the pinned simp entries whose marker and equation are present in this product. -/
public def binderHintSimpEntries (source : Environment) (idx : ModuleIdx) (level : OLeanLevel)
    (available : Name → Bool) :=
  (Meta.simpExtension.ext.getModuleEntries source idx (level := level)).filter fun
    | .global (.thm rule) => available rule.origin.key
    | .global (.toUnfold n) => available n
    | .global (.toUnfoldThms n eqns) => available n && eqns.all available
    | .scoped .. => false

/-- Quotient primitives have fixed kernel names. Their public Omega definitions use
the original binder types, referring to Omega constructors and to the kernel equality. -/
public def quotientPrimitives := #[`Quot, `Quot.mk, `Quot.ind, `Quot.lift]

public def quotientInterface (ci : ConstantInfo) : DefinitionVal :=
  let name := `Omega ++ ci.name
  let type := ci.type.replace fun
    | .const n ls => some (.const (if usesRoot n then n else `Omega ++ n) ls)
    | _ => none
  { name, type, levelParams := ci.levelParams, value := mkConst ci.name (ci.levelParams.map Level.param),
    all := [name], hints := .regular 1, safety := .safe }

public def isPrimitive (owner name : Name) : Bool :=
  (owner == `OmegaInit.BinderNameHint && name == `binderNameHint) ||
  (owner == `OmegaInit.Data.Nat.Gcd && name == `Nat.gcd) ||
  (owner == `OmegaInit.Data.Nat.Bitwise.Basic && (name == `Nat.land || name == `Nat.xor)) ||
  (owner.getRoot == `OmegaInit && reservedEquation name) ||
  (owner == `OmegaInit.Coe && coercionPrimitives.contains name) ||
  (owner == `OmegaInit.Data.OfScientific.Basic && scientificPrimitives.contains name) ||
  (owner == `OmegaInit.Core && (rewriteCasts.contains name || taskPrimitives.contains name || thunkPrimitives.contains name || enumPrimitives.contains name)) ||
  (owner == `OmegaInit.Prelude && (binderAnnotations.contains name || natPrimitives.contains name || [`Nat.div, `Nat.mod].contains name))

/-- Method lookup uses the structure's physical namespace, even when callers spell its alias. -/
public def aliasFor? (official : Name) : Option (Name × Name) :=
  if primitiveUnfolding official then none
  else if usesRoot official then some (`Omega ++ official, official)
  else if (usesRoot official.getPrefix) && !official.isInternal then some (official, `Omega ++ official)
  else none

/-- Express a string literal with strict character and string constructors. -/
public def stringTerm (s : String) : Expr :=
  let char := mkConst `Omega.Char
  let chars := s.toList.foldr (init := mkApp (mkConst `Omega.List.nil [.zero]) char) fun ch tail =>
    mkApp3 (mkConst `Omega.List.cons [.zero]) char (mkApp (mkConst `Omega.Char.ofNat) (mkRawNatLit ch.toNat)) tail
  mkApp (mkConst `Omega.String.ofList) chars

end OmegaChecks.InitCompiler.RootNames
