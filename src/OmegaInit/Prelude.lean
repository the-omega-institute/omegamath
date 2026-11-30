module
public import Init.Prelude

/-! Namespace aliases to the pinned public interface. -/
public section
namespace Omega
export _root_ (Add Add.mk.noConfusion And AndOp AndOp.mk.noConfusion AndThen AndThen.mk.noConfusion Append Append.mk.noConfusion Applicative Applicative.mk.noConfusion Array Array.appendCore.loop Array.appendCore.loop.match_1 Array.extract.loop Array.mk.noConfusion BEq BEq.mk.noConfusion Bind Bind.mk.noConfusion BitVec BitVec.decEq.match_1 BitVec.ofFin.noConfusion Bool Bool.Internal.and.match_1 Bool.Reflects.match_1 Bool.dcond.match_1 Bool.decEq.match_1 Bool.false.elim Bool.true.elim ByteArray ByteArray.mk.noConfusion ByteArray.push.match_1 ByteArray.size.match_1 Char Char.mk.noConfusion Complement Complement.mk.noConfusion Decidable Decidable.intro.noConfusion DecidableEq DecidableLE DecidableLT DecidablePred DecidableRel Div Div.mk.noConfusion Dvd Dvd.mk.noConfusion EStateM EStateM.Backtrackable EStateM.Backtrackable.mk.noConfusion EStateM.Result EStateM.Result.error.elim EStateM.Result.error.noConfusion EStateM.Result.ok.elim EStateM.Result.ok.noConfusion EStateM.adaptExcept EStateM.adaptExcept.match_1 EStateM.bind EStateM.bind.match_1 EStateM.dummyRestore EStateM.dummySave EStateM.get EStateM.instInhabited EStateM.instInhabitedResult EStateM.instMonad EStateM.instMonadExceptOfOfBacktrackable EStateM.instMonadStateOf EStateM.instOrElseOfBacktrackable EStateM.map EStateM.modifyGet EStateM.modifyGet.match_1 EStateM.nonBacktrackable EStateM.orElse EStateM.pure EStateM.run EStateM.run' EStateM.seqRight EStateM.set EStateM.throw EStateM.tryCatch EStateM.tryCatch.match_1 Empty Eq Except Except.error.elim Except.error.noConfusion Except.ok.elim Except.ok.noConfusion False Fin Fin.mk.noConfusion Functor Functor.mk.noConfusion HAdd HAdd.mk.noConfusion HAnd HAnd.mk.noConfusion HAndThen HAndThen.mk.noConfusion HAppend HAppend.mk.noConfusion HDiv HDiv.mk.noConfusion HEq HMod HMod.mk.noConfusion HMul HMul.mk.noConfusion HOr HOr.mk.noConfusion HOrElse HOrElse.mk.noConfusion HPow HPow.mk.noConfusion HSMul HSMul.mk.noConfusion HShiftLeft HShiftLeft.mk.noConfusion HShiftRight HShiftRight.mk.noConfusion HSub HSub.mk.noConfusion HXor HXor.mk.noConfusion Hashable Hashable.mk.noConfusion HomogeneousPow HomogeneousPow.mk.noConfusion Inhabited Inhabited.mk.noConfusion Inv Inv.mk.noConfusion LE LE.mk.noConfusion LT LT.mk.noConfusion Lean.Macro.Context Lean.Macro.Context.mk.noConfusion Lean.Macro.Exception Lean.Macro.Exception.error.elim Lean.Macro.Exception.error.noConfusion Lean.Macro.Exception.unsupportedSyntax.elim Lean.Macro.Methods Lean.Macro.MethodsRef Lean.Macro.MethodsRefPointed Lean.Macro.State Lean.Macro.addMacroScope Lean.Macro.expandMacro? Lean.Macro.getCurrNamespace Lean.Macro.getMethods Lean.Macro.hasDecl Lean.Macro.instInhabitedMethods Lean.Macro.instInhabitedMethods.default Lean.Macro.instInhabitedMethodsRef Lean.Macro.instInhabitedState Lean.Macro.instInhabitedState.default Lean.Macro.instMonadQuotationMacroM Lean.Macro.instMonadRefMacroM Lean.Macro.instNonemptyMethodsRef Lean.Macro.mkMethods Lean.Macro.resolveGlobalName Lean.Macro.resolveNamespace Lean.Macro.throwError Lean.Macro.throwErrorAt Lean.Macro.throwUnsupported Lean.Macro.trace Lean.Macro.withFreshMacroScope Lean.Macro.withIncRecDepth Lean.MacroScopesView.mk.noConfusion Lean.MonadQuotation.mk.noConfusion Lean.MonadRef.mk.noConfusion Lean.Name.anonymous.elim Lean.Name.append.match_1 Lean.Name.appendCore.match_1 Lean.Name.brecOn.eq Lean.Name.brecOn.go Lean.Name.hasMacroScopes.match_1 Lean.Name.num.elim Lean.Name.num.noConfusion Lean.Name.str.elim Lean.Name.str.noConfusion Lean.ParserDescr.binary.elim Lean.ParserDescr.binary.noConfusion Lean.ParserDescr.brecOn.eq Lean.ParserDescr.brecOn.go Lean.ParserDescr.cat.elim Lean.ParserDescr.cat.noConfusion Lean.ParserDescr.const.elim Lean.ParserDescr.const.noConfusion Lean.ParserDescr.node.elim Lean.ParserDescr.node.noConfusion Lean.ParserDescr.nodeWithAntiquot.elim Lean.ParserDescr.nodeWithAntiquot.noConfusion Lean.ParserDescr.nonReservedSymbol.elim Lean.ParserDescr.nonReservedSymbol.noConfusion Lean.ParserDescr.parser.elim Lean.ParserDescr.parser.noConfusion Lean.ParserDescr.sepBy.elim Lean.ParserDescr.sepBy.noConfusion Lean.ParserDescr.sepBy1.elim Lean.ParserDescr.sepBy1.noConfusion Lean.ParserDescr.symbol.elim Lean.ParserDescr.symbol.noConfusion Lean.ParserDescr.trailingNode.elim Lean.ParserDescr.trailingNode.noConfusion Lean.ParserDescr.unary.elim Lean.ParserDescr.unary.noConfusion Lean.ParserDescr.unicodeSymbol.elim Lean.ParserDescr.unicodeSymbol.noConfusion Lean.SourceInfo.none.elim Lean.SourceInfo.original.elim Lean.SourceInfo.original.noConfusion Lean.SourceInfo.synthetic.elim Lean.SourceInfo.synthetic.noConfusion Lean.Syntax.Preresolved.decl.elim Lean.Syntax.Preresolved.decl.noConfusion Lean.Syntax.Preresolved.namespace.elim Lean.Syntax.Preresolved.namespace.noConfusion Lean.Syntax.SepArray.mk.noConfusion Lean.Syntax.TSepArray.mk.noConfusion Lean.Syntax.atom.elim Lean.Syntax.atom.noConfusion Lean.Syntax.brecOn.eq Lean.Syntax.brecOn.go Lean.Syntax.brecOn_1.eq Lean.Syntax.brecOn_1.go Lean.Syntax.brecOn_2.eq Lean.Syntax.brecOn_2.go Lean.Syntax.ident.elim Lean.Syntax.ident.noConfusion Lean.Syntax.missing.elim Lean.Syntax.node.elim Lean.Syntax.node.noConfusion Lean.TSyntax.mk.noConfusion Lean.TSyntaxArray.mk Lean.TSyntaxArray.mkImpl Lean.TSyntaxArray.raw Lean.TSyntaxArray.rawImpl List List.append.match_1 List.beq.match_1 List.brecOn.eq List.brecOn.go List.concat.match_1 List.cons.elim List.cons.noConfusion List.flatten.match_1 List.foldl.match_1 List.get.match_1 List.hasDecEq.go List.hasDecEq.go.match_1 List.hasDecEq.go.match_3 List.lengthTRAux.match_1 List.nil.elim List.set.match_1 List.toByteArray.loop List.toByteArray.match_1 MProd MProd.mk.noConfusion Max Max.mk.noConfusion Membership Membership.mk.noConfusion Min Min.mk.noConfusion Mod Mod.mk.noConfusion Monad Monad.mk.noConfusion MonadEval MonadEval.mk.noConfusion MonadEvalT MonadEvalT.mk.noConfusion MonadExcept MonadExcept.mk.noConfusion MonadExcept.ofExcept.match_1 MonadExceptOf MonadExceptOf.mk.noConfusion MonadFunctor MonadFunctor.mk.noConfusion MonadFunctorT MonadFunctorT.mk.noConfusion MonadLift MonadLift.mk.noConfusion MonadLiftT MonadLiftT.mk.noConfusion MonadReader MonadReader.mk.noConfusion MonadReaderOf MonadReaderOf.mk.noConfusion MonadState MonadState.mk.noConfusion MonadStateOf MonadStateOf.mk.noConfusion MonadWithReader MonadWithReader.mk.noConfusion MonadWithReaderOf MonadWithReaderOf.mk.noConfusion Mul Mul.mk.noConfusion Nat Nat.add.match_1 Nat.beq.match_1 Nat.ble.match_1 Nat.brecOn.eq Nat.brecOn.go Nat.decEq.match_1 Nat.div.go Nat.div.go.match_1 Nat.mod.match_1 Nat.modCore.go Nat.mul.match_1 Nat.pow.match_1 Nat.succ.elim Nat.succ.noConfusion Nat.zero.elim NatPow NatPow.mk.noConfusion Neg Neg.mk.noConfusion Nonempty NonemptyType NonemptyType.type Not OfNat OfNat.mk.noConfusion One One.mk.noConfusion Option Option.getD.match_1 Option.none.elim Option.some.elim Option.some.noConfusion Or OrElse OrElse.mk.noConfusion OrOp OrOp.mk.noConfusion PEmpty PLift PLift.up.noConfusion PProd PProd.mk.noConfusion PULift PULift.up.noConfusion PUnit Pow Pow.mk.noConfusion Prod Prod.mk.noConfusion Pure Pure.mk.noConfusion Quot Quot.ind Quot.lift Quot.liftOn Quot.mk ReaderT ReaderT.adapt ReaderT.bind ReaderT.instApplicativeOfMonad ReaderT.instFunctorOfMonad ReaderT.instMonad ReaderT.instMonadExceptOf ReaderT.instMonadFunctor ReaderT.instMonadLift ReaderT.mk ReaderT.pure ReaderT.read ReaderT.run SMul SMul.mk.noConfusion Seq Seq.mk.noConfusion SeqLeft SeqLeft.mk.noConfusion SeqRight SeqRight.mk.noConfusion ShiftLeft ShiftLeft.mk.noConfusion ShiftRight ShiftRight.mk.noConfusion String String.Pos.Raw.mk.noConfusion String.decEq.match_1 String.decEq.match_3 String.ofByteArray.noConfusion Sub Sub.mk.noConfusion Substring.Raw Substring.Raw.bsize.match_1 Substring.Raw.mk.noConfusion Subtype Subtype.mk.noConfusion Trans Trans.mk.noConfusion True UInt16 UInt16.decEq.match_1 UInt16.ofBitVec.noConfusion UInt32 UInt32.decEq.match_1 UInt32.ofBitVec.noConfusion UInt64 UInt64.decEq.match_1 UInt64.ofBitVec.noConfusion UInt8 UInt8.decEq.match_1 UInt8.ofBitVec.noConfusion ULift ULift.up.noConfusion USize USize.decEq.match_1 USize.ofBitVec.noConfusion Unit Unit.unit XorOp XorOp.mk.noConfusion Zero Zero.mk.noConfusion absurd cast cond cond.match_1 congr congrArg congrFun congrFun' decEq decide_eq_false decide_eq_true dite eq_of_heq getModify getThe hash heq_of_eq id id_eq inferInstance instAddNat instBEqOfDecidableEq instDecidableAnd instDecidableAnd.match_1 instDecidableEqBitVec instDecidableEqBool instDecidableEqChar instDecidableEqChar.match_1 instDecidableEqFin instDecidableEqFin.match_1 instDecidableEqList instDecidableEqList.match_1 instDecidableEqList.match_3 instDecidableEqList.match_5 instDecidableEqNat instDecidableEqRaw instDecidableEqRaw.match_1 instDecidableEqRaw.match_3 instDecidableEqString instDecidableEqUInt16 instDecidableEqUInt32 instDecidableEqUInt64 instDecidableEqUInt8 instDecidableEqUSize instDecidableLeBitVec instDecidableLtBitVec instDecidableNot instDecidableNot.match_1 instDecidableOr instDecidableOr.match_1 instDecidableOr.match_3 instHAdd instHAndOfAndOp instHAndThenOfAndThen instHAppendOfAppend instHDiv instHMod instHMul instHOrElseOfOrElse instHOrOfOrOp instHPow instHSMul instHShiftLeftOfShiftLeft instHShiftRightOfShiftRight instHSub instHXorOfXorOp instHashableString instHashableSubtype instInhabitedBool instInhabitedBool.default instInhabitedExcept instInhabitedForall instInhabitedForallOfMonad instInhabitedList instInhabitedNat instInhabitedNonemptyType instInhabitedOfMonad instInhabitedOption instInhabitedRaw instInhabitedRaw_1 instInhabitedReaderT instInhabitedSort instInhabitedUInt16 instInhabitedUInt32 instInhabitedUInt64 instInhabitedUInt8 instInhabitedULift instInhabitedUSize instLEBitVec instLEFin instLENat instLEUInt32 instLEUInt8 instLTBitVec instLTFin instLTNat instLTUInt32 instLTUInt8 instMaxUInt32 instMinNat instMinUInt32 instMonadEvalOfMonadLift instMonadEvalT instMonadEvalTOfMonadEval instMonadExceptOfMonadExceptOf instMonadFunctorTOfMonadFunctor instMonadLiftT instMonadLiftTOfMonadLift instMonadReaderOfMonadReaderOf instMonadReaderOfOfMonadLift instMonadReaderOfReaderTOfMonad instMonadStateOfMonadStateOf instMonadStateOfOfMonadLift instMonadWithReaderOfMonadWithReaderOf instMonadWithReaderOfOfMonadFunctor instMonadWithReaderOfReaderT instMulNat instNatPowNat instNonemptyForall instNonemptyOfInhabited instNonemptyOfMonad instOfNatNat instPowNat instPowOfHomogeneousPow instSMulOfMul instSubNat instTransEq instTransEq_1 ite liftM maxOfLe minOfLe mixHash modify modifyGetThe modifyThe monadFunctorRefl namedPattern noConfusion_of_Nat of_decide_eq_false of_decide_eq_self_eq_true of_decide_eq_true optParam outParam panic panicCore readThe rfl semiOutParam throwThe tryCatchThe withTheReader «inferInstanceAs»)
end Omega
namespace Omega.Add
export _root_.Add (add casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.Add
namespace Omega.And
export _root_.And (casesOn intro left rec recOn right)
end Omega.And
namespace Omega.AndOp
export _root_.AndOp (and casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.AndOp
namespace Omega.AndThen
export _root_.AndThen (andThen casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.AndThen
namespace Omega.Append
export _root_.Append (append casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.Append
namespace Omega.Applicative
export _root_.Applicative (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toFunctor toPure toSeq toSeqLeft toSeqRight)
end Omega.Applicative
namespace Omega.Array
export _root_.Array (appendCore casesOn ctorIdx empty emptyWithCapacity extract get!Internal getD getInternal mk mkArray0 mkArray1 mkArray2 mkArray3 mkArray4 mkArray5 mkArray6 mkArray7 mkArray8 mkEmpty noConfusion noConfusionType push rec recOn size toList)
end Omega.Array
namespace Omega.BEq
export _root_.BEq (beq casesOn mk noConfusion noConfusionType rec recOn)
end Omega.BEq
namespace Omega.Bind
export _root_.Bind (bind casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.Bind
namespace Omega.BitVec
export _root_.BitVec (casesOn ctorIdx decEq noConfusion noConfusionType ofFin ofNat ofNatLT rec recOn toFin toNat)
end Omega.BitVec
namespace Omega.Bool
export _root_.Bool (Reflects and and_eq_internalAnd beq casesOn ctorElim ctorElimType ctorIdx dcond decEq eq_false_of_ne_true eq_true_of_ne_false false ne_false_of_eq_true ne_true_of_eq_false noConfusion noConfusionType not not_eq_internalNot or or_eq_internalOr rec recOn true)
end Omega.Bool
namespace Omega.Bool.Internal
export _root_.Bool.Internal (and not or)
end Omega.Bool.Internal
namespace Omega.ByteArray
export _root_.ByteArray (IsValidUTF8 casesOn ctorIdx data empty emptyWithCapacity mk noConfusion noConfusionType push rec recOn size)
end Omega.ByteArray
namespace Omega.ByteArray.IsValidUTF8
export _root_.ByteArray.IsValidUTF8 (casesOn intro rec recOn)
end Omega.ByteArray.IsValidUTF8
namespace Omega.Char
export _root_.Char (casesOn ctorIdx ext mk ne_of_val_ne noConfusion noConfusionType ofNat ofNatAux rec recOn utf8Size val val_eq_of_eq val_ne_of_ne valid)
end Omega.Char
namespace Omega.Complement
export _root_.Complement (casesOn complement ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.Complement
namespace Omega.Decidable
export _root_.Decidable (casesOn decide falseTrueCases intro isFalse isTrue noConfusion noConfusionType rec recOn reflects_decide)
end Omega.Decidable
namespace Omega.Div
export _root_.Div (casesOn ctorIdx div mk noConfusion noConfusionType rec recOn)
end Omega.Div
namespace Omega.Dvd
export _root_.Dvd (casesOn ctorIdx dvd mk noConfusion noConfusionType rec recOn)
end Omega.Dvd
namespace Omega.EStateM.Backtrackable
export _root_.EStateM.Backtrackable (casesOn ctorIdx mk noConfusion noConfusionType rec recOn restore save)
end Omega.EStateM.Backtrackable
namespace Omega.EStateM.Result
export _root_.EStateM.Result (casesOn ctorElim ctorElimType ctorIdx error noConfusion noConfusionType ok rec recOn)
end Omega.EStateM.Result
namespace Omega.Empty
export _root_.Empty (casesOn noConfusion noConfusionType rec recOn)
end Omega.Empty
namespace Omega.Eq
export _root_.Eq (casesOn ndrec ndrec_symm rec recOn refl subst symm trans)
end Omega.Eq
namespace Omega.Except
export _root_.Except (casesOn ctorElim ctorElimType ctorIdx error noConfusion noConfusionType ok rec recOn)
end Omega.Except
namespace Omega.False
export _root_.False (casesOn elim rec recOn)
end Omega.False
namespace Omega.Fin
export _root_.Fin (casesOn ctorIdx decLe decLt eq_of_val_eq isLt mk noConfusion noConfusionType rec recOn val val_eq_of_eq)
end Omega.Fin
namespace Omega.Fin.Internal
export _root_.Fin.Internal (ofNat)
end Omega.Fin.Internal
namespace Omega.Function
export _root_.Function (comp const)
end Omega.Function
namespace Omega.Functor
export _root_.Functor (casesOn ctorIdx map mapConst mk noConfusion noConfusionType rec recOn)
end Omega.Functor
namespace Omega.GE
export _root_.GE (ge)
end Omega.GE
namespace Omega.GT
export _root_.GT (gt)
end Omega.GT
namespace Omega.HAdd
export _root_.HAdd (casesOn ctorIdx hAdd mk noConfusion noConfusionType rec recOn)
end Omega.HAdd
namespace Omega.HAnd
export _root_.HAnd (casesOn ctorIdx hAnd mk noConfusion noConfusionType rec recOn)
end Omega.HAnd
namespace Omega.HAndThen
export _root_.HAndThen (casesOn ctorIdx hAndThen mk noConfusion noConfusionType rec recOn)
end Omega.HAndThen
namespace Omega.HAppend
export _root_.HAppend (casesOn ctorIdx hAppend mk noConfusion noConfusionType rec recOn)
end Omega.HAppend
namespace Omega.HDiv
export _root_.HDiv (casesOn ctorIdx hDiv mk noConfusion noConfusionType rec recOn)
end Omega.HDiv
namespace Omega.HEq
export _root_.HEq (casesOn rec recOn refl rfl)
end Omega.HEq
namespace Omega.HMod
export _root_.HMod (casesOn ctorIdx hMod mk noConfusion noConfusionType rec recOn)
end Omega.HMod
namespace Omega.HMul
export _root_.HMul (casesOn ctorIdx hMul mk noConfusion noConfusionType rec recOn)
end Omega.HMul
namespace Omega.HOr
export _root_.HOr (casesOn ctorIdx hOr mk noConfusion noConfusionType rec recOn)
end Omega.HOr
namespace Omega.HOrElse
export _root_.HOrElse (casesOn ctorIdx hOrElse mk noConfusion noConfusionType rec recOn)
end Omega.HOrElse
namespace Omega.HPow
export _root_.HPow (casesOn ctorIdx hPow mk noConfusion noConfusionType rec recOn)
end Omega.HPow
namespace Omega.HSMul
export _root_.HSMul (casesOn ctorIdx hSMul mk noConfusion noConfusionType rec recOn)
end Omega.HSMul
namespace Omega.HShiftLeft
export _root_.HShiftLeft (casesOn ctorIdx hShiftLeft mk noConfusion noConfusionType rec recOn)
end Omega.HShiftLeft
namespace Omega.HShiftRight
export _root_.HShiftRight (casesOn ctorIdx hShiftRight mk noConfusion noConfusionType rec recOn)
end Omega.HShiftRight
namespace Omega.HSub
export _root_.HSub (casesOn ctorIdx hSub mk noConfusion noConfusionType rec recOn)
end Omega.HSub
namespace Omega.HXor
export _root_.HXor (casesOn ctorIdx hXor mk noConfusion noConfusionType rec recOn)
end Omega.HXor
namespace Omega.Hashable
export _root_.Hashable (casesOn ctorIdx hash mk noConfusion noConfusionType rec recOn)
end Omega.Hashable
namespace Omega.HomogeneousPow
export _root_.HomogeneousPow (casesOn ctorIdx mk noConfusion noConfusionType pow rec recOn)
end Omega.HomogeneousPow
namespace Omega.Inhabited
export _root_.Inhabited (casesOn default mk noConfusion noConfusionType rec recOn)
end Omega.Inhabited
namespace Omega.Inv
export _root_.Inv (casesOn ctorIdx inv mk noConfusion noConfusionType rec recOn)
end Omega.Inv
namespace Omega.LE
export _root_.LE (casesOn ctorIdx le mk noConfusion noConfusionType rec recOn)
end Omega.LE
namespace Omega.LT
export _root_.LT (casesOn ctorIdx lt mk noConfusion noConfusionType rec recOn)
end Omega.LT
namespace Omega.Lean
export _root_.Lean (Macro MacroM MacroScope MacroScopesView MonadQuotation MonadRef Name ParserDescr SourceInfo Syntax SyntaxNodeKind SyntaxNodeKinds TSyntax TSyntaxArray TrailingParserDescr addMacroScope charLitKind choiceKind defaultMaxRecDepth extractMacroScopes fieldIdxKind firstFrontendMacroScope groupKind hexnumKind hygieneInfoKind identKind instAppendName instHashableName instInhabitedMacroScopesView instInhabitedName instInhabitedParserDescr instInhabitedSourceInfo instInhabitedSyntax instInhabitedTSyntax instMonadQuotationOfMonadFunctorOfMonadLift instMonadRefOfMonadLiftOfMonadFunctor interpolatedStrKind interpolatedStrLitKind maxRecDepthErrorMessage mkAtom mkAtomFrom mkNode mkNullNode nameLitKind nullKind numLitKind replaceRef reservedMacroScope scientificLitKind strLitKind withRef withRef?)
end Omega.Lean
namespace Omega.Lean.Macro.Context
export _root_.Lean.Macro.Context (casesOn ctorIdx currMacroScope currRecDepth maxRecDepth methods mk noConfusion noConfusionType quotContext rec recOn ref)
end Omega.Lean.Macro.Context
namespace Omega.Lean.Macro.Exception
export _root_.Lean.Macro.Exception (casesOn ctorElim ctorElimType ctorIdx error noConfusion noConfusionType rec recOn unsupportedSyntax)
end Omega.Lean.Macro.Exception
namespace Omega.Lean.Macro.Methods
export _root_.Lean.Macro.Methods (casesOn expandMacro? getCurrNamespace hasDecl mk rec recOn resolveGlobalName resolveNamespace)
end Omega.Lean.Macro.Methods
namespace Omega.Lean.Macro.State
export _root_.Lean.Macro.State (casesOn ctorIdx macroScope noConfusion noConfusionType rec recOn traceMsgs)
end Omega.Lean.Macro.State
namespace Omega.Lean.MacroScopesView
export _root_.Lean.MacroScopesView (casesOn ctorIdx ctx imported mk name noConfusion noConfusionType rec recOn review scopes)
end Omega.Lean.MacroScopesView
namespace Omega.Lean.MonadQuotation
export _root_.Lean.MonadQuotation (addMacroScope casesOn ctorIdx getContext getCurrMacroScope getMainModule mk noConfusion noConfusionType rec recOn toMonadRef withFreshMacroScope)
end Omega.Lean.MonadQuotation
namespace Omega.Lean.MonadRef
export _root_.Lean.MonadRef (casesOn ctorIdx getRef mk mkInfoFromRefPos noConfusion noConfusionType rec recOn withRef)
end Omega.Lean.MonadRef
namespace Omega.Lean.Name
export _root_.Lean.Name (anonymous append appendCore below beq brecOn casesOn ctorElim ctorElimType ctorIdx eraseMacroScopes hasMacroScopes hash instBEq mkNum mkSimple mkStr mkStr1 mkStr2 mkStr3 mkStr4 mkStr5 mkStr6 mkStr7 mkStr8 noConfusion noConfusionType num rec recOn simpMacroScopes str)
end Omega.Lean.Name
namespace Omega.Lean.ParserDescr
export _root_.Lean.ParserDescr (below binary brecOn casesOn cat const ctorElim ctorElimType ctorIdx noConfusion noConfusionType node nodeWithAntiquot nonReservedSymbol parser rec recOn sepBy sepBy1 symbol trailingNode unary unicodeSymbol)
end Omega.Lean.ParserDescr
namespace Omega.Lean.PrettyPrinter
export _root_.Lean.PrettyPrinter (UnexpandM Unexpander instMonadQuotationUnexpandM)
end Omega.Lean.PrettyPrinter
namespace Omega.Lean.SourceInfo
export _root_.Lean.SourceInfo (casesOn ctorElim ctorElimType ctorIdx fromRef getPos? getTailPos? getTrailing? getTrailingTailPos? noConfusion noConfusionType none original rec recOn synthetic)
end Omega.Lean.SourceInfo
namespace Omega.Lean.Syntax
export _root_.Lean.Syntax (Preresolved SepArray TSepArray atom below below_1 below_2 brecOn brecOn_1 brecOn_2 casesOn ctorElim ctorElimType ctorIdx getArg getArgs getHeadInfo getHeadInfo? getId getInfo? getKind getNumArgs getOptional? getPos? getTailPos? ident isIdent isMissing isNodeOf isOfKind matchesIdent matchesLit matchesNull missing noConfusion noConfusionType node node1 node2 node3 node4 node5 node6 node7 node8 rec recOn rec_1 rec_2 setKind)
end Omega.Lean.Syntax
namespace Omega.Lean.Syntax.Preresolved
export _root_.Lean.Syntax.Preresolved (casesOn ctorElim ctorElimType ctorIdx decl noConfusion noConfusionType rec recOn «namespace»)
end Omega.Lean.Syntax.Preresolved
namespace Omega.Lean.Syntax.SepArray
export _root_.Lean.Syntax.SepArray (casesOn ctorIdx elemsAndSeps mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Syntax.SepArray
namespace Omega.Lean.Syntax.TSepArray
export _root_.Lean.Syntax.TSepArray (casesOn ctorIdx elemsAndSeps mk noConfusion noConfusionType rec recOn)
end Omega.Lean.Syntax.TSepArray
namespace Omega.Lean.TSyntax
export _root_.Lean.TSyntax (casesOn ctorIdx mk noConfusion noConfusionType raw rec recOn)
end Omega.Lean.TSyntax
namespace Omega.List
export _root_.List (append below beq brecOn casesOn concat cons ctorElim ctorElimType ctorIdx flatMap flatten foldl get hasDecEq instDecidableEqNil instDecidableNilEq length lengthTR lengthTRAux map nil noConfusion noConfusionType rec recOn set toArray toByteArray utf8Encode)
end Omega.List
namespace Omega.MProd
export _root_.MProd (casesOn fst mk noConfusion noConfusionType rec recOn snd)
end Omega.MProd
namespace Omega.Max
export _root_.Max (casesOn ctorIdx max mk noConfusion noConfusionType rec recOn)
end Omega.Max
namespace Omega.Membership
export _root_.Membership (casesOn ctorIdx mem mk noConfusion noConfusionType rec recOn)
end Omega.Membership
namespace Omega.Min
export _root_.Min (casesOn ctorIdx min mk noConfusion noConfusionType rec recOn)
end Omega.Min
namespace Omega.Mod
export _root_.Mod (casesOn ctorIdx mk mod noConfusion noConfusionType rec recOn)
end Omega.Mod
namespace Omega.Monad
export _root_.Monad (casesOn ctorIdx mk noConfusion noConfusionType rec recOn toApplicative toBind)
end Omega.Monad
namespace Omega.MonadEval
export _root_.MonadEval (casesOn ctorIdx mk monadEval noConfusion noConfusionType rec recOn)
end Omega.MonadEval
namespace Omega.MonadEvalT
export _root_.MonadEvalT (casesOn ctorIdx mk monadEval noConfusion noConfusionType rec recOn)
end Omega.MonadEvalT
namespace Omega.MonadExcept
export _root_.MonadExcept (casesOn ctorIdx instOrElse mk noConfusion noConfusionType ofExcept orElse rec recOn throw tryCatch)
end Omega.MonadExcept
namespace Omega.MonadExceptOf
export _root_.MonadExceptOf (casesOn ctorIdx mk noConfusion noConfusionType rec recOn throw tryCatch)
end Omega.MonadExceptOf
namespace Omega.MonadFunctor
export _root_.MonadFunctor (casesOn ctorIdx mk monadMap noConfusion noConfusionType rec recOn)
end Omega.MonadFunctor
namespace Omega.MonadFunctorT
export _root_.MonadFunctorT (casesOn ctorIdx mk monadMap noConfusion noConfusionType rec recOn)
end Omega.MonadFunctorT
namespace Omega.MonadLift
export _root_.MonadLift (casesOn ctorIdx mk monadLift noConfusion noConfusionType rec recOn)
end Omega.MonadLift
namespace Omega.MonadLiftT
export _root_.MonadLiftT (casesOn ctorIdx mk monadLift noConfusion noConfusionType rec recOn)
end Omega.MonadLiftT
namespace Omega.MonadReader
export _root_.MonadReader (casesOn ctorIdx mk noConfusion noConfusionType read rec recOn)
end Omega.MonadReader
namespace Omega.MonadReaderOf
export _root_.MonadReaderOf (casesOn ctorIdx mk noConfusion noConfusionType read rec recOn)
end Omega.MonadReaderOf
namespace Omega.MonadState
export _root_.MonadState (casesOn ctorIdx get mk modifyGet noConfusion noConfusionType rec recOn set)
end Omega.MonadState
namespace Omega.MonadStateOf
export _root_.MonadStateOf (casesOn ctorIdx get mk modifyGet noConfusion noConfusionType rec recOn set)
end Omega.MonadStateOf
namespace Omega.MonadWithReader
export _root_.MonadWithReader (casesOn ctorIdx mk noConfusion noConfusionType rec recOn withReader)
end Omega.MonadWithReader
namespace Omega.MonadWithReaderOf
export _root_.MonadWithReaderOf (casesOn ctorIdx mk noConfusion noConfusionType rec recOn withReader)
end Omega.MonadWithReaderOf
namespace Omega.Mul
export _root_.Mul (casesOn ctorIdx mk mul noConfusion noConfusionType rec recOn)
end Omega.Mul
namespace Omega.Nat
export _root_.Nat (add add_pos_right below beq ble ble_eq_true_of_le ble_self_eq_true ble_succ_eq_true brecOn casesOn ctorElim ctorElimType ctorIdx ctorIdx_succ ctorIdx_zero decEq decLe decLt div div_rec_fuel_lemma div_rec_lemma eq_of_beq_eq_true eq_or_lt_of_le instDiv instMod isValidChar le le_antisymm le_of_ble_eq_true le_of_lt_succ le_of_succ_le_succ le_refl le_succ le_succ_of_le le_trans lt lt_add_one lt_irrefl lt_of_le_of_lt lt_of_le_of_ne lt_of_lt_of_le lt_of_not_le lt_or_ge lt_succ_of_le lt_succ_self lt_trans mod modCore modCoreGo_lt modCore_lt mod_lt mul mul_pos ne_of_beq_eq_false noConfusion noConfusionType not_le_of_not_ble_eq_true not_lt_zero not_succ_le_self not_succ_le_zero pow pow_pos pred pred_le pred_le_pred rec recOn sub sub_le sub_lt succ succ_le_succ succ_pos succ_sub_succ_eq_sub zero zero_le zero_lt_succ)
end Omega.Nat
namespace Omega.Nat.le
export _root_.Nat.le (casesOn rec recOn refl step)
end Omega.Nat.le
namespace Omega.NatPow
export _root_.NatPow (casesOn ctorIdx mk noConfusion noConfusionType pow rec recOn)
end Omega.NatPow
namespace Omega.Neg
export _root_.Neg (casesOn ctorIdx mk neg noConfusion noConfusionType rec recOn)
end Omega.Neg
namespace Omega.Nonempty
export _root_.Nonempty (casesOn elim intro rec recOn)
end Omega.Nonempty
namespace Omega.OfNat
export _root_.OfNat (casesOn ctorIdx mk noConfusion noConfusionType ofNat rec recOn)
end Omega.OfNat
namespace Omega.One
export _root_.One (casesOn ctorIdx mk noConfusion noConfusionType one rec recOn)
end Omega.One
namespace Omega.Option
export _root_.Option (casesOn ctorElim ctorElimType ctorIdx getD map noConfusion noConfusionType none rec recOn some)
end Omega.Option
namespace Omega.Or
export _root_.Or (casesOn elim inl inr intro_left intro_right neg_resolve_left neg_resolve_right rec recOn resolve_left resolve_right)
end Omega.Or
namespace Omega.OrElse
export _root_.OrElse (casesOn ctorIdx mk noConfusion noConfusionType orElse rec recOn)
end Omega.OrElse
namespace Omega.OrOp
export _root_.OrOp (casesOn ctorIdx mk noConfusion noConfusionType or rec recOn)
end Omega.OrOp
namespace Omega.PEmpty
export _root_.PEmpty (casesOn noConfusion noConfusionType rec recOn)
end Omega.PEmpty
namespace Omega.PLift
export _root_.PLift (casesOn down down_up noConfusion noConfusionType rec recOn up up_down)
end Omega.PLift
namespace Omega.PProd
export _root_.PProd (casesOn fst mk noConfusion noConfusionType rec recOn snd)
end Omega.PProd
namespace Omega.PULift
export _root_.PULift (casesOn down down_up noConfusion noConfusionType rec recOn up up_down)
end Omega.PULift
namespace Omega.PUnit
export _root_.PUnit (casesOn rec recOn unit)
end Omega.PUnit
namespace Omega.Pi
export _root_.Pi (instInhabited)
end Omega.Pi
namespace Omega.Pow
export _root_.Pow (casesOn ctorIdx mk noConfusion noConfusionType pow rec recOn)
end Omega.Pow
namespace Omega.Prod
export _root_.Prod (casesOn fst mk noConfusion noConfusionType rec recOn snd)
end Omega.Prod
namespace Omega.Pure
export _root_.Pure (casesOn ctorIdx mk noConfusion noConfusionType pure rec recOn)
end Omega.Pure
namespace Omega.SMul
export _root_.SMul (casesOn ctorIdx mk noConfusion noConfusionType rec recOn smul)
end Omega.SMul
namespace Omega.Seq
export _root_.Seq (casesOn ctorIdx mk noConfusion noConfusionType rec recOn seq)
end Omega.Seq
namespace Omega.SeqLeft
export _root_.SeqLeft (casesOn ctorIdx mk noConfusion noConfusionType rec recOn seqLeft)
end Omega.SeqLeft
namespace Omega.SeqRight
export _root_.SeqRight (casesOn ctorIdx mk noConfusion noConfusionType rec recOn seqRight)
end Omega.SeqRight
namespace Omega.ShiftLeft
export _root_.ShiftLeft (casesOn ctorIdx mk noConfusion noConfusionType rec recOn shiftLeft)
end Omega.ShiftLeft
namespace Omega.ShiftRight
export _root_.ShiftRight (casesOn ctorIdx mk noConfusion noConfusionType rec recOn shiftRight)
end Omega.ShiftRight
namespace Omega.String
export _root_.String (casesOn ctorIdx decEq hash isValidUTF8 noConfusion noConfusionType ofByteArray ofList rawEndPos rec recOn toByteArray toRawSubstring toRawSubstring' utf8ByteSize utf8EncodeChar)
end Omega.String
namespace Omega.String.Pos
export _root_.String.Pos (Raw)
end Omega.String.Pos
namespace Omega.String.Pos.Raw
export _root_.String.Pos.Raw (byteIdx casesOn ctorIdx mk noConfusion noConfusionType rec recOn)
end Omega.String.Pos.Raw
namespace Omega.Sub
export _root_.Sub (casesOn ctorIdx mk noConfusion noConfusionType rec recOn sub)
end Omega.Sub
namespace Omega.Substring.Raw
export _root_.Substring.Raw (bsize casesOn ctorIdx mk noConfusion noConfusionType rec recOn startPos stopPos str)
end Omega.Substring.Raw
namespace Omega.Subtype
export _root_.Subtype (casesOn mk noConfusion noConfusionType property rec recOn val)
end Omega.Subtype
namespace Omega.System.Platform
export _root_.System.Platform (getNumBits numBits numBits_eq)
end Omega.System.Platform
namespace Omega.Trans
export _root_.Trans (casesOn ctorIdx mk noConfusion noConfusionType rec recOn trans)
end Omega.Trans
namespace Omega.True
export _root_.True (casesOn intro rec recOn)
end Omega.True
namespace Omega.UInt16
export _root_.UInt16 (casesOn ctorIdx decEq noConfusion noConfusionType ofBitVec ofNatLT rec recOn size toBitVec)
end Omega.UInt16
namespace Omega.UInt32
export _root_.UInt32 (casesOn ctorIdx decEq decLe decLt isValidChar noConfusion noConfusionType ofBitVec ofNatLT rec recOn size toBitVec toNat)
end Omega.UInt32
namespace Omega.UInt64
export _root_.UInt64 (casesOn ctorIdx decEq noConfusion noConfusionType ofBitVec ofNatLT rec recOn size toBitVec)
end Omega.UInt64
namespace Omega.UInt8
export _root_.UInt8 (casesOn ctorIdx decEq decLe decLt le lt noConfusion noConfusionType ofBitVec ofNat ofNatLT rec recOn size toBitVec)
end Omega.UInt8
namespace Omega.ULift
export _root_.ULift (casesOn down down_up noConfusion noConfusionType rec recOn up up_down)
end Omega.ULift
namespace Omega.USize
export _root_.USize (casesOn ctorIdx decEq noConfusion noConfusionType ofBitVec ofNatLT rec recOn size size_eq size_pos toBitVec)
end Omega.USize
namespace Omega.XorOp
export _root_.XorOp (casesOn ctorIdx mk noConfusion noConfusionType rec recOn xor)
end Omega.XorOp
namespace Omega.Zero
export _root_.Zero (casesOn ctorIdx mk noConfusion noConfusionType rec recOn zero)
end Omega.Zero
