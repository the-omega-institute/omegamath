# Porting Lean Init to an isolated kernel

**English** | [简体中文](README.zh-CN.md)

[Architecture and verification](../../README.md)

## Generate and import modules

Run these commands from the repository root with the Lean version in `lean-toolchain`. The first command builds the strict foundation. The second generates an importable module tree in a directory that must not already exist. Before running the last command, save the Lean example below as `Example.lean`.

```sh
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- strict-lake build +OmegaInit
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- build .lake/init-port Init.Prelude
LEAN_PATH=.lake/init-port/lib lean Example.lean
```

The proof in `Example.lean` uses the generated product type and its first projection.

```lean
prelude
import OmegaInit.Prelude
open Omega

example (a : α) (b : β) : Omega.Eq (Prod.fst (Prod.mk a b)) a := Omega.rfl
```

The generated `OmegaInit.Prelude` provides `Omega.Quot`, `Omega.Quot.mk`, `Omega.Quot.ind` and `Omega.Quot.lift`. With an ordinary import, both eliminators reduce on the constructor. The Lean kernel recognizes quotients and equality by fixed names in the root namespace. In client code that opens `Omega`, write `Omega.Eq` to specify the ported equality.

Choose the import path for your environment.

- **Isolated kernel.** Use `lib/` with `prelude` as shown above. The zero-axiom audit and replay from an empty environment use this directory. Pass `--isolated-only` to generate just this version.
- **Ordinary Lean file.** Write `import OmegaInit.Prelude` and run `LEAN_PATH=.lake/init-port/hosted lean Example.lean`. The `hosted/` tree reuses the official root declarations while retaining the computational definitions of `Omega.Nat.div`, `Omega.Nat.mod` and `Omega.Nat.gcd`. Each native call has an individually checked equality certificate covering all inputs. The generator rechecks transitive dependencies and repeated proofs across modules in the host kernel.
- **Repository seed build.** Use `mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- strict-lake env lean Example.lean` for ordinary imports.

In `hosted/`, write client statements using the ported types and type classes in the `Omega` namespace. For example, `Omega.Fin.val_lt_last` applies to `Omega.Fin` and proves the comparison expressed by `Omega.Nat.lt`. The map-iterator instance equality in `OmegaInit.Data.Iterators.Combinators.Monadic.FilterMap` uses `Omega.Monad` and `Omega.Std.Iterators.PostconditionT`. The corresponding public aliases in the root Lake package use the official Lean types.

## Select the build scope and inspect the output

After the output directory, pass one or more official module names. Omit them to scan every `Init` module in the pinned toolchain, including those that need separate imports. For a full build, run `mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- build .lake/init-port-all`.

Use `--seed PATH` to select a compiled strict seed. The default is `.lake/build/omega-strict/lib/lean`. The tool copies the compiled seed files into an isolated temporary directory, then translates dependencies, proof terms, definitions, inductive families and recursors from the pinned official modules. The Lean kernel checks each candidate declaration. The environment variable `OMEGA_PORT_HEARTBEATS` sets the raw heartbeat budget per candidate. The default is 5000.

The generator publishes the output directory only after the checks succeed.

- `inventory.jsonl` records the official module, declaration name, visibility, porting result and direct blocking dependencies in order. The `added` count includes kernel-generated constructors and recursors, private declarations and compiler internals. The `existing` status indicates reuse of a seed declaration.
- `interface-rejections.jsonl` lists candidates that failed the repository’s correspondence check against Lean. The generator records individual cases involving axioms, quotient primitives, unsafe or partial declarations, unsupported expressions and missing dependencies.
- `lib/` holds compiled files organized by the official defining module. The generator runs `omegaAudit --exact-roots` on the selected foundation modules. It checks the module closure, ownership of public declarations and computational correspondence, inspects each declaration’s axioms and replays declarations in an empty kernel.
- A full build also compiles downstream OmegaMath and OmegaMathlib sources into the same `lib/`, tests a plain `import OmegaMath` and audits the actual import closure. The foundation and downstream audit results appear in `audit.txt` and `omegamath-audit.txt`, respectively. The full list of gaps appears in `init-gaps.tsv` in the same directory.

Use the isolated artifact for kernel type checking, proofs and definitional reduction. The generator copies field order, parent structures and projection metadata for ported structures and registers existing type class instances. An ordinary import supports product construction with `{ fst := a, snd := b }` and field updates with `{ p with snd := b }`. Declaration coverage counts kernel interfaces. Native executables, syntax extensions and the full behavior of instance search still need separate verification.

### Reuse a scoped Lean consumer view

In a clean checkout, the existing `build` command can stage a default-seed
product for one ordered list of explicit roots. Use the pinned
`trureturing-compiler-publication` from lean-build-cache.

```sh
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- \
  build .lake/init-port Init.Prelude --cache-publisher "$PUBLISHER" \
  --stage-generated .lake/init-port-bundle
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- \
  restore-generated .lake/restored-port Init.Prelude --publisher "$PUBLISHER" \
  --bundle .lake/init-port-bundle --trusted-receipt-sha256 "$RECEIPT_SHA256"
```

The writer prints the receipt digest after validation. Obtain that digest from
the approved producer's independent publication record. Prepare the current
strict `OmegaInit` seed as in the first example before restoring. Specify the
same root order, exclusions and isolated-only setting. The reader recomputes
the key from the registered source inputs, options, Lean and actual seed bytes. It verifies
the exact library and the requested Hosted projection, recreates relative links to the
isolated library, and runs the existing consumers before publication.
Use `--producer-source` with the full commit from the same authorized
publication record when reusing an exact product across revisions.
The restored view contains the Lean interfaces and the inventory needed to
consume them. The `--native-replay` mode selects a separate compiler ABI
and input key. It retains the native objects and runs the real link and
execution consumer before publishing the view. Use the full Build and
Report operations for fresh reports.

## Native runtime interfaces

### Tasks, dynamic values and promises

When the module closure includes `Init.Core`, the generator provides `native/task.o` for `Omega.Task.spawn`, `map`, `bind` and task priorities. It converts strict natural number priorities to the pinned scheduler’s parameters. Both synchronous and asynchronous mapping preserve task dependencies.

Strict clients using `IO.getTaskState`, `hasFinished`, `wait`, `waitAny`, `waitAny'`, `cancel` or `checkCanceled` can link `native/task_io.o`. This object also provides `BaseIO.asTask`, `mapTask`, `bindTask`, `chainTask` and `mapTasks`. The native scheduler executes submitted effects even after the last user handle is released. The same five scheduling operations support `EIO` and `IO`, preserving both successful values and the original exceptions.

In `OmegaInit.Dynamic`, `Dynamic.mk` passes a type name and value to the pinned runtime. The operation `Dynamic.typeName` retrieves the name, and `Dynamic.get?` returns the original value when the names match. Names cross the strict and native library boundary through conversion of their string representations. The kernel obtains the carrier from a private pointed type. The public read and write interfaces remain opaque. The type name registration function `TypeName.mk` and the three private runtime implementations retain the official `unsafe` annotation. [Interface and replay](DynamicValue.lean) · [Pinned source](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Dynamic.lean)

If the selected module closure includes `Init.System.Promise`, the generator provides native implementations for the ported `Omega.IO.Promise.new`, `resolve`, `isResolved`, `result?` and `resultD`. Compile the client to C, then use `leanc` to link `native/promise.o` and `native/promise-result-d.o` from the output directory. The callback in the second object is compiled from the pinned official Lean definition. An ordinary client can obtain the result task before resolution. After resolution, field projection, pattern matching and raw kernel projection all return the first resolved value. When the last unresolved handle is released, `result?` returns `none` and `resultD` returns the supplied default.

The branch parameters of `IO.Promise.rec`, `recOn` and `casesOn` depend on the private `IO.PromisePointed`. On both the pinned official and strict backends, calling these eliminators in a definition requires `import all`. For each backend, the inventory tool checks the kernel diagnostic under an ordinary import, the full official type under `import all` and an actual call. It marks successful entries with `importAllOriginalTypeChecked` in the inventory and gap table. The `originalTypesChecked` count covers ordinary imports. The separate `importAllOriginalTypesChecked` count covers full types that require `import all` on both backends. The completeness check verifies both groups individually and reruns clients of the three eliminators against the artifact under review. [Client and kernel checks](PromiseAccess.lean)

### Files, sharing and mutable state

The object `native/path_io.o` supports reading environment variables and the current executable path, getting and changing the working directory, normalizing paths, creating and removing directories and temporary directories, deleting and renaming files, creating hard links and listing directory contents. File handles use the pinned allocator and locks. Text lines and arbitrary binary data use the strict library’s `String` and `ByteArray`, respectively. Paths and environment variables pass through UTF-8 byte conversion. The generator derives the `IO.Error` decoder from both libraries’ constructors, field types and runtime layouts. It preserves the file name, system error code, description and world state. Tests use multibyte paths in a temporary directory to compare exceptions against the official runtime.

The logical representation of `ShareCommon.State.mk` uses a private handle indexed by factory and universe level. Its native implementation calls the pinned `ShareCommon.mkStateImpl`. The constructor `StateFactory.mk` accepts custom map and set callbacks. The native implementation adapts six callbacks, the initial capacity and hash results. The native representation of the strict library’s `UInt64` erases to Lean’s `Nat`. The adapter converts the entire 64-bit result with `lean_uint64_to_nat`. When building `Init.ShareCommon`, ordinary clients check capacity 1024, the representation of small hashes, and sharing of Boolean lists with both official factories and a custom factory using a function as a map.

The strict library constructs `ST.Prim.mkRef` with a private noncomputable handle and retains the public `ST.RefPointed` wrapper. When building `Init.System.ST`, `native/reference.o` provides native allocation, identity comparison, writes and swaps. The logical constant for swap stays opaque. The native implementation calls the pinned `lean_st_ref_swap` to obtain the previous value. The pinned native implementation of `Void.mk` creates the world. The strict versions of `runST` and `runEST` preserve their respective return types.

Ordinary compilation and independent IR clients check state binding, type class dispatch, exception precedence in finalizers and elimination of both constructors of `EST.Out`. Ordinary clients also check the identities of two references, that a swap returns the old value, that a swap after a write retrieves the new value, and that the world state passes through. To use `Omega.StateRefT'.set`, link `native/state_ref.o` and `native/reference.o`.

The strict library can obtain a concrete world and reference address using `Void.mk ()` and `ST.Prim.mkRef ()`. For reference reads, takes, modifications that return a value, the corresponding state instances, `Lean.Order.EST.bot` and `Lean.Order.ST.bot'`, the inventory tool checks whether the full strict type yields `(α : Type) → Omega.Nonempty α → α`. The proof allows any implementations of `Void.mk` and `ST.Prim.mkRef` at their original official types. Using the strict public constructors, the kernel checks that the resulting selector has the translated type of the official choice axiom for universe zero, `Classical.choice.{1}`. Each reduction and its constructor dependencies replay in an empty kernel. The completeness report gives the target in `strictImpliesAxiom` and the witness in `strictSelectionWitness`. [Strict selector](../../../strict/OmegaChecks/InitPort/StrictReferenceChoice.lean) · [Reduction check](ReferenceChoiceCheck.lean)

### Addresses, reference counts and effects

A pointwise proof checks the return value of `Omega.withPtrAddrUnsafe`. The official implementation passes the object’s machine address to callback `k`. The argument `h` proves that any two addresses give the same result. The ported `Omega.withPtrAddrUnsafe` preserves the official `unsafe` annotation and computational body. The checker reads the official `@[implemented_by]` registration, both signatures and the actual computational bodies. It uses `h` to prove that the result for every machine address equals the result of `Omega.withPtrAddr`. [Return value check](Address.lean) · [Official pointer callback](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Util.lean#L102)

The operations `ptrAddrUnsafe`, `ptrEq` and `ptrEqList` can distinguish two lists with equal contents. For two separately allocated `NonScalar` objects whose only field holds the same natural number, `ShareCommon.Object.ptrEq` and `ShareCommon.Object.ptrHash` can also give distinct results. Reproduce these observations on the pinned Lean runtime with `lake env lean --run src/OmegaChecks/InitPort/PointerObservations.lean`. For any pure function of the original type, substitution of equals in Lean requires equal results within each pair.

The results of `ShareCommon.Object.eq` and `hash` agree across objects with the same large natural number payload or single-level lists containing only scalars. An outer list stores the addresses of its sublists. Two equal but independently allocated sublists can give different comparison and hash results. Requiring a pure boxing function to preserve those native observations leads to a contradiction by substitution of equals. Each inventory run repeats these observations with the current toolchain. The `unsafePackedObservation` field records readings for nested lists boxed with `unsafeCast`. Both interfaces retain their official `unsafe opaque` types, borrowed arguments and default bodies. Native calls use the pinned comparison and hashing functions. Pure boxing remains an assumption of the conditional proof. A gap gets a `runtimeConflictWitness` only if the runtime actually returns different values and the source contains a kernel proof of contradiction for that original type. [Kernel proof](../InitInventory/PointerObservations.lean) · [Runtime examples](PointerObservations.lean)

The strict version of `Omega.isExclusiveUnsafe` retains the official `unsafe opaque` declaration, kernel default and borrowed argument. The kernel rejects a call from a regular Lean declaration. The native implementation reads the reference count of a heap object, so the caller must pass a valid heap object. The inventory tool checks the declarations and native signatures on both sides and records the conditional contradiction that follows if a pure function must distinguish equal inputs.

The tool compiles and runs a native probe comparing a dynamically created singleton array with an equal constant array. It tests arrays containing 0 and arrays containing 1. It records a conflict with substitution of equals for pure functions only when the dynamic array is exclusive and the constant array is shared in both pairs. Run `lake exe omegaPointerObservations --exclusivity` to verify the observations. [Runtime observations and kernel proof](../InitInventory/PointerObservations.lean)

The strict library preserves the official types and `unsafe` annotations of `unsafeBaseIO`, `unsafeEIO` and `unsafeIO`. The function `unsafeBaseIO` obtains the initial real-world state from the region-indexed package used by `Void.mk`. The other two use the official wrapper bodies. The kernel replays the three declarations individually in dependency order. The official and strict native programs perform the same reads before and after a write and check the payloads of both exceptional results. The inventory tool records a conditional theorem about substitution of equals when a pure function receives the same action. [Observations and kernel proof](../InitInventory/EffectObservations.lean)

The loop in `Omega.Array.anyMUnsafe` follows the official machine-word index loop. The natural number length of the interval bounds recursion. Each step still compares machine words. The endpoints must coincide when the interval is exhausted, and all reads stay within the original array. Both properties hold even for an array of length `USize.size`. For example, when searching an entire array of `USize.size` elements from zero, the converted endpoint is zero and the loop immediately returns `false`. The checker compares the official entry point and each recursive branch against proofs for all inputs. [Loop and proofs](ArrayWord.lean) · [Official array loop](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Array/Basic.lean#L936)

## Read the coverage inventory and gap table

The public inventory identifies each declaration by its official defining module and name. A generated name that appears in several modules has a separate record in each. In `init-inventory.json`, `summary` counts module and name pairs, while `uniqueNames` counts distinct names. After the report runs, `summary.coverage` divides the `publicNonAxioms` total into three groups.

- `callableAtOriginalType` counts declarations callable at their original type under the official import conditions. This includes types both kernels have verified to be definitionally equal.
- `certifiedExceptions` counts exceptions documented in the source with verified evidence.
- `unresolved` counts the remaining declarations.

A public declaration counts toward `officialSignatures` if it has a body (including an `opaque` body) and an official native signature. The `unsafe` and `partial` flags do not affect this count. For each such declaration, `strictNativeSignature` records whether the corresponding module in the strict library contains the matching declaration and its LCNF signature. The completeness check separately compares the `unsafe` and `partial` flags of each matched declaration with the official flags. The fields `nativeByModule` and `summary.native` report the counts of official signatures, matched declarations and strict signatures by module and across the library. Compiled clients verify runtime behavior. A full build also compiles independently importable OmegaMath and OmegaMathlib source files and audits their transitive dependencies.

The gap table’s `firstDependencyPath` and `reason` describe the actual obstacle encountered during the port. Only rows with a nonempty `impliesAxiom` have a kernel proof that the official interface implies the listed axiom. The fields `logicalConsequence` and `logicalConsequenceWitness` give other verified consequences and proofs in the official environment. For an arbitrary string matching predicate, existence of a longest forward match and existence of a longest backward match each imply excluded middle. The report checks each strict witness’s input against the translation of the full official type, then replays the proof closure in an empty kernel. The two rows record the conclusions and strict witnesses in `strictLogicalConsequence` and `strictLogicalConsequenceWitness`. A nonempty `requiredBehavior` gives an additional behavioral assumption for the logical consequence. For the two `Init.While` loop entries, `reductionRequiredBehavior` records the fixed-point assumption for `reductionWitness`. Their `requiredBehavior` describes the separate identity-monad test.

For the `isSome` and `isNone` indexing rules on lists and arrays derived from natural number ranges, `strictEquivalenceWitness` proves both directions between the original theorem and a natural number comparison condition. The condition equates the proposition that a Boolean test succeeds with the arithmetic proposition itself. For example, for any `a b`, it requires `(decide (a ≤ b) = true) = (a ≤ b)`. For a range open at both ends, the failed lookup case only needs the comparison for a positive right operand. The report replays the full equivalence proofs with the strict range implementation in an empty kernel. [Range indexing equivalences](../InitInventory/RangeIndex.lean)

The field `equationOperand` records the operation called directly on the left side of the official equation. Lean checks the full type of `operandReductionWitness` with the universe parameters at that call. A general implementation of the operation yields `operandImpliesAxiom`. For `congr_simp` theorems about choice functions and recursion operators, the checker also specializes the entire official equation with the same predicate or recursion step on both sides. It checks the arguments and extracts a function of the full `Classical.choice` type from each side. Portability of the equation itself depends on separate evidence.

### Definition dependencies and reduction

The file `init-public-reductions.tsv` gives a shortest dependency path through definition bodies from each ported declaration to an encapsulated implementation in the strict library. The field `officialReductionMechanism` records the mechanism in the pinned Lean version, including public definition bodies, built-in natural number operations, inductive types, constructors and recursors. The inventory JSON stores both the path in `publicReductionBoundary` and the mechanism.

The strict library preserves the root name `Nat.gcd` recognized by Lean’s kernel. Under an ordinary import, the greatest common divisor used by `Nat.Coprime` reduces directly on concrete natural numbers, even for inputs wider than 64 bits. The official environment uses recursor computation rules for `And.rec` and `Iff.rec`. Whether reduction reaches the end of the dependency path depends on the specific input.

For example, after an ordinary import of `OmegaInit.Data.Nat.Div.Basic`, use `Omega.Nat.div_zero` to prove an equation with divisor zero. For concrete natural numbers, division and remainder both reduce directly using kernel built-ins. To unfold the strict definitions on symbolic arguments, use `import all OmegaInit.Prelude` and set `attribute [local semireducible] Omega.Nat.div Omega.Nat.ble Omega.Nat.sub Omega.Nat.pred` in the section containing the proof.

## Check completeness

To run the inventory directly, run `lake build +OmegaChecks.InitInventory` followed by `lake env lean --run src/OmegaChecks/InitInventory.lean <lib> <inventory.json>`. The completeness check below prepares the required modules automatically.

The check rereads every public official definition site from the installed pinned Lean toolchain and the candidate artifact. Exit code 0 means each non-axiom site passed the interface audit or has evidence recorded in the source of an axiom reduction or a runtime conflict with substitution of equals for pure functions. If any sites remain unresolved, the command writes the current inventory and gap count and exits with code 1.

```sh
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- report .lake/init-port-all --require-complete
```

### Axiom reductions and witnesses

The registry `OmegaChecks.InitBoundaries.reductions` in `src/OmegaChecks/InitInventory/Reductions.lean` lists each official defining module, declaration, target axiom and witness. Lean checks the declaration type stored in the specified module. It verifies that the witness converts any implementation of that type into an implementation of the target axiom at its exact type. It then replays the witness and its transitive dependencies in an empty kernel. Accepted conclusions include choice for arbitrary types, propositional extensionality and a contradiction derived from unconditionally producing an element of any type.

Some compiler axioms have constructively inhabited types. For example, any existing type can implement `lcAny : Type`. Other interfaces have stronger consequences.

- Applying `Classical.propComplete` separately to two equivalent propositions gives propositional equality in both cases, when both are true and when both are false.
- Apply `WellFounded.extrinsicFix` to the unit type with its element related to itself. If the recursive branch calls itself directly, the original interface has to return `α` given `Nonempty α`.
- Given an implementation of the original type of `unsafeCast` usable in a safe proof, one can map the element of the unit type into any type and obtain `sorryAx`. The official declaration is marked `unsafe`, so the kernel rejects passing it to this witness. That declaration and three ST interfaces with the same constraint still require checks of implementations at their original safety level.

The report’s `reductionWitness` points to the relevant Lean declaration. The gap details retain the original proof’s axiom closure, unsupported primitives and compiler constraints. The completeness check accepts gaps only with witnesses.

The reductions to choice for `Lean.Loop.forIn` and `Lean.instForInLoopUnitOfMonad` use the official fixed-point equation. The test loop continues at each step and negates a Boolean flag on successful results. For any nonempty exception type there is a fixed point that always returns an exception, so the official equation applies. A successful result would require the flag to equal its own negation. The loop result must therefore carry an element of the exception type. In an empty kernel, `WhileChoice` verifies the reduction from an implementation satisfying this equation to `Classical.choice`.

The field `formationArgument` marks an argument requiring a proof in the original statement. The left side of the equation in `Quot.liftIndepPr1` projects from `Quot.lift`. The inventory tool specializes the official interface to a constant unit type, reads the type of the argument occupied by `Quot.indepCoherent` from the partial application and replays the corresponding witness in an empty kernel. Supplying that argument uniformly implies `Quot.sound`. Given the required coherence proof, quotient induction proves the first projection equation itself.

In `Init.WFExtrinsicFix`, applying the relevant equation requires a proof of well-foundedness or accessibility. In equations marked with `formationArgument`, the left side does not use this proof. For the inverse image equation, the checker also verifies this property on the right after choosing the identity map and the same recursion step. Abstracting the remaining arguments on the relevant side according to the pinned original type yields a closed function definitionally equal to the full `extrinsicFix` or `partialExtrinsicFix` without a termination hypothesis. Applying the axiom-free reduction of the corresponding arity to this function gives the full type of `Classical.choice`. [Equation sides and reductions](../InitInventory/ChoiceOperands.lean)

The `transportPathType` field records the path type required by `Eq.ndrec` in the coherence hypotheses of four quotient recursors. Take the unit type as the fiber and the quotient class of the first representative as the given quotient point. The paths for `Quot.rec` and `Quot.recOn` must supply `Quot.sound` for arbitrary relations. The paths for `Quotient.rec` and `Quotient.recOn` concern only equivalence relations and have type `Quotient.sound`. These last two interfaces remain on the list of unported declarations.

Once all public definition sites are accounted for, the completeness check also rechecks the public axiom records for each module, replays the entire strict Init library in an empty kernel and uses `omegaAudit` to verify official names, defining modules, types and computational interfaces.

The `abstractedDependency` field in the gap table identifies an official object universally quantified in the reduction. For example, take any function of the same type as `Option.choice`. If the option it returns for every nonempty type satisfies `toList.length = 1`, one can extract an element and construct `Classical.choice`. Lean extracts the choice function from the official declaration’s type and checks the remaining proposition, the target axiom and all arguments of the witness.

### Dependencies of the original type

Official Lean defines partial orders and complete lattices for both forward and reverse implication, giving four instances. Any port that preserves the computational behavior of the relevant `rel` field can apply antisymmetry to both directions of `p ↔ q` to obtain `p = q`. The checker projects the actual comparison relation from each pinned instance, checks the hypotheses and conclusions of all four reductions and replays the witnesses in an empty kernel. The `requiredBehavior` field in the gap table records this computational hypothesis. [Reduction witnesses](../InitInventory/Order.lean) · [Type checks](../InitInventory/Reductions.lean)

The field `originalTypeOrderDependencies` identifies public theorems whose original types directly use the partial order instance for forward or reverse implication. The checker removes the instance from the official environment and confirms that checking the original type reports exactly that missing constant. For any candidate partial order that accepts the pinned instance’s comparisons between arbitrary propositions, antisymmetry implies `propext`. The reduction replays in an empty kernel with the strict library. Both public kernels still check the full theorem statement after projecting out the comparison relation. The instance required by the original type is a proven exception. [Implementation](ImplicationOrderCheck.lean)

The original statement of `Lean.Grind.leftInv_eq` calls a left inverse on the image of an injection. The full operator must also return values outside the image. For any nonempty `α`, take the injection `α → Option (PLift α)` and call the left inverse on `none` to obtain choice. The negative branch of `WeaklyLawfulMonadAttach.bind_attach_of_nonempty` directly uses `Classical.ofNonempty`. Six iterator and range unfolding equations call binary or ternary fixed-point operators without termination hypotheses. For each equation, the checker removes the operator from the pinned public environment, verifies the kernel’s missing-constant diagnostic and replays the proof from the operator’s full type to choice in the strict artifact. [Modules, declarations and required operators](ChoiceTypeDependencyCheck.lean)

On the right sides of `toQ_add`, `toQ_smul` and `toQ_zero` for the integer module envelope, the operations come from `ofNatModule`. Abstracting the carrier and instance arguments at that point according to the original official type recovers the full integer module instance. Take the natural numbers as the carrier. In the model of the quotient using representatives, additive cancellation would require `(1, 1) = (0, 0)`. Taking the first projection yields a contradiction. The strict library’s equalities of representatives remain usable independently. The field `originalTypeEnvelopeInstance` records the restriction on the original type. [Instance use and counterexample](EnvelopeInstanceCheck.lean)

The official type of `Classical.epsilon_singleton` uses `Classical.epsilon`. The right side of the closed-interval iterator equation `Std.Rxc.Iterator.instIteratorLoop.loop.eq_1` uses `WellFounded.extrinsicFix₃`. Removing each operator from the public kernel makes type checking of the corresponding statement report that missing constant. An implementation of the full polymorphic type of either operator yields `Classical.choice`. Both reductions replay in an empty kernel on the strict backend. The inventory marks both original-type gaps with `originalTypeChoiceDependency` and retains the existing strict specializations. [Implementation](ChoiceTypeDependencyCheck.lean)

### Public interfaces and import requirements

The original statements of `List.findFinIdx?_eq_pmap_findIdx?` and `Array.findFinIdx?_eq_pmap_findIdx?` use `propext` in the index bound proof for `Fin`. Replace this proof with the bound obtained from the index already found. The resulting full proposition is definitionally equal to the original statement in the official public kernel and to the exported theorem type in the strict public kernel. Under ordinary imports on both sides the theorem proves the same full proposition. Both reject a modified conclusion that always returns `none`. The strict kernel replays both theorems from an empty environment. The inventory records these ported full propositions separately under `finBoundProofReplacementChecked`. [Checks on both backends](FinBoundCheck.lean)

In `Init.Internal.Order.Basic`, `Lemmas` and `MonadTail`, propositions verified under `pointwiseOrderTypeChecked` cover monotonicity for lists, arrays and options, chains of functions, pointwise infima and monotonicity of three runners. The official type projects the comparison relation from a partial order instance for functions, ReaderT or a state transformer. The strict type uses the corresponding pointwise comparison directly. Under ordinary imports, the checker verifies convertibility of both full types in the kernel, compiles the same explicit proposition on each side and replays the strict theorem in an empty kernel. Reversing the arguments of the relation causes a type mismatch for the corresponding theorem. [Implementation](PointwiseOrderCheck.lean)

The marker `finiteConsumerTypeChecked` means that the full declaration type uses a terminating collection or indexing operation at a particular call site with a finite iterator. The checker derives the required finiteness instance from the original official type, checks definitional equality of the entire type in both public kernels and compiles explicit clients on each side that import only the original declaration’s module. Changing the result to `False` must produce a type mismatch at the corresponding declaration on both sides. The strict kernel replays the constructive content. For elimination rules without an official executable entry point, a logical client checks the rule. General operations on infinite iterators still undergo individual checks at their own types. [Finite iterator clients](PublicConsumerCheck.lean)

The marker `publicProjectionTypeChecked` identifies interfaces whose full propositions are definitionally equal to the corresponding theorem in both public kernels after projecting the implication order relation or semiring envelope, or reducing a zeroth power. Both sides compile the explicit proposition under ordinary imports and check that the wrong conclusion is rejected. The implication order theorems retain the proof of the original statement’s dependency on an instance dictionary. Each definition site counts once in the total of callable propositions. [Public projection checks](PublicConsumerCheck.lean)

The marker `moduleBodyStrictImport` identifies theorems whose official clients need `import all` to unfold slice or module envelope definitions for type conversion. The value describes the strict client’s requirements.

- `ordinary` requires only the defining module.
- `with-collect` also requires an ordinary import of `OmegaInit.Data.Iterators.Consumers.Collect`.
- `all` requires `import all`.

For each of the nine range forms for lists and arrays, the checker verifies the actual extraction result using the public slice-content theorems on both backends. It compiles positive and negative clients for each defining module, checks the actual rejection when definitions are hidden and replays the theorems in an empty strict kernel. These gaps remain open for acceptance criteria requiring ordinary imports on both sides. [Import scope checks](ScopedConsumerCheck.lean)

### Range size and double negation elimination

Either `Std.Rxc.size_pos_iff_le` or `Std.Rxo.size_pos_iff_lt` at its official original type implies double negation elimination for any proposition and hence excluded middle. Set both range endpoints to `Unit.unit`, define their comparison as the proposition `p` to prove, and set the size to 1. Given `¬¬p`, failure of the comparison yields a contradiction, which proves the class law requiring size zero if the comparison fails. Apply the official interface to the positive size to obtain `p`. The inventory generator replays both reductions and the proof from double negation elimination to excluded middle in an empty kernel. [Lean reductions](../InitInventory/Logic.lean) · [Official range interface](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Range/Polymorphic/Basic.lean#L78)

The same check replays the two-world Kripke countermodel `TwoWorlds.countermodel`. An atom holds only in the successor world. The root forces its double negation but forces neither the atom nor its negation. This rules out double negation elimination and excluded middle in intuitionistic propositional logic. Sato and Garrigue give a countermodel to excluded middle for their dependent type calculus CCω in §4.2.2. Their extension to inductive types in §5 covers lists. Using this result to establish non-derivability in the axiom-free Lean 4.35 kernel still requires a proof that the model supports the kernel’s general inductive families, elimination rules and definitional equality. Both range interfaces therefore remain unresolved. [Kripke semantics and soundness](https://plato.stanford.edu/entries/logic-intuitionistic/#KripBethSemaForIntuLogi) · [Sato and Garrigue’s model](https://doi.org/10.1017/S0960129523000087)

The official interface of `Classical.not_and_iff_not_or_not` is equivalent to weak excluded middle, `∀ p, ¬p ∨ ¬¬p`. In a branching Kripke model with three worlds, one leaf forces `p` and the other forces `¬p`. The root therefore fails to force weak excluded middle. An empty kernel replays both directions of the equivalence and checks the model’s accessibility relation, reflexivity, transitivity, monotonicity of the atomic valuation and counterexample at the root. This counterexample applies to intuitionistic propositional logic. Non-derivability in the full Lean kernel remains unresolved.

The declarations `Classical.decide_not`, `Classical.ite_not` and `Classical.dite_not` all take `Decidable (¬p)`. The right side of each equation uses `Classical.decidable_of_decidable_not` to obtain `Decidable p`. Abstracting this conversion function out of the official types yields axiom-free proofs of all three equations. Implementing the conversion for every proposition implies excluded middle.
