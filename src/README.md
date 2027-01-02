# OmegaMath architecture and verification

**English** | [简体中文](README.zh-CN.md)

[Back to OmegaMath](../README.md)

The root package needs only the pinned Lean toolchain to run `lake build` or to support downstream imports of `OmegaMath`. The `packages` array in the Lake lockfile is empty. The modules in `src/OmegaInit` re-export names from Lean’s official Init library, so the released `Omega.Nat` is Lean’s `Nat`. The library in `src/OmegaMathlib` implements the required computations and theorems in pure Lean. The six volumes of project mathematics live in `src/OmegaMath`.

[Root package](../lakefile.toml) · [Lockfile](../lake-manifest.json) · [Natural numbers](OmegaInit/Prelude.lean)

CI pins Mathlib in a separate Lake workspace, `checks/mathlib`. Six reference modules in its `OmegaMathlib` namespace re-export the corresponding Mathlib declarations so CI can check the same project sources against them. The strict backend compiles its own foundations from `strict/OmegaInit` and `strict/OmegaMathlib`, replays selected proofs in an empty kernel and checks their transitive axiom dependencies. See `src/OmegaChecks` for the verifiers and examples that use both libraries.

[Mathlib workspace](../checks/mathlib/lakefile.toml) · [Strict build](../tools/audit/src/lake.rs)

## Choose a backend

Import `OmegaMathlib` from the root package to use the ported interfaces. The following example uses a natural number multiplication theorem directly from `OmegaMath`. CI checks shared code against both the Mathlib reference interfaces and the strict foundations.

```lean
prelude
import OmegaMath.Data.Nat

example (a k : Omega.Nat) : Omega.Eq ((a.mul k).mul (a.mul k)) ((a.mul a).mul (k.mul k)) :=
  Omega.Nat.square_mul a k
```

In trureturing, put proofs that depend directly or indirectly on Mathlib in `D5.*` modules. For example, D5 can pass an `Omega.Nat` directly to Mathlib’s factorial function. To restrict a module to the official backend, import `OmegaBuild.Commands` and write `compile_only_with_mathlib` once, after all imports and before any mathematical declarations.

```lean
import OmegaBuild.Commands
import OmegaMath.Data.Nat
import Mathlib.Data.Nat.Factorial.Basic

compile_only_with_mathlib

example (n : Omega.Nat) : Nat := Nat.factorial n
```

The compiler records the marker. The verifier follows the import graph and restricts the marked D5 module and all its dependents to the official backend. Shared dependencies and independent branches can still build on both backends. Removing the last marker restores strict checks for the applicable sources.

To check one consumer, run `mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend both <consumer-module>` from the repository root. Supply the name of a module in this repository. The result lists modules that build only on the official backend and traces their imports to the explicit marker. CI uses the same rule to select strict targets. [Backend planning tests](../tools/audit/src/tests.rs)

[RationalSpinorPairObstruction](OmegaMath/Matrix/LagrangeSchur/RationalSpinorPairObstruction.lean) uses `Phi` to construct two points in `PythSpinor`. Their kernel values K measured from the identity are `128/129` and `32/33`. The six-coordinate action rules out any pair of left and right factors that both fixes the identity and maps the source to the target under the signed `Equivalent` relation. Run `lake test -- OmegaChecks.Portable.RationalSpinorPairObstruction` to check this consumer on its own. CI uses the full set of targets selected by the change for final verification.

## The six volumes and their modules

| Volume | Topics | Entry points for definitions and theorems |
| --- | --- | --- |
| I | Logic, natural numbers, integers and exact ratios | `OmegaInit`, `OmegaMath.Data.{Nat,Ratio,Int,IntRatio}` |
| II | Projective coordinates, the signed rational unit circle, Cayley parameters and composition of rotations | `OmegaMath.Projective`, `OmegaMath.Projective.Circle` |
| III | Integer quaternions, the projective ternion heap, PythSpinor and three-dimensional Cayley rotations | `OmegaMath.Algebra.Quaternion`, `OmegaMath.Ternion.Heap`, `OmegaMath.Geometry.Cayley3D` |
| IV | Second-order and finite-order jets, simplicial coboundaries and exactness | `OmegaMath.Calculus.{Jet2,DFiniteJet}`, `OmegaMath.Topology.SimplicialCoboundary` |
| V | Quadratic extensions, Lagrange–Gram and Schur identities, Bargmann determinants, Haar moments and Chebyshev–Hecke operators | `OmegaMath.Algebra.QuadraticExt`, `OmegaMath.Matrix.LagrangeSchur`, `OmegaMath.Geometry.BargmannGram`, `OmegaMath.Harmonic.{ChebyshevHecke,PiFreeHaar}` |
| VI | The Euclidean algorithm, continued fractions, depth budgets, integer matrices, Hurwitz splitting and FRACTRAN | `OmegaMath.Arithmetic.{Euclidean,ContinuedFraction,DepthBudget}`, `OmegaMath.Matrix.Mat2`, `OmegaMath.Matrix.Mat2.Hurwitz`, `OmegaMath.Computability.{Fractran,QuaternionFractran}` |

The tree lists source files by module name. For `OmegaMath` it is complete, and for `OmegaInit` it shows selected files. A node with children can itself be a module, as in `OmegaMath.Projective` and `OmegaMath.Algebra.QuadraticExt.Polynomial`. Commas separate sibling modules.

An asterisk marks a module that builds only on the official backend. Such a module contains the command `compile_only_with_mathlib` or imports a module that does. These modules use Lean’s own `Init` and `Std` but no module of Mathlib. The strict zero-axiom build leaves them out, and you import them by name. All other modules are strict.

```text
OmegaInit
├── Prelude, Core
└── Data
    ├── Nat
    │   └── Basic, Lemmas
    └── Int
        └── Basic, Lemmas, Order
OmegaMath
├── Algebra
│   ├── AffineCeilingAndExtensions, AffineReciprocal
│   ├── BigOperators
│   │   ├── BinomialSquareSum, CommGroup, Convolution, ListMember, ListSum, NewtonErrorBounds
│   │   ├── PowerGapFactorization
│   │   └── Range, RangeBilinear, RangeProduct, RangeRing
│   ├── CausalPosetAlgebra, CayleyMomentLowWeights, CayleyMomentWeights, ClockZetaSpectrum
│   ├── ClosedWord
│   │   ├── Absorption, AxiomFree, Axis, Basic, BipartiteProjection, Clock, ClockCount, ClockOrbit, ClockPair
│   │   ├── Code, Complement, Coordinates, Difference, Factorization
│   │   ├── Feedback
│   │   │   └── Blocks, Depth, Gates, Pairs, Reconstruction, Symmetry, Tables, Vertices
│   │   ├── ProjectionQuotient, ResetAlgebra
│   │   └── StabilizerSubadditivity, Static, Symplectic, TetrahedralFrame
│   ├── CubicReport
│   ├── DeMorgan
│   │   └── FixedSets, Propositional, Shape
│   ├── Determinant
│   │   ├── Adjugate, AdjugateTrace, Basic, Cauchy, CayleyHamilton, CharacteristicPolynomial
│   │   ├── CharacteristicSmall
│   │   ├── Derivative, Domain, Eigenvector, Elimination, Homomorphism, Identity, Kernel
│   │   ├── Perturbation, PrincipalMinor, Product, Related, Residual, Similarity, SmallSizes
│   │   └── Transpose, UnitRows
│   ├── Field
│   │   └── Basic
│   ├── FiniteDifferences, FiniteOrder, FiniteRatioDenominatorClear
│   ├── Group
│   │   └── Basic, Commutative, Constructions, Count, Operations, Relational, Signed
│   ├── Heap
│   │   └── Basic, CoarseGraining, Discrepancy, FourElements, Instances, Reflection, TwoPointForm
│   ├── IntCast, IntegersClosed
│   ├── Jet2
│   │   └── Instances
│   ├── Matrix
│   │   ├── Annihilator, Diagonal, Interpolation, LinearQuotient, OrthogonalColumns
│   │   ├── OrthogonalResolution, Polynomial, PrincipalSubmatrix, Symmetric, TraceOfPolynomial
│   │   └── WeightedProduct
│   ├── Monoid
│   │   └── Basic, ExactOrder
│   ├── NaturalSignedBinomial, NaturalSignedBinomialMoments
│   ├── Octonion
│   │   └── CayleyDickson, TwoGenerated
│   ├── OrderedRing
│   │   ├── Basic, Certificate, Field, Instances, IntCast, IntegerGram, QuadraticDiscriminant
│   │   └── RatioCone, ThreeReadings, TransportedRatio, TransportedReadings
│   ├── QuadraticExt
│   │   ├── Basic, CayleyCharTwo, CayleyMap, Discriminant, Fibonacci, FieldCriterion, FieldInstances
│   │   ├── FiniteOrder, FiniteOrderExamples, IntegralTrace, Operations, OrderClassification
│   │   ├── Polynomial
│   │   │   └── Combination, Monomials
│   │   └── QuadraticField, Ring, SpecialValues, Spinor, Units
│   ├── Quaternion
│   │   ├── HopfKernel, HurwitzScaledNormalization
│   │   ├── OverRing
│   │   │   └── Step
│   │   ├── Polynomial, RationalKernel, RationalReadings, RationalTransport, ScaledHopfCovariance
│   │   └── Shell, Weighted, WeightedBridge
│   ├── RatioFeatureKernel, ReciprocalPowerMoments, ReciprocalPowerNonzero
│   ├── Ring
│   │   ├── AxisAffine
│   │   │   ├── Basic, ClosedWord, Commute, Count, Entailment, Flats, KeptAxes, Maximal, Regular
│   │   │   └── Through, Witnesses, WordCount, WordEntailment
│   │   └── Basic, Comaximal, Division, Idempotent, TorsionFree
│   ├── RootLists
│   ├── Semiring
│   │   ├── Basic, ChainRule, DividedPower, Examples, Hasse, Jet, Jet2, OrderTwo
│   │   ├── Polynomial
│   │   │   ├── Degree, Derivative, Division, GreatestCommonDivisor, LinearFactors, LinearForm, Map
│   │   │   ├── MapProduct
│   │   │   ├── Multiplicity, Ring, RootCounting, RootFactorization, Semiring
│   │   │   ├── SeparableDecomposition
│   │   │   └── SeparablePart
│   │   └── TaylorQuotient
│   ├── SignedPascal
│   ├── SmallField
│   │   └── F2, F4, F4Bits, Field, SeparablePart
│   └── ThreeTraces
├── Arithmetic
│   ├── CompactFloor
│   ├── ContinuedFraction
│   │   └── Convergent, Convergents, Expansion, MatrixProduct, Pell, Tangent
│   ├── CubicAmbiguity, DepthBudget, DoubleRootBudget
│   ├── Euclidean
│   │   ├── ChineseRemainder, ClockReadout, Coprime, Division, EuclidLemma, GCD, JointClockReadout
│   │   ├── Lcm, NonsquareObstruction, Prime, RationalSquare, Reduced, ResidueCode, ResidueRing
│   │   ├── ResidueWindow
│   │   └── SquareGap, SquareObstruction
│   ├── EventuallyPeriodic
│   ├── Factorization
│   │   ├── FiveChannelsTotient, Permutation, PrimeDivisors, ProductFormula, RationalValuation
│   │   └── SignedLedger, Totient, Unique, Valuation
│   ├── Fibonacci
│   │   └── AlternatingSum
│   ├── FiveChannels, IntCongruence, LimbExpansion, LinearCertificate
│   ├── Machin
│   │   └── AlternatingSum, Enclosure
│   ├── Monotone, MultiplesApart, NonnegativityCertificate, PowerCongruence, Pulse, PriceRigidityCore, QuadraticPowers
│   ├── RatioInterval
│   │   ├── Ball, Basic, Common, Corner, CubicRoots, FiniteSum, Hull, Inverse, Margin, Members
│   │   ├── Nonnegative
│   │   ├── Product, QuadraticRoots, Range
│   │   ├── Sequence
│   │   │   ├── Basic, BinaryGrid, Bisection, Bounds, Convergent, Diagonal, Dyadic, Inverse, Moduli
│   │   │   ├── Order
│   │   │   ├── Overlap
│   │   │   ├── Pell
│   │   │   └── PolynomialRoot, Precedes, QuadraticPowers, QuadraticRoots, RealOrder, Ring, Shifts
│   │   └── Sum, Width
│   ├── ReciprocalReadings
│   ├── RootIsolation
│   │   ├── ApproximateEigenvector, Basic, Bound, Complete, Count, Cubic, Dichotomy, EigenvalueSum
│   │   ├── Eigenvalues, IntervalDeterminant, Mesh, Multiplicity, RealEigenvector, RealFactorization
│   │   ├── RealRoots, RealValue, RootField, SameRoots, SeparablePart, SignAlternation, SignAtRoot
│   │   ├── SmallEigenvalues, Sweep
│   │   ├── Symmetric
│   │   │   ├── DiagonalEntry, Eigenvalues, Interlacing, MinimalPolynomial, OrthogonalChain
│   │   │   ├── OrthogonalKernel, PrincipalEigenvalues, Recurrence, RepeatedRoots, ReversedChain
│   │   │   ├── RootFamily, RootsBelow, SeparatedRoots, SignChange, SizeTwo
│   │   │   ├── Spectral
│   │   │   │   ├── Coordinates, Decomposition, DistinctRoots, Eigenbasis, Extremes
│   │   │   │   ├── OrthogonalMatrix, PositiveForm, Projector, Rayleigh, SymmetricCase, Trace
│   │   │   │   └── WithoutSymmetry
│   │   │   ├── Splitting, TraceForm
│   │   │   └── WeakInterlacing
│   │   └── TotalMultiplicity, Vanish
│   ├── SimultaneousFloor, SplitPair, TwoPeriods
│   ├── WDigits
│   │   └── Codec, Geometric, Interchange
│   └── WeightedFactorialGcd, WindowBisection
├── Calculus
│   ├── ArcMicrostep, DFiniteCompose
│   ├── DFiniteJet
│   │   └── Basic, Cayley, Coefficients, Identities
│   ├── Functions
│   │   ├── Arctangent
│   │   │   ├── Addition, Basic, Bounds, Circle, Integral, Irrational, Order, RationalValue, Ring
│   │   │   └── Root, Symbolic
│   │   ├── Derivative
│   │   ├── Elementary
│   │   │   ├── Adjoin, Agreement, Application, Composition, Domain, Expression, ExpressionIntegral
│   │   │   └── Logarithm, Margin, Range, Reciprocal, RootDerivative, Standard
│   │   ├── Exponential
│   │   │   └── Addition, Basic, Properties, Series, Trigonometric
│   │   ├── IntervalArguments
│   │   ├── IrrationalValues
│   │   │   ├── Arguments, EvenSeries, Exponential, Extensions, Irrational, LinearForms, Logarithm
│   │   │   └── PartialSums, ScaledError
│   │   ├── Logarithm
│   │   │   └── Basic, Inverse, Laws
│   │   ├── Pi
│   │   │   ├── Basic, Integral, Inverse, Irrational, LeastPeriod, Machin, Periods, Sine, SineBounds
│   │   │   └── Total, Zeros
│   │   ├── PowerSeries, PrimitiveRules, RealSquareRoot, SquareRoot, SquareRootExtension
│   │   ├── SquareRootIntegral
│   │   ├── Taylor
│   │   │   ├── Comparison, Divided, Example, Expression, Formula, Ordinary, Polynomial, Remainder
│   │   │   └── SecondDifference
│   │   └── UniformLimit
│   ├── GridScheme
│   │   ├── Bounds
│   │   ├── Exact
│   │   │   ├── AreaSine, AreaSineLogarithm, AreaSineReal, CosineFlow, CosineFlowBounds
│   │   │   ├── CosineFlowError, CosineFlowProfile, CosineFlowSolution, Example, Expression, Flow
│   │   │   ├── JetFlow, MovingPeak, MovingPeakError, Near, Numbers, Order, Peak, Plane, Profile
│   │   │   └── Rate, Rational, StandingWave, StandingWaveError, StraightLine, Taylor, Values, Wave
│   │   ├── Flow
│   │   │   └── Arctangent, Curvature, Error, Monotone, Quotient, Tangent
│   │   ├── Growth
│   │   │   └── Bound, DividedPower, Sum
│   │   ├── Jet
│   │   │   ├── Compound, Condition, Convergence, Curvature, Error, Parabolic, Polynomials, Samples
│   │   │   └── Scheme, Taylor, Values, Wave
│   │   ├── Sawtooth, TaylorBound
│   │   ├── Wave
│   │   │   ├── Bound, Comparison, Cone, Energy, EnergyBound, Instability, Residual, Semilinear
│   │   │   └── Sharp
│   │   └── WholePart
│   ├── Integral
│   │   ├── Additive, Antiderivative, Enclosure, Example, Extension, Linear, Lipschitz, Mesh
│   │   ├── Polynomial, Reciprocal
│   │   └── Stream
│   │       ├── Between, BetweenLinear, Clamp, Enclosure, Extension, Indefinite, Linear, Operations
│   │       └── Portion, Primitive, Rational, Value
│   ├── Jet2
│   │   └── Basic, Fidelity, Operations, Ring, Scalar, Secant, Semiring
│   ├── MidpointChain
│   ├── MidpointDrift
│   │   └── Kernels
│   └── PolynomialError
│       ├── Bound, Enclosure, Example, Interval, Jet, Monotone, Quotient, SecondDifference
│       └── Sharpness, Stream, StrictlyMonotone
├── CategoryTheory
│   └── Naturality
├── Combinatorics
│   ├── AffineBlock, BinaryWords*, BooleanColoringParity, ClosedWalks
│   ├── Cochain
│   │   ├── Annulus, Bits, CrossPolytope, CrossPolytopeRepair, Octahedron, OctahedronRepair
│   │   └── Quadripartite, Tripartite, TripartiteGroup
│   ├── CycleDuality, FerromagneticDuality
│   ├── FiniteHeap
│   │   └── Basic, Minimal, RankFive, SignedKernels, SixPoints, SymmetricThree
│   ├── FinitePlaneParity
│   ├── GroupBoundary*
│   ├── HeapAgreement
│   │   └── Attainment, Basic, Bounds, Digits, Necessity, Tower
│   ├── ListSlots, MarkedSuffix*, Multigraph, NotAllEqual, PrefixMirror, PrimitiveFactorization*
│   ├── SevenInequalities
│   │   └── Atoms, Basic, Depth, Feasible, IntegralInverse, LowOrder, MinimalReadings, Parity
│   ├── SignedMultigraph, SquareMultiplicity
│   ├── StarForming
│   │   └── Boundary*, CellScore*
│   ├── TensorAsymptoticCertificates, TernaryTensorBridge
│   ├── TernaryReduction
│   │   └── AxiomFree
│   └── TripleIncidence, WeightedDigits, WordRefinement*
├── Computability
│   ├── ArchiveClock, ArchiveClockAdjacentPeriods*, ArchiveClockAmbiguity, ArchiveClockApproximation
│   ├── ArchiveClockBidirectional*, ArchiveClockCommonOrigin*, ArchiveClockDelayedSharpness*
│   ├── ArchiveClockEnumeratedActions*, ArchiveClockExactCycleCutoff*, ArchiveClockFiniteActions*
│   ├── ArchiveClockFinitePartialActions*, ArchiveClockFiniteWalk, ArchiveClockFixedRate*
│   ├── ArchiveClockFractionalMean*, ArchiveClockGapGrowth*, ArchiveClockGcdSaturation*
│   ├── ArchiveClockIndexedLasso*, ArchiveClockIndexedLassoCompleteness*, ArchiveClockIndexedRadius*
│   ├── ArchiveClockIndexedTables*, ArchiveClockLabels*, ArchiveClockLasso
│   ├── ArchiveClockLassoEnumeration, ArchiveClockLine, ArchiveClockListing
│   ├── ArchiveClockMatchingActions*, ArchiveClockMatchingPeriod*
│   ├── ArchiveClockMatchingScan*, ArchiveClockMatchingTransient*
│   ├── ArchiveClockMatchingTransientScan*, ArchiveClockMeanGrid*, ArchiveClockMixedActions
│   ├── ArchiveClockObservationForest*, ArchiveClockObservationGap*
│   ├── ArchiveClockObservationThreshold*, ArchiveClockObservationWeights*
│   ├── ArchiveClockObservedPhaseGraph*, ArchiveClockOneAction, ArchiveClockOneActionPeriod*
│   ├── ArchiveClockOneActionReadings
│   ├── ArchiveClockOneActionStarts, ArchiveClockOrbitReturn*
│   ├── ArchiveClockOriginContraction*, ArchiveClockPairBudget, ArchiveClockPartialActions*
│   ├── ArchiveClockPeriodicActions*, ArchiveClockRankedPotential*, ArchiveClockReachability*
│   ├── ArchiveClockReachableHorizon*, ArchiveClockReachableLasso*, ArchiveClockReachableRadius*
│   ├── ArchiveClockRecovery, ArchiveClockRing, ArchiveClockRotor, ArchiveClockScaledAdjacent*
│   ├── ArchiveClockScaledAdjacentMinimalWindow*
│   ├── ArchiveClockScaledTwoThree*, ArchiveClockSearch, ArchiveClockShortestReplay*
│   ├── ArchiveClockSignedTables, ArchiveClockSparsePaths*, ArchiveClockSparseThreshold*
│   ├── ArchiveClockStartCutoff, ArchiveClockStartCutoffSharp
│   ├── ArchiveClockToggleExtrema*, ArchiveClockTransientActions*, ArchiveClockTwoActions
│   ├── ArchiveClockUniformRadius
│   ├── ArchiveClockWeightedWalk, ArchiveClockWing, ArchiveClockWitness
│   ├── ArchivePeriod
│   │   ├── BidirectionalThreshold
│   │   ├── CountedWalks, FixedRate, FixedRateSaturation, GcdSaturation, GreatestGap, MatchingWords
│   │   └── ObservedPhases, OneAction, PrintedClocks, ShortestWalk, Threshold, TwoCycles, TwoThree
│   ├── EffectiveFunction
│   │   ├── Basic, Codes, Determinants, Diagonal, Eigenvalues, Elementary, Expression, Integral
│   │   └── Lists, Machines, Operations, PolynomialGcd, Polynomials, PowerSeries, RealRoots
│   ├── FiniteOrbit
│   ├── Fractran
│   │   └── Division
│   ├── IntervalMachine
│   │   └── Arithmetic, Diagonal, Effective, EffectiveRoots, Quadratic, Roots
│   ├── Machine
│   │   └── Comparison, Division, Effective, Operations
│   ├── ManyOne, QuaternionFractran, QuaternionStack
│   ├── Recursive
│   │   ├── Arithmetic, Class, Coding, List, ManyVariables, Pairing, Program, Ratio, Search
│   │   └── Universal
│   └── ActiveProbingSeparation, ReversibleRouting, ReversibleSelectorKernel, StraightLine*, WordRam*
├── Data
│   ├── BitUnits*, BitWord*, Cycle
│   ├── Enumeration
│   │   └── Constructions, Count
│   ├── Finite
│   │   ├── Classes, Count, Functions, Group, Index, Numbering, Orbit, Product, Search, Tested
│   │   └── Types
│   ├── FiniteIndex, FiniteSums
│   ├── FiniteRatio
│   │   └── CeilLog, Comparison, Dyadic, MinMax, Monotone, NatDiv, Order, Power, Reduce
│   ├── FirstDifference, FixedWord, ImprovingEdge
│   ├── Int
│   │   └── AxiomFree, Units
│   ├── IntRatio
│   │   └── CommonDenominator
│   ├── Nat
│   │   ├── Binomial
│   │   ├── Choose
│   │   │   └── Basic
│   │   └── Fib
│   │       └── Basic
│   ├── Option, Pigeonhole, Product, Ratio
│   └── SnocList
│       └── Append
├── Geometry
│   ├── BargmannGram
│   │   ├── Coordinates, Determinant, Fractions, Identities, Monomial, Polynomial, PureTetrahedron
│   │   └── RankOneTrace, Scaling, SquareLaw
│   ├── Cayley3D
│   │   ├── Adjoint, AdjointMatrix, Composition, Denominator, Matrix, MatrixPolynomial, Recurrence
│   │   └── RotationQuaternion, RotationRay
│   ├── CompositeReflection, DirectedSphereCover*, DualChartCayley, ElectroweakMassForm
│   ├── FiniteGeometry
│   │   └── Count, Orthocomplement, Pairing, Plane, Point, SelfOrthogonal, Subspace
│   ├── LatticeShell*, LieTriple, LocalRotations, MirrorEntanglement, OctantEdgeSum
│   ├── OctonionClock, OctonionComparison, Qubit
│   ├── RationalSpread, SphericalLaws, SphericalSpread
│   └── TreeDistances, TwoAnchors, VelocitySpace
├── Harmonic
│   ├── AllDegreeHaar
│   │   └── Characters, Coefficients, Integration, MomentTable
│   ├── ChebyshevHecke
│   │   ├── Character, OddFactors, Orbitals, QuaternionReflection, Recurrence, S5, SpinShells
│   │   └── Traces
│   ├── HurwitzFreeGroup
│   │   └── Adjoint, ReducedDifference, Residue, RotationDenominator, Split5, SplitRing
│   └── PiFreeHaar
│       └── Functional, Hecke, Moments, Step
├── Logic
│   └── Function
│       └── Basic, Defs
├── Matrix
│   ├── CubicTrace, DifferenceArray
│   ├── F4Subspace
│   │   ├── Basic, Classification, Linear, Negation, NoClosedChoice, NormalForm, NotClosed
│   │   └── Representatives, Sharpness, Subspaces
│   ├── FactorRank, GramDeterminant, IntegerKernel
│   ├── LagrangeSchur
│   │   ├── CauchyEquality, ComplexGram, Criterion, Diagonal, ElementaryCoefficientBound
│   │   ├── ElementaryCoefficientEnergy, ElementaryCoefficientEvaluation
│   │   ├── ElementaryCoefficientLeading, ElementaryCoefficientTerms, ElementaryMomentBound
│   │   ├── ElementaryMomentPadding, ElementaryMomentRecurrence, Gram, Order, RangeComplexCauchy
│   │   ├── RationalAffineReciprocal, RationalCayleyConjugateMoments
│   │   ├── RationalCayleyEnergyClosedFraction, RationalCayleyEnergyClosedValue
│   │   ├── RationalCayleyHighestClosedValue, RationalCayleyHighestMoment
│   │   ├── RationalCayleyIdentifications, RationalCayleyIntegerMoments
│   │   ├── RationalCayleyIntegerWeights, RationalCayleyKTwoClosedValue
│   │   ├── RationalCayleyLaurentWitness, RationalCayleyLowMoments, RationalCayleyNodeInjective
│   │   ├── RationalCayleyWitnessNegative, RationalComplexNormOrder, RationalFiniteGramEnergy
│   │   ├── RationalLaurentCoefficientQuadraticBound, RationalLaurentEpsilonPositive
│   │   ├── RationalLaurentEpsilonQuadraticBound, RationalLaurentGramEnergy
│   │   ├── RationalLaurentKernelGeometry, RationalLaurentKernelNormIdentities
│   │   ├── RationalLaurentKernelRange, RationalLaurentKernelSeparation
│   │   ├── RationalLaurentNormalizedKernel, RationalLaurentParameters
│   │   ├── RationalLaurentPositiveConstant, RationalLaurentPositivity
│   │   ├── RationalProjectiveSpinorFeatureEleven, RationalRangeMomentBound
│   │   ├── RationalSpinorFeatureSeven, RationalSpinorFeatureSix, RationalSpinorGram
│   │   ├── RationalSpinorPairObstruction, RationalUnitPowerDistance, RationalUnitScalarRange, Schur
│   │   └── Sequence, SequenceAppend, UnitSequenceNormBound, Vector
│   ├── LandauIdentity
│   ├── Mat2
│   │   └── Discriminant, Hurwitz
│   ├── RangeMatrix, RationalKernelRank
│   ├── RationalMat2
│   │   └── Eigenvalues
│   └── RationalMat3, ThreeLetterTranslations, UnitRelabeling
├── Order
│   └── CausalExamples, FiniteChains
├── Projective
│   ├── Basic
│   └── Circle
│       └── Identity, ProbeOverlap
├── Ternion
│   └── Heap
│       ├── Canonical, CayleyLiftSurjective, Core, Fidelity, KernelRank, RationalHomogeneity, Spinor
│       └── SpinorHomogeneity, UnitRepresentative
├── Topology
│   ├── PersistentHodge, SheafObstruction, SimplexCochainRepair, SimplicialCoboundary
│   └── Surface
│       ├── Bipyramid, Curl, FaceRemoval, FirstCohomology, FirstCohomologyCount, Gradient
│       └── Octahedron, Potential, ProjectivePlane, SecondCohomology, SignedRange
└── Witnesses
    └── FlagshipWitnesses
```

## Imports and definitions

The constructive incidence algebra modules use pointwise matrix equality and explicit diagonal normal forms, with nilpotence proved for arbitrary products of radical elements. `PriceRigidityCore` supplies natural-number power bounds, the threshold for dimensions at least three, and finite binary tensor certificates. Its square obstruction is an integer implication with explicit hypotheses, not a construction of an irrational integer diagonal.

`ActiveProbingSeparation`, `ReversibleSelectorKernel` and `SheafObstruction` formalize finite observation interfaces; dissipation denotes the specified number of written bits. `ClockZetaSpectrum` proves spectrum statements through explicit scalar and modulus interfaces. It reuses the `ClosedWord` clock, coordinates, commutative collapse and two-probe recovery; `AffineCeilingAndExtensions` adds the constructive projective `SL₂(F₄) ≅ A₅` correspondence on the existing `F4` field. `Data.Int.AxiomFree` supplies alternative integer proofs whose official implementations also have empty axiom dependencies; its `CanonicalNat` namespace provides typed rewrite lemmas for both backends. `ClosedWord.AxiomFree.{point_hasCard,word_hasCard}` and `TernaryReduction.AxiomFree.permDet` provide that guarantee for the 64/4096-element carriers and the tensor coefficients.

Strict modules use `module` and `prelude`. The latter disables Lean’s implicit import of the official `Init`. `import OmegaMath` gives you every strict module of the library and none of the modules marked with an asterisk above. You can also import just the topics you need.

`OmegaMath.Projective.Circle` provides signed homogeneous coordinates. A finite `IntRatio` stores the predecessor of its positive denominator. Equivalence is defined by cross multiplication, and arithmetic propagates undefined values. The additive inverse law holds for finite fractions. The multiplicative inverse law also requires a nonzero numerator.

[Rational unit circle](OmegaMath/Projective/Circle.lean) · [Exact ratios](OmegaMath/Data/IntRatio.lean)

For integer homogeneous coordinates `[P:Q]`, the overlap in Chapter 39 is `Q²/(P²+Q²)`. It is undefined when both coordinates are zero. For example, the readings at `[1:1]` and `[2:2]` are both equivalent to 1/2.

- To compute the overlap, import `OmegaMath.Projective.Basic`. Its `Omega.Projective.kappa` takes the absolute values of the coordinates. [Definition](OmegaMath/Projective/Basic.lean) · [Boundary cases](OmegaChecks/Examples.lean)
- To prove that multiplying both coordinates by the same positive integer preserves the overlap, import `OmegaMath.Projective`. In a strict file, use `prelude` to disable the implicit Init import and `open Omega` to use `Nat` and `Ratio` directly. [Scaling theorem](OmegaMath/Projective.lean) · [Diagonal coordinates](OmegaChecks/ProjectiveOverlap.lean)
- In the separate Mathlib workspace, you can run examples that explicitly import Mathlib and bring Omega names into scope with `open Omega renaming Nat → OmegaNat`. The zero-axiom check covers the strict entry points and their transitive dependencies. [Mixed imports](OmegaChecks/Mixed.lean)

## Official Lean modules and names

`OmegaInit` mirrors `Init` in the pinned Lean toolchain. Replace the module prefix `Init` with `OmegaInit` and prepend `Omega.` to each public declaration’s fully qualified name. The links below point to the strict implementations. In the released library, `src/OmegaInit` provides the same module names and uses the types and operations from Lean’s official Init.

| Official module | Official declarations | Strict source | Omega declarations |
| --- | --- | --- | --- |
| `Init.Prelude` | `Nat`, `Nat.add` | [Prelude.lean](../strict/OmegaInit/Prelude.lean) | `Omega.Nat`, `Omega.Nat.add` |
| `Init.Core` | `Nat.add_zero` | [Core.lean](../strict/OmegaInit/Core.lean) | `Omega.Nat.add_zero` |
| `Init.Data.Nat.Basic` | `Nat.add_comm` | [Basic.lean](../strict/OmegaInit/Data/Nat/Basic.lean) | `Omega.Nat.add_comm` |
| `Init.Data.Nat.Lemmas` | `Nat.mul_right_comm` | [Lemmas.lean](../strict/OmegaInit/Data/Nat/Lemmas.lean) | `Omega.Nat.mul_right_comm` |
| `Init.Data.Int.Basic` | `Int`, `Int.mul` | [Basic.lean](../strict/OmegaInit/Data/Int/Basic.lean) | `Omega.Int`, `Omega.Int.mul` |
| `Init.Data.Int.Lemmas` | `Int.add_assoc`, `Int.mul_eq_zero` | [Lemmas.lean](../strict/OmegaInit/Data/Int/Lemmas.lean) | `Omega.Int.add_assoc`, `Omega.Int.mul_eq_zero` |
| `Init.Data.Int.Order` | `Int.natAbs_mul` | [Order.lean](../strict/OmegaInit/Data/Int/Order.lean) | `Omega.Int.natAbs_mul` |

```lean
prelude
import OmegaInit.Data.Nat.Basic
open Omega

example (a b : Nat) : Eq (Nat.add a b) (Nat.add b a) := Nat.add_comm a b
```

The auditor loads the pinned toolchain’s compiled artifacts in a separate Lean environment to check each public declaration’s full name and defining module. A separate replay in an empty kernel checks the strict implementation’s transitive axiom dependencies. Omega’s exact ratios and topic-specific helper lemmas belong in `OmegaMath`.

[Auditor](OmegaChecks/Audit.lean) · [Lean’s basic theorems about Nat](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Nat/Basic.lean#L158)

### Inspect port coverage and gaps

These commands verify the current strict foundations and scan every independently importable `Init` module in the pinned toolchain. For each public declaration, the JSON inventory records the official name, defining module, declaration kind, transitive axioms of the official implementation and corresponding strict module. The TSV file lists non-axiom declarations that still lack a counterpart with the matching name and module, one per line. [Inventory generator](OmegaChecks/InitInventory.lean)

```sh
lake test -- OmegaInit
mkdir -p .lake/build/omega-checks
lean --run src/OmegaChecks/InitInventory.lean .lake/build/omega-strict/lib/lean \
  .lake/build/omega-checks/init-inventory.json .lake/build/omega-checks/init-gaps.tsv
```

The `impliesAxiom` field records a verified reduction. For example, an implementation of `Classical.choose` at its original type would let you construct `Classical.choice`. An empty field means no such reduction has been registered. The `upstreamAxioms` field lists axioms used by the official implementation. The strict library can still include a constructive proof of the same type. The public declaration count excludes syntax, aliases and private implementations. [Lean’s definition of `Classical.choose`](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Classical.lean)

The strict build reads the pinned inductive declarations for `Option`, `List` and `Sum` and generates their constructor layouts. This process needs the Lean compiler and the official environment only at build time. You can import the generated strict modules independently. The audit checks all their dependencies and replays their declarations in an empty kernel.

[Strict build configuration](../tools/audit/src/lake.rs) · [Porting inductive declarations](OmegaChecks/InitCompiler.lean)

### Build the Init port in bulk

Starting from a compiled strict source library, the full build visits all installed `Init` modules in the toolchain and creates compiled modules that preserve where Lean defines each declaration. It then rebuilds the strict-compatible `OmegaMath` and `OmegaMathlib` sources against the generated foundations. The generator publishes the output directory only after the foundations and downstream modules pass interface checks and kernel replay. Choose an output path that does not already exist.

[Generator](../tools/initport/src/build.rs) · [Downstream OmegaMath build](../tools/initport/src/build.rs)

```sh
lake test -- OmegaInit
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- build .lake/init-port-all
LEAN_PATH=.lake/init-port-all/lib lean Example.lean
```

Your `Example.lean` can use the generated objects through public imports.

```lean
module
prelude
import OmegaMath
import OmegaInit.Data.List.Basic

#check Omega.Nat.fib
#check Omega.Nat.div
#check Omega.List.length
#check Omega.List.reverse
```

The output directory contains the following reports.

- `init-gaps.tsv` lists the remaining non-axiom declarations by official module and name, along with the dependencies and reasons encountered during this run.
- `init-inventory.json` lists all public declarations.
- `audit.txt` and `omegamath-audit.txt` contain the kernel audits of the import closures for the foundations and OmegaMath, respectively.
- `init-public-reductions.tsv` traces dependencies from definition bodies to encapsulated strict implementations under ordinary imports. It also records how the corresponding interfaces compute in the official environment.

For example, a public import of `OmegaInit.Data.Nat.Div.Basic` lets you apply `Omega.Nat.div_zero`. See the [generator guide](OmegaChecks/InitPort/README.md) to unfold the strict division implementation directly. The bulk generator copies only native compilation data already present in the source library. Each independently importable official module retains its corresponding `OmegaInit.*` path.

## Strict libraries and interchangeable interfaces

`OmegaInit` can import modules from its own layer. `OmegaMathlib` can import its own modules and `OmegaInit`. `OmegaMath` can import all three strict libraries. The auditor reads every import edge from compiled artifacts and replays the selected strict closure in an empty kernel. External verifiers load the official Init and Mathlib libraries separately. [Strict closure audit](OmegaChecks/Audit.lean)

`OmegaMathlib` follows upstream module paths. For example, `OmegaMathlib.Data.Nat.Fib.Basic` corresponds to `Mathlib.Data.Nat.Fib.Basic`. Match each public port to the declaration of the same name in the pinned upstream version. Check its defining module, type, public parameters and the meaning of its operations.

If you implement a function with a different algorithm, prove correspondence for the actual function body on all inputs. Limit the computation rules observable through the public interface. Interfaces specific to this project belong in `OmegaMath`. For instance, the group subtraction module takes operations and group axioms as explicit arguments and stays in the project mathematics layer.

[Declaration checks](OmegaChecks/Interface.lean) · [Group interface](OmegaMath/Algebra/Group/Basic.lean)

[`OmegaChecks.NatCorrespondence`](OmegaChecks/NatCorrespondence.lean) establishes conversions in both directions between strict and standard natural numbers. It proves that the conversions preserve addition, that the order relations are equivalent, and that Fibonacci numbers and binomial coefficients agree pointwise for all inputs.

The Zeckendorf check maps each zero-based weight position `i` to Fibonacci index `i + 2`. Lean proves that the two predicates for canonical representations are equivalent, that their decoded values agree, that the encoding of every input equals Mathlib’s `Nat.zeckendorf`, and that the strict encoding can represent every canonical Mathlib representation. Run `lake test -- OmegaChecks.WDigitCorrespondence` to check this separately. [Correspondence proof](OmegaChecks/WDigitCorrespondence.lean)

## Verify downstream consumers

Run these commands from the repository root. Run `mise trust` and `mise run harness-setup` before using the engineering tools. The first command checks the combined import closure of all three strict libraries. The second runs the full audit, including cases that the verifier must reject.

```sh
lake test -- OmegaInit OmegaMathlib OmegaMath
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- check --full
```

CI uses the candidate changes and import graph to select affected libraries, witness modules and downstream consumers. It uses that same scope to restore cached modules, build the applicable environments and compare exports. Changes to the shared toolchain, build configuration or verification logic trigger a full audit.

For identical inputs, CI can reuse strict kernel replay results and comparison results for the common and official interfaces from a successful push to a protected branch. A cache hit for the official interface also restores its axiom report. The log entries `Omega audit miss`, `recorded` and `hit` indicate a new check, a saved successful result and a reused result, respectively.

[Audit entry point](../tools/audit/src/check.rs) · [Build on both backends](../tools/audit/src/portable.rs)

A full build on both backends writes the official public declarations, their defining modules and their transitive axiom dependencies to `.lake/build/omega-checks/official-axioms.json`. A scoped run writes `selected-official-axioms.json` in the same directory. CI uploads the report from the current comparison as `omega-official-axioms`.

When calling `omegaAudit --consumer`, a host project can supply an additional declaration inventory through `OMEGA_FROZEN_INVENTORY`. Use a JSON array of records with `moduleName`, `paired`, `officialOnly` and `strictOnly` fields. The audit checks paired entries against the actual compiled declarations, including private ones. Entries present on only one backend must pass a compiler provenance check. If `OMEGA_FROZEN_CERTIFICATE` is set, a successful audit writes each verified official-only entry as a module name and declaration key.

The correspondence checks use the Lean version specified by the root `lean-toolchain` and the Mathlib revision pinned in `checks/mathlib/lake-manifest.json`. The audit checks public names, defining modules and observable computations in the ported modules and replays the strict closure in an empty kernel. Cite the source commit, backend and actual scope of the checks when referring to historical measurements. [Mathlib lockfile](../checks/mathlib/lake-manifest.json)

After adding a strict foundation module or changing its public interface, run the following command from the repository root. It compiles the ports in `strict/` and uses the import graph and compiled public names to generate official Init aliases in `src/OmegaInit` and Mathlib reference aliases in `checks/mathlib/src/OmegaMathlib`. It also updates their entry modules. Maintain the pure Lean implementations in `src/OmegaMathlib` alongside the corresponding interfaces. [Alias generator](../tools/audit/src/portable.rs)

```sh
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --regenerate-facades
```

Downstream code always uses `import OmegaMathlib.Data.Nat.Fib.Basic`. The root package computes `Omega.Nat.fib` by iteration over natural numbers. In the Mathlib workspace, the same module re-exports the upstream `Nat.fib`. The strict backend compiles the same interface from `strict/`. Proofs that depend on observable computation rules can use public theorems such as `Omega.Nat.fib_zero`.

[Root implementation](OmegaMathlib/Data/Nat/Fib/Basic.lean) · [Mathlib reference](../checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean) · [Strict implementation](../strict/OmegaMathlib/Data/Nat/Fib/Basic.lean)

Choose the strict backend, the Mathlib reference backend or a comparison of both. The comparison also generates a configuration that limits unfolding of implementations and uses it to compile examples against the common interface. After the comparison, run `lake -d checks/mathlib -f "$PWD/.lake/omega-common.toml" env lean "$PWD/Example.lean"` from the repository root to check your own common interface example.

```sh
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend strict OmegaChecks.Portable.Common
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend mathlib OmegaChecks.Portable.Common
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend both OmegaChecks.Portable.Common
```

<a name="移植来源与冻结证据"></a>

## Port origins and frozen evidence

The mathematics library, verifiers and Init porting tools come from The Omega Institute’s upstream snapshot `f0efd769822c578f4467c2a9e7e590e2ea219d8d`, licensed under Apache 2.0. That snapshot archives 18,208 frozen state fragments by consumer module, split between D5 modules and upstream root modules. Cite the original module path and version when referring to historical claims or paired `strict_omega` measurements. Current Omega verification reports come from the compiled artifacts of this repository.

[Upstream snapshot](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d) · [Frozen state](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d/Golden/Frozen/state) · [Original evidence specification](https://github.com/the-omega-institute/trureturing/blob/f0efd769822c578f4467c2a9e7e590e2ea219d8d/docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity) · [License](../LICENSE)
