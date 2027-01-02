# Omega 数学模块的架构与验证

[English](README.md) | **简体中文**

[返回 OmegaMath 首页](../README.zh-CN.md)

运行 `lake build` 或从下游导入 `OmegaMath` 时，根包只需要固定版本的 Lean 工具链，Lake 依赖锁的 `packages` 为空。`src/OmegaInit` 导出官方 Lean Init 的名称，因此发布库中的 `Omega.Nat` 与 Lean 的 `Nat` 是同一类型。`src/OmegaMathlib` 用纯 Lean 实现所需的计算与定理，`src/OmegaMath` 提供六卷项目数学。[根包配置](../lakefile.toml) · [依赖锁](../lake-manifest.json) · [自然数接口](OmegaInit/Prelude.lean)

CI 在独立的 `checks/mathlib` Lake 工作区固定 Mathlib 版本。其中的六个 `OmegaMathlib` 参考模块导出对应的 Mathlib 声明，用于核对同一份项目数学源码。严格后端另从 `strict/OmegaInit` 和 `strict/OmegaMathlib` 编译基础实现，在空内核中重放选中的证明并检查传递公理。核验程序和混合消费示例位于 `src/OmegaChecks`。[Mathlib 对照工作区](../checks/mathlib/lakefile.toml) · [严格构建](../tools/audit/src/lake.rs)

## 选择编译后端

从根包导入 `OmegaMathlib` 即可使用已移植的接口。下面的例子直接使用 `OmegaMath` 的自然数乘法定理，CI 也会以 Mathlib 参考接口和严格基础核对共享代码。

```lean
prelude
import OmegaMath.Data.Nat

example (a k : Omega.Nat) : Omega.Eq ((a.mul k).mul (a.mul k)) ((a.mul a).mul (k.mul k)) :=
  Omega.Nat.square_mul a k
```

依赖 Mathlib 或其下游证明的宿主数学放在 trureturing 的 `D5.*` 模块。例如，D5 可以直接把 `Omega.Nat` 传给 Mathlib 的阶乘函数。需要标明只走官方后端时，导入 `OmegaBuild.Commands`，在所有 import 之后、数学声明之前写一次 `compile_only_with_mathlib`。

```lean
import OmegaBuild.Commands
import OmegaMath.Data.Nat
import Mathlib.Data.Nat.Factorial.Basic

compile_only_with_mathlib

example (n : Omega.Nat) : Nat := Nat.factorial n
```

编译器会记录这个标记。核验器沿导入链将该 D5 模块及其下游列为只走官方后端，共同上游和独立分支仍可双编。移除最后一个标记后，严格端会再次检查适用的源码。

从仓库根目录运行 `mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend both <仓内消费模块名>` 可定向核验。结果会列出只在官方端编译的模块，以及到显式标记的 import 链。CI 按同一规则选择严格目标。[后端计划测试](../tools/audit/src/tests.rs)

[RationalSpinorPairObstruction](OmegaMath/Matrix/LagrangeSchur/RationalSpinorPairObstruction.lean) 在现有 `PythSpinor` 中用 `Phi` 构造两点，给出从单位点读取的 K 值 `128/129` 与 `32/33`，并由六坐标作用排除同时固定单位点、按带符号 `Equivalent` 将源点送至目标点的双边因子。独立消费者的现有选择入口为 `lake test -- OmegaChecks.Portable.RationalSpinorPairObstruction`。最终核验仍使用 CI 的 DELTA 范围。

## 六卷与模块树

| 卷 | 内容 | 定义与定理的入口 |
| --- | --- | --- |
| I | 逻辑、自然数、整数与精确比值 | `OmegaInit`、`OmegaMath.Data.{Nat,Ratio,Int,IntRatio}` |
| II | 射影坐标、带符号的有理单位圆、Cayley 参数与旋转合成 | `OmegaMath.Projective`、`OmegaMath.Projective.Circle` |
| III | 整数四元数、射影三元数堆、PythSpinor 与三维 Cayley 旋转 | `OmegaMath.Algebra.Quaternion`、`OmegaMath.Ternion.Heap`、`OmegaMath.Geometry.Cayley3D` |
| IV | 二阶与有限阶 jet、单纯上边界与正合性 | `OmegaMath.Calculus.{Jet2,DFiniteJet}`、`OmegaMath.Topology.SimplicialCoboundary` |
| V | 二次扩张、Lagrange–Gram 与 Schur 恒等式、Bargmann 行列式、Haar 矩与 Chebyshev–Hecke 算子 | `OmegaMath.Algebra.QuadraticExt`、`OmegaMath.Matrix.LagrangeSchur`、`OmegaMath.Geometry.BargmannGram`、`OmegaMath.Harmonic.{ChebyshevHecke,PiFreeHaar}` |
| VI | 欧几里得算法、连分数、深度预算、整数矩阵、Hurwitz 分裂与 FRACTRAN | `OmegaMath.Arithmetic.{Euclidean,ContinuedFraction,DepthBudget}`、`OmegaMath.Matrix.Mat2`、`OmegaMath.Matrix.Mat2.Hurwitz`、`OmegaMath.Computability.{Fractran,QuaternionFractran}` |

下列树以模块名表示源文件。其中 `OmegaMath` 部分是完整的，`OmegaInit` 部分只列选出的文件。带子项的节点也可以是模块，例如 `OmegaMath.Projective` 和 `OmegaMath.Algebra.QuadraticExt.Polynomial`。同层模块用逗号列出。

带星号的模块只能在官方后端构建。这样的模块写有 `compile_only_with_mathlib` 命令，或导入了写有该命令的模块。它们使用 Lean 自带的 `Init` 与 `Std`，不使用 Mathlib 的任何模块。严格零公理构建不包含它们，使用时按模块名导入。其余模块都是严格模块。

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

## 导入与来源

构造性关联代数模块采用逐点矩阵相等和显式对角正规形，并对根基元素的任意乘积证明幂零性。`PriceRigidityCore` 提供自然数幂界、维数至少为三时的阈值和有限二元张量证书。其中正方形障碍是带明确假设的整数蕴含，不是在整数中构造无理对角线。

`ActiveProbingSeparation`、`ReversibleSelectorKernel` 和 `SheafObstruction` 刻画有限观测接口；耗散指指定的写入位数。`ClockZetaSpectrum` 通过明确的标量与模接口证明谱结论，复用 `ClosedWord` 的时钟、坐标、交换塌缩和两次探测恢复；`AffineCeilingAndExtensions` 在现有 `F4` 上补充构造性的射影 `SL₂(F₄) ≅ A₅` 对应。`Data.Int.AxiomFree` 提供在官方实现中也具有空公理依赖的整数替代证明，其中 `CanonicalNat` 命名空间提供适用于两个后端的显式类型重写引理。`ClosedWord.AxiomFree.{point_hasCard,word_hasCard}` 和 `TernaryReduction.AxiomFree.permDet` 对 64/4096 元载体及张量系数给出同样的保证。

严格模块使用 `module` 和 `prelude`，后者关闭隐式官方 `Init` 导入。`import OmegaMath` 给出本库的全部严格模块，不含上面带星号的模块。也可只导入所需专题。带符号的齐次坐标位于 `OmegaMath.Projective.Circle`。有限 `IntRatio` 用正分母的前驱存储分母，以交叉相乘定义等价，并将未定义值传递到运算结果。加法逆元律适用于有限分数，乘法逆元律还要求分子非零。[有理单位圆](OmegaMath/Projective/Circle.lean) · [精确比值](OmegaMath/Data/IntRatio.lean)

对于整数齐次坐标 `[P:Q]`，第 39 章的重叠度是 `Q²/(P²+Q²)`。两坐标均为零时读数未定义。比如 `[1:1]` 和 `[2:2]` 的读数都等价于 1/2。

- 计算读数时，导入 `OmegaMath.Projective.Basic`。这个模块定义 `Omega.Projective.kappa`，输入是坐标的绝对值。[定义](OmegaMath/Projective/Basic.lean) · [边界算例](OmegaChecks/Examples.lean)
- 证明用同一正整数乘两个坐标保持读数时，导入 `OmegaMath.Projective`。严格文件用 `prelude` 关闭隐式官方 Init 导入，`open Omega` 后可直接写 `Nat` 和 `Ratio`。[缩放定理](OmegaMath/Projective.lean) · [对角坐标的消费示例](OmegaChecks/ProjectiveOverlap.lean)
- 在独立的 Mathlib 核验工作区可以运行显式导入 Mathlib 的混合示例，包括用 `open Omega renaming Nat → OmegaNat` 引入 Omega 名称。零公理核验覆盖严格入口及其传递依赖。[混用示例](OmegaChecks/Mixed.lean)

## 官方 Lean 的模块与名称

`OmegaInit` 对照本仓钉版 Lean 的 `Init`。模块名前缀从 `Init` 换成 `OmegaInit`，公开声明在官方完整名字前加 `Omega.`。表中链接指向严格后端实现。发布库中相同模块名由 `src/OmegaInit` 提供，对应的类型和运算来自官方 Lean Init。

| 官方模块 | 官方声明 | 本仓源文件 | 本仓声明 |
| --- | --- | --- | --- |
| `Init.Prelude` | `Nat`、`Nat.add` | [Prelude.lean](../strict/OmegaInit/Prelude.lean) | `Omega.Nat`、`Omega.Nat.add` |
| `Init.Core` | `Nat.add_zero` | [Core.lean](../strict/OmegaInit/Core.lean) | `Omega.Nat.add_zero` |
| `Init.Data.Nat.Basic` | `Nat.add_comm` | [Basic.lean](../strict/OmegaInit/Data/Nat/Basic.lean) | `Omega.Nat.add_comm` |
| `Init.Data.Nat.Lemmas` | `Nat.mul_right_comm` | [Lemmas.lean](../strict/OmegaInit/Data/Nat/Lemmas.lean) | `Omega.Nat.mul_right_comm` |
| `Init.Data.Int.Basic` | `Int`、`Int.mul` | [Basic.lean](../strict/OmegaInit/Data/Int/Basic.lean) | `Omega.Int`、`Omega.Int.mul` |
| `Init.Data.Int.Lemmas` | `Int.add_assoc`、`Int.mul_eq_zero` | [Lemmas.lean](../strict/OmegaInit/Data/Int/Lemmas.lean) | `Omega.Int.add_assoc`、`Omega.Int.mul_eq_zero` |
| `Init.Data.Int.Order` | `Int.natAbs_mul` | [Order.lean](../strict/OmegaInit/Data/Int/Order.lean) | `Omega.Int.natAbs_mul` |

```lean
prelude
import OmegaInit.Data.Nat.Basic
open Omega

example (a b : Nat) : Eq (Nat.add a b) (Nat.add b a) := Nat.add_comm a b
```

审计器在单独的 Lean 环境中读取钉版工具链的官方编译产物，逐条核对公开声明的完整名字与定义模块。这一检查覆盖名称与归属。严格实现的传递公理由空内核重放另行核验。Omega 特有的精确比值及专题辅助引理归入 `OmegaMath`。[审计实现](OmegaChecks/Audit.lean) · [官方 Nat 基础定理](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Data/Nat/Basic.lean#L158)

### 查看移植覆盖和缺口

下面的命令核验当前严格基础库，并扫描钉版工具链中可独立导入的每个 `Init` 模块。JSON 包含每个公开声明的官方名称、所属模块、声明种类、官方实现的传递公理和严格端的对应模块。TSV 逐行列出尚无同名同模块对应项的非公理声明。[清单生成器](OmegaChecks/InitInventory.lean)

```sh
lake test -- OmegaInit
mkdir -p .lake/build/omega-checks
lean --run src/OmegaChecks/InitInventory.lean .lake/build/omega-strict/lib/lean \
  .lake/build/omega-checks/init-inventory.json .lake/build/omega-checks/init-gaps.tsv
```

表中的 `impliesAxiom` 记录已验证的归约。例如，给定原类型的 `Classical.choose` 实现，就能构造 `Classical.choice`。空值表示尚未登记此类归约。`upstreamAxioms` 记录官方实现使用的公理。同一类型有构造性证明时，严格库仍可收录。语法、别名和私有实现不计入公开声明数。[`Classical.choose` 的官方定义](https://github.com/leanprover/lean4/blob/v4.35.0/src/Init/Classical.lean)

严格构建为 `Option`、`List` 和 `Sum` 读取钉版的归纳声明，并生成构造器布局。Lean 编译器和官方环境只在构建时使用。生成的严格模块可以独立导入，审计会检查其全部依赖并在空内核重放声明。[严格构建配置](../tools/audit/src/lake.rs) · [归纳声明移植](OmegaChecks/InitCompiler.lean)

### 批量构建官方 Init 对象

从已编译的严格源码库出发，全量构建会遍历工具链中所有已安装的 `Init` 模块，按官方归属创建编译模块，并用生成的基础库重新编译支持严格后端的 `OmegaMath` 和 `OmegaMathlib` 源码。基础库和下游均通过接口检查与内核重放后，生成器才发布输出目录。请选择尚未占用的输出路径。[生成器](../tools/initport/src/build.rs) · [OmegaMath 下游构建](../tools/initport/src/build.rs)

```sh
lake test -- OmegaInit
mise exec -- cargo run --locked --manifest-path tools/initport/Cargo.toml -- build .lake/init-port-all
LEAN_PATH=.lake/init-port-all/lib lean Example.lean
```

`Example.lean` 可以通过公开入口使用生成对象。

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

输出目录中的 `init-gaps.tsv` 按官方模块和名称列出剩余非公理声明、此次尝试遇到的依赖和原因。`init-inventory.json` 列出全部公开声明。`audit.txt` 和 `omegamath-audit.txt` 分别保存基础库与 OmegaMath 导入闭包的内核审计。`init-public-reductions.tsv` 逐项列出普通导入时，到严格库封装实现的定义体依赖路径，以及该接口在官方环境中的计算机制。例如，公开导入 `OmegaInit.Data.Nat.Div.Basic` 后可应用 `Omega.Nat.div_zero`。直接展开严格除法实现的用法见 [生成说明](OmegaChecks/InitPort/README.zh-CN.md)。批量生成器只复制源码库已有的原生编译数据。可单独导入的官方模块保留对应的 `OmegaInit.*` 模块路径。

## 严格库与可替换接口

`OmegaInit` 可以导入本层模块。`OmegaMathlib` 可以导入本层与 `OmegaInit`。`OmegaMath` 可以导入三个严格库。审计器从编译产物读取每条导入边，并在空内核中重放选定的严格闭包。官方 Init 与 Mathlib 由外部核验器分别加载。[严格闭包审计](OmegaChecks/Audit.lean)

`OmegaMathlib` 按上游模块路径组织，例如 `OmegaMathlib.Data.Nat.Fib.Basic` 对应 `Mathlib.Data.Nat.Fib.Basic`。每个公开移植声明都须指向钉版上游的同名声明，核对声明所属模块、类型、公开参数和运算含义。使用另一种算法实现函数时，需要一个针对实际函数体、对全部输入成立的对应证明，并限定公开接口可观察的计算规则。项目自有接口位于 `OmegaMath`。例如群减法模块显式接收运算和群公理，保留在项目数学层。[声明检查](OmegaChecks/Interface.lean) · [群接口](OmegaMath/Algebra/Group/Basic.lean)

`OmegaChecks.NatCorrespondence` 证明严格自然数与标准自然数之间的双向转换、加法保持、序关系双向等价，以及 Fibonacci 数和二项式系数对任意输入的逐点一致。[自然数对应](OmegaChecks/NatCorrespondence.lean)

Zeckendorf 核验将零基权位 `i` 映射为 Fibonacci 下标 `i + 2`。Lean 证明两个规范性谓词等价、解码值一致、每个输入的编码等于 Mathlib 的 `Nat.zeckendorf`，并且每个 Mathlib 规范表示都可由严格编码表示。`lake test -- OmegaChecks.WDigitCorrespondence` 可单独运行。[对应证明](OmegaChecks/WDigitCorrespondence.lean)

## 下游核验

在仓库根目录执行以下命令。首次运行工程工具前，在根目录执行 `mise trust` 和 `mise run harness-setup`。第一个入口检查三个严格库的联合闭包。第二个入口执行完整审计及拒绝用例。CI 根据候选变更和导入图选取受影响的库、见证模块和下游消费者，用同一范围恢复模块缓存、构建适用的环境并比较导出。共享的工具链、构建配置和核验逻辑变更触发完整审计。CI 可从已成功的受保护 push 恢复相同输入的严格内核重放、共同接口比较和官方接口比较结果。命中官方接口时同时恢复对应的公理报告。日志中的 `Omega audit miss`、`recorded` 和 `hit` 分别表示执行新检查、保存通过结果和复用结果。[审计入口](../tools/audit/src/check.rs) · [双环境编译](../tools/audit/src/portable.rs)

```sh
lake test -- OmegaInit OmegaMathlib OmegaMath
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- check --full
```

完整双编把官方侧公开声明、所属模块及传递公理依赖写入 `.lake/build/omega-checks/official-axioms.json`，局部双编写入同目录的 `selected-official-axioms.json`。CI 将本次比较生成的报告作为 `omega-official-axioms` 上传。

宿主若有额外的声明清单，可在调用 `omegaAudit --consumer` 时用 `OMEGA_FROZEN_INVENTORY` 传入包含 `moduleName`、`paired`、`officialOnly` 和 `strictOnly` 的 JSON 记录数组。配对项核对实际编译声明，包括私有声明。单边项须通过编译器来源检查。设置 `OMEGA_FROZEN_CERTIFICATE` 后，成功时写入通过核验的官方单边项，每项为模块名和声明键。

数学对应使用根目录 `lean-toolchain` 选定的 Lean，以及 `checks/mathlib/lake-manifest.json` 锁定的 Mathlib。审计检查移植模块的公开名称、声明所属模块和可观察的计算，并在空内核中重放严格闭包。引用历史测量时，请注明来源提交、后端和实际检查范围。[Mathlib 依赖锁](../checks/mathlib/lake-manifest.json)

移植者新增严格基础模块或修改其公开接口后，在仓库根目录运行以下命令。它编译 `strict/` 的移植，根据导入图和编译后的公开名称生成 `src/OmegaInit` 的官方 Init 别名和 `checks/mathlib/src/OmegaMathlib` 的 Mathlib 参考别名，也更新各自的入口模块。`src/OmegaMathlib` 的纯 Lean 实现随对应接口维护。[别名生成器](../tools/audit/src/portable.rs)

```sh
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --regenerate-facades
```

下游统一写 `import OmegaMathlib.Data.Nat.Fib.Basic`。根包通过自然数迭代计算 `Omega.Nat.fib`，Mathlib 对照工作区的同名模块导出上游 `Nat.fib`。严格后端从 `strict/` 编译相同接口。依赖可观察计算规则的证明可直接用 `Omega.Nat.fib_zero` 等公开定理。[根包实现](OmegaMathlib/Data/Nat/Fib/Basic.lean) · [Mathlib 参考接口](../checks/mathlib/src/OmegaMathlib/Data/Nat/Fib/Basic.lean) · [严格实现](../strict/OmegaMathlib/Data/Nat/Fib/Basic.lean)

下面的命令选择严格后端、Mathlib 对照后端或两端比较。双端核验还会生成一份限制实现展开的配置，并用它编译共同接口用例。完成后，在根目录用 `lake -d checks/mathlib -f "$PWD/.lake/omega-common.toml" env lean "$PWD/Example.lean"` 可以检查自己的共同接口用例。

```sh
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend strict OmegaChecks.Portable.Common
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend mathlib OmegaChecks.Portable.Common
mise exec -- cargo run --locked --manifest-path tools/audit/Cargo.toml -- portable --backend both OmegaChecks.Portable.Common
```

## 移植来源与冻结证据

数学库、核验程序及 Init 移植工具来自 The Omega Institute 的上游源码快照 `f0efd769822c578f4467c2a9e7e590e2ea219d8d`，采用 Apache 2.0 许可。该快照的冻结状态按消费模块归档，共有 18,208 个状态片，分别归属于 D5 模块和上游根模块。引用其中的历史陈述或 `strict_omega` 配对测量时，沿用原模块路径和原版本。当前 Omega 核验报告由本仓的编译产物生成。[上游源码快照](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d) · [冻结状态](https://github.com/the-omega-institute/trureturing/tree/f0efd769822c578f4467c2a9e7e590e2ea219d8d/Golden/Frozen/state) · [原始证据规范](https://github.com/the-omega-institute/trureturing/blob/f0efd769822c578f4467c2a9e7e590e2ea219d8d/docs/develop/spec/golden-ledger-repo-spec.md#omega-claim-fidelity) · [许可证](../LICENSE)
