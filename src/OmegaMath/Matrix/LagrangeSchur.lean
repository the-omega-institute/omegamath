/-
Copyright (c) 2026 The Omega Institute. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
prelude
public import OmegaMath.Matrix.LagrangeSchur.ComplexGram
public import OmegaMath.Matrix.LagrangeSchur.RationalAffineReciprocal
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyHighestMoment
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyIntegerMoments
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyConjugateMoments
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentPositivity
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyLaurentWitness
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyKTwoClosedValue
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentNormalizedKernel
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelSeparation
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelRange
public import OmegaMath.Matrix.LagrangeSchur.RationalLaurentKernelGeometry
public import OmegaMath.Matrix.LagrangeSchur.RationalUnitScalarRange
public import OmegaMath.Matrix.LagrangeSchur.RationalCayleyNodeInjective
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorGram
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorFeatureSix
public import OmegaMath.Matrix.LagrangeSchur.RationalSpinorFeatureSeven
public import OmegaMath.Matrix.LagrangeSchur.RationalProjectiveSpinorFeatureEleven
public import OmegaMath.Matrix.LagrangeSchur.Gram
public import OmegaMath.Matrix.LagrangeSchur.Vector

/-!
Omega original.

Finite Lagrange–Gram and Cauchy–Schwarz identities and scalar and diagonal
Schur completion. Unit-root coefficient and moment bounds supply finite real-weight
Laurent energy identities and coefficient-conditional Gram positivity. Concrete
positive parameters normalize the bounded Gram family and its negative witnesses.
Exact highest-moment and normalized-energy formulas include the actual k=2 value.
The actual kernel is symmetric, has unit diagonal and pointwise range [0,1] on
unit nodes; the existing natural-indexed Cayley nodes are injective.
A quantitative kernel defect separates unit nodes by equality at one.
-/
