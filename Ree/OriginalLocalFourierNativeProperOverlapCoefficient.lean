/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierProperOverlapQuotientRings
public import Ladic.SpecRingUnitCoverReflectionSquare

/-! Original quotient-ring identities construct the coefficient
isomorphism and its independent reflection square on the same proper
overlap. Cohomological specialization is retained as a separate
requirement after this coefficient producer. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory AlgebraicGeometry
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]

def originalFourierNativeProperOverlapReflectionSquare (n : ℕ) (s : Kˣ) :=
  specRingUnitCoverReflectionSquare
    (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingEquiv
    (originalFourierLaurentCubicSourceQuotientRingHom n s)
    (originalFourierProperOverlapQuotientRingHom n s)
    (originalFourierProperOverlapQuotientRingHom_comparison n s)
    (originalFourierLaurentCubicReflection n (s : K))
    (overlapReflection n (s : K) s.ne_zero).toRingHom
    (originalFourierLaurentCubicSourceQuotientRingHom_reflection n s)
    (originalFourierProperOverlapQuotientRingHom_reflection n s)
    (originalFourierLaurentCubicOpenAlgebraEquiv_reflection n (s : K) s.ne_zero)

def originalFourierNativeProperOverlapCoefficientIso (n : ℕ) (s : Kˣ) :=
  nativeUnitCoverReflectionIso L (originalFourierNativeProperOverlapReflectionSquare n s)

def originalFourierLaurentCubicSourceNativeReflection (n : ℕ) (s : Kˣ) :=
  nativeUnitCoverSourceMap L (originalFourierNativeProperOverlapReflectionSquare n s)

def originalFourierProperOverlapNativeReflection (n : ℕ) (s : Kˣ) :=
  nativeUnitCoverTargetMap L (originalFourierNativeProperOverlapReflectionSquare n s)

theorem originalFourierNativeProperOverlapCoefficientIso_reflection (n : ℕ) (s : Kˣ) :
    originalFourierLaurentCubicSourceNativeReflection L n s ≫
      (originalFourierNativeProperOverlapCoefficientIso L n s).hom =
    (originalFourierNativeProperOverlapCoefficientIso L n s).hom ≫
      originalFourierProperOverlapNativeReflection L n s :=
  nativeUnitCoverReflection_comm L (originalFourierNativeProperOverlapReflectionSquare n s)

end Ree.InfinityChart
