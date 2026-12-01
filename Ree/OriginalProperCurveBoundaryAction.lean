/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ActualProperBoundaryReflection
import Ree.CurveCohomologySchemeCompatibility
import Ree.CurveRationalKummerAutomorphism
import Ladic.AutomorphismClosedBoundaryTransport
import Ree.ProperCubicStructureTransportCompatibility

/-! The global reflection and fixed boundary maps on the original
properCubicScheme interface, not an independently selected proper model.
The rational Kummer comparison intertwines this reflection. -/

noncomputable section
namespace Ree.InfinityChart
open CategoryTheory AlgebraicGeometry Ladic
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalProperCubicReflection (n : ℕ) (s : K) (hs : s ≠ 0) :
    Aut (properCubicScheme n s hs) :=
  eqToIso (properCubicScheme_eq n s hs) ≪≫ globalReflectionIso n s hs ≪≫
    (eqToIso (properCubicScheme_eq n s hs)).symm

theorem originalProperCubicReflection_over (n : ℕ) (s : K) (hs : s ≠ 0) :
    (originalProperCubicReflection n s hs).hom ≫ properCubicStructure n s hs =
      properCubicStructure n s hs := by
  rw [← properCubicStructure_transport n s hs]
  exact transportedAut_over (eqToIso (properCubicScheme_eq n s hs))
    (globalReflectionIso n s hs) (gluedStructure n s hs)
    (globalReflectionIso_overK n s hs)

def originalProperAffineZeroInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    Spec (.of (ProperAffineZeroAlgebra n s)) ⟶ properCubicScheme n s hs :=
  properAffineZeroInclusion n s hs ≫
    (eqToIso (properCubicScheme_eq n s hs)).inv

def originalProperInfinityOriginInclusion (n : ℕ) (s : K) (hs : s ≠ 0) :
    Spec (.of K) ⟶ properCubicScheme n s hs :=
  properInfinityOriginInclusion n s hs ≫
    (eqToIso (properCubicScheme_eq n s hs)).inv

theorem originalProperAffineZeroInclusion_reflection
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    originalProperAffineZeroInclusion n s hs ≫
        (originalProperCubicReflection n s hs).hom =
      originalProperAffineZeroInclusion n s hs :=
  transportedAut_fixed (eqToIso (properCubicScheme_eq n s hs))
    (globalReflectionIso n s hs) (properAffineZeroInclusion n s hs)
    (properAffineZeroInclusion_reflection n s hs)

theorem originalProperInfinityOriginInclusion_reflection
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    originalProperInfinityOriginInclusion n s hs ≫
        (originalProperCubicReflection n s hs).hom =
      originalProperInfinityOriginInclusion n s hs :=
  transportedAut_fixed (eqToIso (properCubicScheme_eq n s hs))
    (globalReflectionIso n s hs) (properInfinityOriginInclusion n s hs)
    (properInfinityOriginInclusion_reflection n s hs)

theorem originalProperCubicReflection_rationalKummer_intertwines
    [IsAlgClosed K] (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap.comp
        (ellAdicRationalAutRepresentation ℓ (properCubicScheme n s hs)
          (originalProperCubicReflection n s hs)) =
      (rationalGmTateRepresentation (properCubicScheme n s hs) ℓ
        (originalProperCubicReflection n s hs)).comp
          (properCubicRationalKummerEquiv n s hs ℓ hℓ3).toLinearMap :=
  properCubicRationalKummerEquiv_intertwines n s hs ℓ hℓ3
    (originalProperCubicReflection n s hs) (originalProperCubicReflection_over n s hs)

end Ree.InfinityChart
