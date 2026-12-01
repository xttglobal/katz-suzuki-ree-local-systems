/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientGlobalCohomologyExactSequence
import Ladic.IntegralCoefficientEllAdicScalars

/-! Scalar endomorphisms of the coefficient short complex, with named
projection equalities and the same accepted natural RΓ/Ext comparison.
This separates scalar maps from connecting transport. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{0})
  (S : ShortComplex (SheafOfModules.{1} (largeCoefficientRing X L)))

def coefficientGlobalScalarSequenceEnd (a : L) :
    S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)) ⟶
      S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)) := by
  let U := SheafOfModules.toSheaf (largeCoefficientRing X L)
  let τ := continuousCoefficientModuleScalarNatural L X a
  exact {
    τ₁ := U.map (τ.app S.X₁)
    τ₂ := U.map (τ.app S.X₂)
    τ₃ := U.map (τ.app S.X₃)
    comm₁₂ := by
      change U.map (τ.app S.X₁) ≫ U.map S.f = U.map S.f ≫ U.map (τ.app S.X₂)
      rw [← U.map_comp, ← U.map_comp]
      exact congrArg U.map (τ.naturality S.f).symm
    comm₂₃ := by
      change U.map (τ.app S.X₂) ≫ U.map S.g = U.map S.g ≫ U.map (τ.app S.X₃)
      rw [← U.map_comp, ← U.map_comp]
      exact congrArg U.map (τ.naturality S.g).symm }

theorem coefficientGlobalCohomologyExtAddEquiv_smul (a : L)
    (M : SheafOfModules.{1} (largeCoefficientRing X L)) (i : ℕ)
    (x : (largeCoefficientGlobalCohomology L X i).obj M) :
    coefficientGlobalCohomologyExtAddEquiv L X M i (a • x) =
      Sheaf.H.map ((SheafOfModules.toSheaf (largeCoefficientRing X L)).map
        (continuousCoefficientModuleScalarEnd L X a M)) i
        (coefficientGlobalCohomologyExtAddEquiv L X M i x) := by
  have hscalar : (largeCoefficientGlobalCohomology L X i).map
      (continuousCoefficientModuleScalarEnd L X a M) x = a • x :=
    ConcreteCategory.congr_hom (continuousCoefficientGlobalCohomologyScalar L X a M i) x
  exact hscalar ▸ coefficientGlobalCohomologyForget_naturality L X
    (continuousCoefficientModuleScalarEnd L X a M) i x

theorem coefficientGlobalScalarSequenceEnd_τ₁ (a : L) :
    (coefficientGlobalScalarSequenceEnd L X S a).τ₁ =
      (SheafOfModules.toSheaf (largeCoefficientRing X L)).map
        (continuousCoefficientModuleScalarEnd L X a S.X₁) := rfl

theorem coefficientGlobalScalarSequenceEnd_τ₃ (a : L) :
    (coefficientGlobalScalarSequenceEnd L X S a).τ₃ =
      (SheafOfModules.toSheaf (largeCoefficientRing X L)).map
        (continuousCoefficientModuleScalarEnd L X a S.X₃) := rfl

end Ladic
