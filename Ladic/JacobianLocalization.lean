/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
public import Mathlib.RingTheory.Localization.BaseChange

@[expose] public section
open Algebra MvPolynomial
universe u w t
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  {ι : Type w} {σ : Type t} [Finite ι] [Finite σ]

/-- Inverting the Jacobian makes a pre-submersive presentation submersive. -/
noncomputable def jacobianLocalizationPresentation (P : PreSubmersivePresentation R A ι σ) :
    SubmersivePresentation R (Localization.Away P.jacobian) (Unit ⊕ ι) (Unit ⊕ σ) where
  __ := (PreSubmersivePresentation.localizationAway (Localization.Away P.jacobian)
    P.jacobian).comp P
  jacobian_isUnit := by
    rw [PreSubmersivePresentation.comp_jacobian_eq_jacobian_smul_jacobian,
      PreSubmersivePresentation.localizationAway_jacobian, Algebra.smul_def]
    exact (IsLocalization.Away.algebraMap_isUnit P.jacobian).mul
      (IsLocalization.Away.algebraMap_isUnit P.jacobian)

theorem jacobianLocalizationPresentation_dimension (P : PreSubmersivePresentation R A ι σ) :
    (jacobianLocalizationPresentation P).dimension = P.dimension := by
  change ((PreSubmersivePresentation.localizationAway (Localization.Away P.jacobian)
    P.jacobian).comp P).dimension = _
  rw [PreSubmersivePresentation.dimension_comp_eq_dimension_add_dimension]
  simp [Presentation.dimension]

/-- A square presentation becomes étale after its Jacobian is inverted. -/
theorem etale_jacobianLocalization (P : PreSubmersivePresentation R A ι σ)
    (h : P.dimension = 0) : Algebra.Etale R (Localization.Away P.jacobian) := by
  haveI := (jacobianLocalizationPresentation P).isStandardSmoothOfRelativeDimension
    ((jacobianLocalizationPresentation_dimension P).trans h)
  infer_instance

end Ladic
