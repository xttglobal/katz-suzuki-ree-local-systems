/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientModuleUnitExtNaturality
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-! One-boundary-point H1 comparison uses only the degree-zero
surjectivity and boundary H1 vanishing. Ext exactness proves both
directions directly; no connecting-map equivariance, eigenspace lifting,
averaging or sheaf difference-lift construction is involved. Applications
must prove the two geometric boundary inputs. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  (X : Scheme.{u}) (S : ShortComplex (SheafOfModules.{u+1} (largeCoefficientRing X L)))
  (hS : S.ShortExact)

include hS in
/-- H1 inclusion is bijective when H0 restriction is surjective and the
boundary's module H1 vanishes. -/
theorem singlePointBoundaryHOne_bijective
    (h0 : Function.Surjective ((largeCoefficientGlobalCohomology L X 0).map S.g))
    (h1 : IsZero ((largeCoefficientGlobalCohomology L X 1).obj S.X₃)) :
    Function.Bijective ((largeCoefficientGlobalCohomology L X 1).map S.f) := by
  let A := SheafOfModules.unit (largeCoefficientRing X L)
  let E₁ := coefficientModuleUnitExtCohomologyAddEquiv L X S.X₁ 1
  let E₂ := coefficientModuleUnitExtCohomologyAddEquiv L X S.X₂ 1
  let E₃ := coefficientModuleUnitExtCohomologyAddEquiv L X S.X₃ 1
  let E₀₂ := coefficientModuleUnitExtCohomologyAddEquiv L X S.X₂ 0
  let E₀₃ := coefficientModuleUnitExtCohomologyAddEquiv L X S.X₃ 0
  let H := largeCoefficientGlobalCohomology L X 1
  have h0ext (w : Ext.{u+1} A S.X₃ 0) :
      ∃ z : Ext.{u+1} A S.X₂ 0, z.comp (Ext.mk₀ S.g) (add_zero 0) = w := by
    obtain ⟨v, hv⟩ := h0 (E₀₃ w)
    refine ⟨E₀₂.symm v, E₀₃.injective ?_⟩
    have hn := coefficientModuleUnitExtCohomologyAddEquiv_naturality L X S.g 0
      (E₀₂.symm v)
    exact hn.trans ((congrArg ((largeCoefficientGlobalCohomology L X 0).map S.g)
      (E₀₂.apply_symm_apply v)).trans hv)
  constructor
  · apply (injective_iff_map_eq_zero (H.map S.f).hom.toAddMonoidHom).mpr
    intro y hy
    obtain ⟨x, rfl⟩ := E₁.surjective y
    have hx : x.comp (Ext.mk₀ S.f) (add_zero 1) = 0 := by
      apply E₂.injective
      exact (coefficientModuleUnitExtCohomologyAddEquiv_naturality L X S.f 1 x).trans
        (hy.trans (map_zero E₂).symm)
    obtain ⟨w, hw⟩ := Ext.covariant_sequence_exact₁ A hS x hx
      (by rfl : 0 + 1 = 1)
    obtain ⟨z, hz⟩ := h0ext w
    have hδ : w.comp hS.extClass (by rfl : 0 + 1 = 1) = 0 := by
      rw [← hz]
      simp only [Ext.comp_assoc_of_second_deg_zero,
        ShortComplex.ShortExact.comp_extClass, Ext.comp_zero]
    exact (congrArg E₁ (hw.symm.trans hδ)).trans (map_zero E₁)
  · intro y
    obtain ⟨x, rfl⟩ := E₂.surjective y
    letI : Subsingleton ((largeCoefficientGlobalCohomology L X 1).obj S.X₃) :=
      ModuleCat.subsingleton_of_isZero h1
    have hx : x.comp (Ext.mk₀ S.g) (add_zero 1) = 0 :=
      E₃.injective (Subsingleton.elim _ _)
    obtain ⟨z, hz⟩ := Ext.covariant_sequence_exact₂ A hS x hx
    refine ⟨E₁ z, ?_⟩
    exact (coefficientModuleUnitExtCohomologyAddEquiv_naturality L X S.f 1 z).symm.trans
      (congrArg E₂ hz)

/-- The inclusion map itself is the resulting linear equivalence. -/
def singlePointBoundaryHOneEquiv
    (h0 : Function.Surjective ((largeCoefficientGlobalCohomology L X 0).map S.g))
    (h1 : IsZero ((largeCoefficientGlobalCohomology L X 1).obj S.X₃)) :
    (largeCoefficientGlobalCohomology L X 1).obj S.X₁ ≃ₗ[L]
      (largeCoefficientGlobalCohomology L X 1).obj S.X₂ :=
  LinearEquiv.ofBijective ((largeCoefficientGlobalCohomology L X 1).map S.f).hom
    (singlePointBoundaryHOne_bijective L X S hS h0 h1)

end Ladic
