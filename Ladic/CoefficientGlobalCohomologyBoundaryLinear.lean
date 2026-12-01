/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientGlobalCohomologyExactSequence
import Ladic.SheafCohomologyBoundaryNaturality
import Ladic.CoefficientGlobalCohomologyScalarNaturality
import Ladic.AdditiveBoundaryScalarTransport

/-! The connecting map of the continuous-coefficient RΓ exact sequence is
linear for the ModuleCat scalar action. Coefficient scalar endomorphisms,
Ext naturality and the accepted natural scalar comparison prove this;
scalar compatibility is. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  coefficientGlobalCohomologyExtAddEquiv
variable (L : Type) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] (X : Scheme.{0})
  (S : ShortComplex (SheafOfModules.{1} (largeCoefficientRing X L)))
  (hS : S.ShortExact)

theorem coefficientGlobalCohomologyBoundary_smul (i : ℕ) (a : L)
    (x : (largeCoefficientGlobalCohomology L X i).obj S.X₃) :
    coefficientGlobalCohomologyBoundary L X S hS i (a • x) =
      a • coefficientGlobalCohomologyBoundary L X S hS i x := by
  let U := SheafOfModules.toSheaf (largeCoefficientRing X L)
  let T : ShortComplex (Sheaf (ProEt.topology X) Ab.{1}) := S.map U
  let ht : T.ShortExact := (moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS
  let A : ModuleCat.{1} L := (largeCoefficientGlobalCohomology L X i).obj S.X₃
  let B : ModuleCat.{1} L := (largeCoefficientGlobalCohomology L X (i+1)).obj S.X₁
  let e₃ : A ≃+ T.X₃.H i := coefficientGlobalCohomologyExtAddEquiv L X S.X₃ i
  let e₁ : B ≃+ T.X₁.H (i+1) := coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (i+1)
  let δ : T.X₃.H i →+ T.X₁.H (i+1) := sheafCohomologyBoundary T ht i
  let q : T ⟶ T := coefficientGlobalScalarSequenceEnd L X S a
  have hδ := sheafCohomologyBoundary_end_naturality T ht q i
  change ∀ z, δ (Sheaf.H.map (coefficientGlobalScalarSequenceEnd L X S a).τ₃ i z) =
    Sheaf.H.map (coefficientGlobalScalarSequenceEnd L X S a).τ₁ (i+1) (δ z) at hδ
  rw [coefficientGlobalScalarSequenceEnd_τ₃, coefficientGlobalScalarSequenceEnd_τ₁] at hδ
  have hscalar :
      (e₁.symm.toAddMonoidHom.comp (δ.comp e₃.toAddMonoidHom)) (a • x) =
        a • (e₁.symm.toAddMonoidHom.comp (δ.comp e₃.toAddMonoidHom)) x :=
    additiveBoundaryScalarTransport (L := L) e₃ e₁ δ a
      (Sheaf.H.map (U.map (continuousCoefficientModuleScalarEnd L X a S.X₃)) i)
      (Sheaf.H.map (U.map (continuousCoefficientModuleScalarEnd L X a S.X₁)) (i+1))
      (coefficientGlobalCohomologyExtAddEquiv_smul L X a S.X₃ i)
      (coefficientGlobalCohomologyExtAddEquiv_smul L X a S.X₁ (i+1))
      hδ x
  change (e₁.symm.toAddMonoidHom.comp (δ.comp e₃.toAddMonoidHom)) (a • x) =
    a • (e₁.symm.toAddMonoidHom.comp (δ.comp e₃.toAddMonoidHom)) x
  exact hscalar

def coefficientGlobalCohomologyBoundaryLinearMap (i : ℕ) :
    (largeCoefficientGlobalCohomology L X i).obj S.X₃ →ₗ[L]
      (largeCoefficientGlobalCohomology L X (i+1)).obj S.X₁ :=
  additiveHomLinearOfSmul (L := L)
    (A := (largeCoefficientGlobalCohomology L X i).obj S.X₃)
    (B := (largeCoefficientGlobalCohomology L X (i+1)).obj S.X₁)
    (coefficientGlobalCohomologyBoundary L X S hS i)
    (fun a x => coefficientGlobalCohomologyBoundary_smul L X S hS i a x)

end Ladic
