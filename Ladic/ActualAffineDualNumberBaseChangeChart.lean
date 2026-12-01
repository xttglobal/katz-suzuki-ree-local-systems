/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualDualNumberAffineReductionCoordinates
import Ladic.ActualSchemePullbackOpenRestriction

/-! Dual-number base change of an arbitrary affine chart is Spec of the
dual ring of that chart's original global sections. The coefficient action
is defined first by the structural map. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {W X : Scheme.{u}} (K : Type u) [CommRing K]
  (f : W ⟶ Spec (CommRingCat.of K))

@[reducible] def actualAffineSchemeCoefficientAlgebra : Algebra K (Γ(W, ⊤)) :=
  (((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop).hom).toAlgebra

theorem actualAffineSchemeCoefficient_square [IsAffine W] :
    letI := actualAffineSchemeCoefficientAlgebra K f
    W.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Γ(W, ⊤)))) = f := by
  letI := actualAffineSchemeCoefficientAlgebra K f
  calc
    _ = (W.isoSpec.hom ≫ Spec.map f.appTop) ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv := by
      rw [Category.assoc, ← Spec.map_comp]
      rfl
    _ = (f ≫ (Spec (CommRingCat.of K)).isoSpec.hom) ≫
        Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv :=
      congrArg (fun a => a ≫ Spec.map (Scheme.ΓSpecIso (CommRingCat.of K)).inv)
        (Scheme.isoSpec_hom_naturality f)
    _ = f := by
      rw [Scheme.isoSpec_Spec_hom, Category.assoc, ← Spec.map_comp,
        Iso.inv_hom_id, Spec.map_id, Category.comp_id]

def actualAffineDualNumberBaseChangeCoordinateIso [IsAffine W] :
    letI := actualAffineSchemeCoefficientAlgebra K f
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K (Γ(W, ⊤)))))
        (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) := by
  letI := actualAffineSchemeCoefficientAlgebra K f
  exact asIso (pullback.map f _ _ _ W.isoSpec.hom (𝟙 _) (𝟙 _)
    ((Category.comp_id f).trans (actualAffineSchemeCoefficient_square K f).symm)
    (by rw [Category.comp_id, Category.id_comp]))

def actualAffineDualNumberBaseChangeChartIso [IsAffine W] :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) ≅
      Spec (CommRingCat.of (DualNumber (Γ(W, ⊤)))) := by
  letI := actualAffineSchemeCoefficientAlgebra K f
  exact actualAffineDualNumberBaseChangeCoordinateIso K f ≪≫
    actualDualNumberSchemeBaseChangeIso K (Γ(W, ⊤))

def actualDualNumberGlobalAffineOpenChartIso
    (g : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) (hU : IsAffineOpen U) :
    (pullback.fst g (Spec.map (CommRingCat.ofHom
      (algebraMap K (DualNumber K)))) ⁻¹ᵁ U).toScheme ≅
        Spec (CommRingCat.of (DualNumber (Γ(U.toScheme, ⊤)))) := by
  letI : IsAffine U.toScheme := hU
  exact actualSchemePullbackOpenRestrictionIso g _ U ≪≫
    actualAffineDualNumberBaseChangeChartIso K (U.ι ≫ g)

end Ladic
