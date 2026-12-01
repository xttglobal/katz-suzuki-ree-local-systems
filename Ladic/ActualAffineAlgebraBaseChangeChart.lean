/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualAffineDualNumberBaseChangeChart

/-! Affine charts after arbitrary coefficient-algebra base change are
spectra of the tensor rings. The original scheme structural map defines
the coefficient algebra; pullback and Spec tensor isomorphisms prove the
chart identifications. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {W X : Scheme.{u}} (K B : Type u) [CommRing K] [CommRing B] [Algebra K B]
  (f : W ⟶ Spec (CommRingCat.of K))

def actualAffineAlgebraBaseChangeCoordinateIso [IsAffine W] :
    letI := actualAffineSchemeCoefficientAlgebra K f
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≅
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K (Γ(W, ⊤)))))
        (Spec.map (CommRingCat.ofHom (algebraMap K B))) := by
  letI := actualAffineSchemeCoefficientAlgebra K f
  exact asIso (pullback.map f _ _ _ W.isoSpec.hom (𝟙 _) (𝟙 _)
    ((Category.comp_id f).trans (actualAffineSchemeCoefficient_square K f).symm)
    (by rw [Category.comp_id, Category.id_comp]))

def actualAffineAlgebraBaseChangeChartIso [IsAffine W] :
    letI := actualAffineSchemeCoefficientAlgebra K f
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≅
      Spec (CommRingCat.of (B ⊗[K] Γ(W, ⊤))) := by
  letI := actualAffineSchemeCoefficientAlgebra K f
  exact actualAffineAlgebraBaseChangeCoordinateIso K B f ≪≫
    pullbackSymmetry _ _ ≪≫ pullbackSpecIso K B (Γ(W, ⊤))

def actualAlgebraGlobalAffineOpenChartIso
    (g : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := actualAffineSchemeCoefficientAlgebra K (U.ι ≫ g)
    (pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⁻¹ᵁ U).toScheme ≅
      Spec (CommRingCat.of (B ⊗[K] Γ(U.toScheme, ⊤))) := by
  letI := actualAffineSchemeCoefficientAlgebra K (U.ι ≫ g)
  letI : IsAffine U.toScheme := hU
  exact actualSchemePullbackOpenRestrictionIso g _ U ≪≫
    actualAffineAlgebraBaseChangeChartIso K B (U.ι ≫ g)

def actualAlgebraGlobalAffineOpenRingIso
    (g : X ⟶ Spec (CommRingCat.of K)) (U : X.Opens) (hU : IsAffineOpen U) :
    letI := actualAffineSchemeCoefficientAlgebra K (U.ι ≫ g)
    Γ((pullback.fst g (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⁻¹ᵁ U).toScheme, ⊤) ≅
      CommRingCat.of (B ⊗[K] Γ(U.toScheme, ⊤)) := by
  letI := actualAffineSchemeCoefficientAlgebra K (U.ι ≫ g)
  exact (Scheme.Γ.mapIso (actualAlgebraGlobalAffineOpenChartIso K B g U hU).op).symm ≪≫
    Scheme.ΓSpecIso _

end Ladic
