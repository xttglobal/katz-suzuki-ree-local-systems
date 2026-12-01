/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EffectiveCartierDivisorData

/-! Restriction of the affine ideal sheaf along an open affine ring-map
morphism agrees with the mapped ring ideal. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem affineIdealSheaf_stalk_direct (R : CommRingCat.{u})
    (I : Ideal R) (P : PrimeSpectrum R) :
    idealSheafStalk (affineIdealSheaf R I) P =
      I.map ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ P trivial).hom := by
  rw [idealSheafStalk_eq_map_germ _ ⟨⊤, isAffineOpen_top (Spec R)⟩ P trivial,
    affineIdealSheaf_top, Ideal.map_map, ← CommRingCat.hom_comp]

theorem affineIdealSheaf_comap_Spec_open {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [IsOpenImmersion (Spec.map φ)] (I : Ideal R) :
    (affineIdealSheaf R I).comap (Spec.map φ) = affineIdealSheaf S (I.map φ.hom) := by
  apply idealSheafData_eq_of_stalks
  intro Q
  rw [← idealSheafStalk_comap_open, affineIdealSheaf_stalk_direct,
    affineIdealSheaf_stalk_direct, Ideal.map_map, Ideal.map_map,
    ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  rw [Category.assoc, Scheme.Hom.germ_stalkMap]
  rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality]
  simp only [Category.assoc, Scheme.Hom.preimage_top]

end Ladic
