/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EffectiveCartierDivisorData
import Ladic.OpenIdealSheafGluing

/-! The scheme kernel of the affine quotient map is its original ring
ideal sheaf. Extension across an open inclusion restricts back to that
very ideal, retaining the Spec global-section maps. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
variable {R : Type} [CommRing R] (I : Ideal R)

theorem nativeAffineQuotient_kernel_ideal :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))).ker =
      affineIdealSheaf (CommRingCat.of R) I := by
  rw [Scheme.ker_of_isAffine]
  unfold affineIdealSheaf
  congr 1
  let φ : CommRingCat.of R ⟶ CommRingCat.of (R ⧸ I) :=
    CommRingCat.ofHom (Ideal.Quotient.mk I)
  rw [← RingHom.ker_equiv_comp (Spec.map φ).appTop.hom
    (Scheme.ΓSpecIso (CommRingCat.of (R ⧸ I))).commRingCatIsoToRingEquiv]
  rw [RingEquiv.toRingHom_eq_coe, Iso.commRingCatIsoToRingEquiv_toRingHom,
    ← CommRingCat.hom_comp, Scheme.ΓSpecIso_naturality,
    CommRingCat.hom_comp, ← RingHom.comap_ker]
  have hk : RingHom.ker φ.hom = I := Ideal.mk_ker
  exact (congrArg (Ideal.comap (Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom) hk).trans
    (Ideal.comap_symm (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.symm)

theorem nativeAffineQuotient_kernel_extension_restrict {X : Scheme}
    (j : Spec (CommRingCat.of R) ⟶ X) [IsOpenImmersion j] [QuasiCompact j] :
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ j).ker.comap j =
      affineIdealSheaf (CommRingCat.of R) I := by
  rw [Scheme.Hom.ker_comp, openIdealSheaf_comap_map, nativeAffineQuotient_kernel_ideal]

end Ladic
