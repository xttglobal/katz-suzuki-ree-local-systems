/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AffineNativePicardClassification
import Ladic.NativeGeometricPicardCore
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-! Geometric lines on spectra of gcd domains are trivial. The real
affine algebraization is used, followed by the ring Picard/class-group
theorem. In particular this supplies the two polynomial charts of the
rational base. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

theorem nativeAffineGeometricLine_trivial_of_ringPicard_subsingleton
    (R : Type u) [CommRing R] [Subsingleton (CommRing.Pic R)]
    (L : NativeGeometricLine (Spec (CommRingCat.of R))) :
    Nonempty (L.val ≅ SheafOfModules.unit (Spec (CommRingCat.of R)).ringCatSheaf) := by
  obtain ⟨q, hq, hI⟩ := L.property
  obtain ⟨p, ⟨e⟩, _⟩ := nativeAffineLine_existsUnique_picard R L.val q hq hI
  obtain ⟨ep⟩ := (Module.Invertible.free_iff_linearEquiv (R := R) (M := p)).mp
    (inferInstance : Module.Free R p)
  exact ⟨e.symm ≪≫ (tilde.functor (CommRingCat.of R)).mapIso ep.toModuleIso ≪≫ tildeSelf⟩

theorem nativeAffineGeometricPicard_subsingleton_of_ringPicard_subsingleton
    (R : Type u) [CommRing R] [Subsingleton (CommRing.Pic R)] :
    Subsingleton (NativeGeometricPicard (Spec (CommRingCat.of R))) := by
  have hz : ∀ x : NativeGeometricPicard (Spec (CommRingCat.of R)), x = 0 := by
    intro x
    refine Quotient.inductionOn x (fun L => ?_)
    exact (nativeGeometricPicardMk_eq_iff _ L (nativeGeometricLineUnit _)).mpr
      (nativeAffineGeometricLine_trivial_of_ringPicard_subsingleton R L)
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

theorem nativeAffineGCDGeometricPicard_subsingleton
    (R : Type u) [CommRing R] [IsDomain R] [IsGCDMonoid R] :
    Subsingleton (NativeGeometricPicard (Spec (CommRingCat.of R))) :=
  nativeAffineGeometricPicard_subsingleton_of_ringPicard_subsingleton R

theorem nativeAffinePolynomialGeometricLine_trivial
    (K : Type u) [Field K]
    (L : NativeGeometricLine (Spec (CommRingCat.of (Polynomial K)))) :
    Nonempty (L.val ≅ SheafOfModules.unit
      (Spec (CommRingCat.of (Polynomial K))).ringCatSheaf) :=
  nativeAffineGeometricLine_trivial_of_ringPicard_subsingleton (Polynomial K) L

end Ladic
