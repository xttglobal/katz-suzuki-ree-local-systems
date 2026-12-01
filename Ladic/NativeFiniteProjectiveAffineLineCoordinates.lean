/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AffineNativePicardClassification
import Ladic.NativeGeometricPicardCore
import Ladic.FiniteFlatAlgebraInvertibleModuleFiniteness
import Ladic.FiniteProjectiveSplitCoordinates

/-! Finite split coordinates for a line on a finite projective affine
cover. Its algebraic module and its original tilde comparison are
constructed. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
universe u
variable (S : Type u) [CommRing S]

theorem nativeAffineLineCoordinateModule_exists
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) :
    ∃ p : CommRing.Pic S, Nonempty
      (tilde (R := CommRingCat.of S) (ModuleCat.of S p) ≅ L.val) := by
  obtain ⟨q, hq, hI⟩ := L.property
  obtain ⟨p, hp, _⟩ := nativeAffineLine_existsUnique_picard S L.val q hq hI
  exact ⟨p, hp⟩

def nativeAffineLineCoordinateModule
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) : CommRing.Pic S :=
  Classical.choose (nativeAffineLineCoordinateModule_exists S L)

def nativeAffineLineCoordinateModuleIso
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) :
    tilde (R := CommRingCat.of S) (ModuleCat.of S (nativeAffineLineCoordinateModule S L)) ≅
      L.val :=
  Classical.choice (Classical.choose_spec (nativeAffineLineCoordinateModule_exists S L))

variable (R : Type u) [CommRing R] [Algebra R S]
  [Module.Finite R S] [Module.Projective R S]

def nativeFiniteProjectiveAffineLineCoordinates
    (L : NativeGeometricLine (Spec (CommRingCat.of S))) :
    letI := Module.compHom (nativeAffineLineCoordinateModule S L) (algebraMap R S)
    FiniteProjectiveSplitCoordinates R (nativeAffineLineCoordinateModule S L) := by
  let M := nativeAffineLineCoordinateModule S L
  letI : Module R M := Module.compHom M (algebraMap R S)
  letI : IsScalarTower R S M := IsScalarTower.of_algebraMap_smul fun r x => rfl
  letI : Module.Finite R M := finiteFlatAlgebraInvertibleModule_finite (B := R) (Q := S)
  letI : Module.Projective R M := finiteFlatAlgebraInvertibleModule_projective (B := R) (Q := S)
  exact finiteProjectiveSplitCoordinates R M

end Ladic
