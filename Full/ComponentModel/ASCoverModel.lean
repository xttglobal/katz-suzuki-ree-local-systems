/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASCover

/-! # The second Artin–Schreier level over the Artin–Schreier model

Specialisation of `ASCover.lean` to `X = asModel O p m F hF`, with `s = w` the infinity
coordinate. For `G : asAffineRing O p F`, `G' : asInfinityRing O p m F` and `M : ℕ` with

  `asInfinityOverlap hF G' = (asInfinityOverlap hF w)^{p M} · asAffineOverlap G`

(`hG`), `asCover … M G G' hG` is glued from `A[Y]/(Y^p − Y − G)` and
`B[V]/(V^p − w^{(p−1)M} V − G')` along `V = w^M Y`. It is finite over `asModel`
(`asCoverProjection_finite`), finite over `ℙ¹_O` (`asCoverToP1_finite`) and proper over `O`
(`asCoverStructure_proper`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (O : Type) [CommRing O] [Nontrivial O] (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])

/-- The affine coordinate `Z` on the affine chart. -/
def asAffineCoordinate : asAffineRing O p F := algebraMap O[X] (asAffineRing O p F) X

/-- The infinity coordinate `w` on the infinity chart. -/
def asInfinityCoordinate : asInfinityRing O p m F := algebraMap O[X] (asInfinityRing O p m F) X

variable {O p m F}

theorem asInfinityCoordinate_isUnit (hF : F.natDegree ≤ p * m) :
    IsUnit (asInfinityOverlap hF (asInfinityCoordinate O p m F)) := by
  letI := (asInfinityOverlap hF).toAlgebra
  letI := asInfinityOverlap_localization hF
  exact IsLocalization.Away.algebraMap_isUnit (algebraMap O[X] (asInfinityRing O p m F) X)

variable (O p m F) (hF : F.natDegree ≤ p * m) (M : ℕ) (G : asAffineRing O p F)
  (G' : asInfinityRing O p m F)
  (hG : asInfinityOverlap hF G' =
    asInfinityOverlap hF (asInfinityCoordinate O p m F) ^ (p * M) * asAffineOverlap G)

/-- **The second Artin–Schreier level over `asModel`.** -/
def asCover : Scheme :=
  coverScheme asAffineOverlap (asInfinityOverlap hF) (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG

/-- The affine chart `Spec A[Y]/(Y^p − Y − G)`, `A = asAffineRing O p F`. -/
def asCoverAffineChart :
    Spec (.of (coverARing p G)) ⟶ asCover O p m F hF M G G' hG :=
  coverAChart asAffineOverlap (asInfinityOverlap hF) (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG

/-- The infinity chart `Spec B[V]/(V^p − w^{(p−1)M} V − G')`, `B = asInfinityRing O p m F`. -/
def asCoverInfinityChart :
    Spec (.of (coverBRing p (asInfinityCoordinate O p m F) M G')) ⟶
      asCover O p m F hF M G G' hG :=
  coverBChart asAffineOverlap (asInfinityOverlap hF) (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG

/-- The overlap `Spec L[Y]/(Y^p − Y − G)` into the affine chart (`L = asOverlapRing O p F`). -/
abbrev asCoverToAffine := coverToA (asAffineOverlap (O := O) (p := p) (F := F)) p G

/-- The overlap into the infinity chart (`V ↦ w^M Y`). -/
abbrev asCoverToInfinity :=
  coverToB asAffineOverlap (asInfinityOverlap hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG

instance asCoverAffineChart_isOpenImmersion :
    IsOpenImmersion (asCoverAffineChart O p m F hF M G G' hG) :=
  coverAChart_open _ _ _ _ _ _ _ _ _ _ _ _ _

instance asCoverInfinityChart_isOpenImmersion :
    IsOpenImmersion (asCoverInfinityChart O p m F hF M G G' hG) :=
  coverBChart_open _ _ _ _ _ _ _ _ _ _ _ _ _

theorem asCoverCharts_cover (z : (asCover O p m F hF M G G' hG).carrier) :
    (∃ x, asCoverAffineChart O p m F hF M G G' hG x = z) ∨
      (∃ y, asCoverInfinityChart O p m F hF M G G' hG y = z) :=
  coverCharts_cover _ _ _ _ _ _ _ _ _ _ _ _ _ z

theorem asCoverCharts_agree :
    asCoverToAffine O p F G ≫ asCoverAffineChart O p m F hF M G G' hG =
      asCoverToInfinity O p m F hF M G G' hG ≫ asCoverInfinityChart O p m F hF M G G' hG :=
  coverCharts_agree _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **The projection `asCover → asModel`.** -/
def asCoverProjection : asCover O p m F hF M G G' hG ⟶ asModel O p m F hF :=
  coverProjection asAffineOverlap (asInfinityOverlap hF) (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG

@[simp] theorem asCoverAffineChart_projection :
    asCoverAffineChart O p m F hF M G G' hG ≫ asCoverProjection O p m F hF M G G' hG =
      coverAProjection p G ≫ asAffineChart O p m F hF :=
  coverAChart_projection _ _ _ _ _ _ _ _ _ _ _ _ _

@[simp] theorem asCoverInfinityChart_projection :
    asCoverInfinityChart O p m F hF M G G' hG ≫ asCoverProjection O p m F hF M G G' hG =
      coverBProjection p (asInfinityCoordinate O p m F) M G' ≫ asInfinityChart O p m F hF :=
  coverBChart_projection _ _ _ _ _ _ _ _ _ _ _ _ _

/-- **`asCover → asModel` is finite.** -/
instance asCoverProjection_finite : IsFinite (asCoverProjection O p m F hF M G G' hG) :=
  coverProjection_finite _ _ _ _ _ _ _ _ _ _ _ _ _

/-- `asCover → ℙ¹_O` is finite. -/
instance asCoverToP1_finite :
    IsFinite (asCoverProjection O p m F hF M G G' hG ≫ asProjection O p m F hF) :=
  inferInstance

/-- The structure map `asCover → Spec O`. -/
def asCoverStructure : asCover O p m F hF M G G' hG ⟶ Spec (.of O) :=
  asCoverProjection O p m F hF M G G' hG ≫ asStructure O p m F hF

/-- **`asCover → Spec O` is proper.** -/
instance asCoverStructure_proper : IsProper (asCoverStructure O p m F hF M G G' hG) := by
  unfold asCoverStructure
  infer_instance

@[simp] theorem asCoverAffineChart_structure :
    asCoverAffineChart O p m F hF M G G' hG ≫ asCoverStructure O p m F hF M G G' hG =
      coverAProjection p G ≫ asAffineStructure O p F := by
  rw [asCoverStructure, ← Category.assoc, asCoverAffineChart_projection, Category.assoc,
    asAffineChart_structure]

@[simp] theorem asCoverInfinityChart_structure :
    asCoverInfinityChart O p m F hF M G G' hG ≫ asCoverStructure O p m F hF M G G' hG =
      coverBProjection p (asInfinityCoordinate O p m F) M G' ≫ asInfinityStructure O p m F := by
  rw [asCoverStructure, ← Category.assoc, asCoverInfinityChart_projection, Category.assoc,
    asInfinityChart_structure]

end Katz.ComponentModel

#print axioms Katz.ComponentModel.coverProjection_finite
#print axioms Katz.ComponentModel.asCoverProjection_finite
#print axioms Katz.ComponentModel.asCoverToP1_finite
#print axioms Katz.ComponentModel.asCoverStructure_proper
