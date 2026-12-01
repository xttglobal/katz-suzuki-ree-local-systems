/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossComparison
import ReeStalkCharacterTransport

/-! Apply relative proper base change to the initial Ree tensor and the
local curve. All transport takes place on the geometric stalk. A
semilinear lift is used by its commuting scheme diagram. -/

noncomputable section
namespace Ree.FourierGrossStalk
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 400000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

private abbrev A := LaurentPolynomial F

private abbrev relC (n ℓ : ℕ) [Fact ℓ.Prime] :=
  relativeCharacter (primeCoefficientField 3 ℓ) (multiplicativeLineInclusion (A (F := F)))
    (descendedProjection (F := F)) (affineLineCompactification (A (F := F)))
    (descendedProductDeck (F := F) n) (originalFourierProductCharacter ℓ)

private abbrev fourierStalkProductIso (n ℓ : ℕ) [Fact ℓ.Prime] (s : Kˣ) :
    originalStalk (F := F) n ℓ s ≃ₗ[primeCoefficientField 3 ℓ]
      (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s)).obj
        (relC (F := F) n ℓ) :=
  ((Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s)).mapIso
      (descendedFamilyCharacterIso (F := F) n ℓ)).toLinearEquiv

omit [CharP K 3] in
/-- The character isomorphism of the original Fourier stalk is natural for
the geometric-point action. This is the morphism-level square. -/
theorem fourierStalkProductIso_naturality (n ℓ : ℕ) [Fact ℓ.Prime] (s : Kˣ)
    (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s) :
    let E := primeCoefficientField 3 ℓ
    let b := descendedPoint (F := F) n s
    let a := Suzuki.pointSectionsAction E b σ.hom hb
    let f := (Suzuki.pointSections E b).map (descendedFamilyCharacterIso (F := F) n ℓ).hom
    a.app (descendedFourierCoefficientCohomologySheaf F ℓ n 1) ≫ f =
      f ≫ a.app (relC (F := F) n ℓ) :=
  ((Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ)
    (descendedPoint (F := F) n s) σ.hom hb).naturality
      (descendedFamilyCharacterIso (F := F) n ℓ).hom).symm

/-- Compact base change and filling at zero on the original Fourier stalk. -/
def originalStalk_fillingIso (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]
    [IsAlgClosed K] (s : Kˣ)
    (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ)) :
    originalStalk (F := F) n ℓ s ≃ₗ[primeCoefficientField 3 ℓ] originalCharacter n ℓ s :=
  viaCharacter (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s))
    (descendedFamilyCharacterIso (F := F) n ℓ) (rawStalk_fillingEquivariant (F := F) n ℓ s compare).choose

theorem originalStalk_fillingIso_apply (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]
    [IsAlgClosed K] (s : Kˣ)
    (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ))
    (x : originalStalk (F := F) n ℓ s) :
    originalStalk_fillingIso (F := F) n ℓ s compare x =
      (rawStalk_fillingEquivariant (F := F) n ℓ s compare).choose
        (((Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s)).map
          (descendedFamilyCharacterIso (F := F) n ℓ).hom) x) := rfl

omit [CharP K 3] in
theorem fourierStalkProduct_pointwise (n ℓ : ℕ) [Fact ℓ.Prime] (s : Kˣ)
    (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s) :
    SectionsCommute (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s))
      (descendedFamilyCharacterIso (F := F) n ℓ)
      (Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s) σ.hom hb) :=
  sectionsCommute _ _ _

end Ree.FourierGrossStalk
