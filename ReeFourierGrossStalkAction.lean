/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossStalkTransport

/-! Naturality of the chosen compact comparison on the original stalk. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

private abbrev C (n ℓ : ℕ) [Fact ℓ.Prime] :=
  descendedFourierCoefficientCohomologySheaf F ℓ n 1
private abbrev V₀ (n : ℕ) (s : Kˣ) := (originalLocalFourierProductCover n s).left
private abbrev j (n : ℕ) (s : Kˣ) := originalGeometryFibreOpen n (s : K) s.ne_zero
private abbrev p (n : ℕ) (s : Kˣ) := gluedStructure n (s : K) s.ne_zero

theorem originalStalk_filling_action (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]
    [IsAlgClosed K] (s : Kˣ)
    (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ))
    (σ : Spec (.of K) ≅ Spec (.of K))
    (hb : σ.hom ≫ descendedPoint (F := F) n s = descendedPoint (F := F) n s)
    (a₀ : V₀ n s ≅ V₀ n s) (a : CompactPairAut (j n s))
    (ho : a₀.hom ≫ fillingOpen n s = fillingOpen n s ≫ a.affine.hom)
    (ht : a₀.hom ≫ localProductToTotal (F := F) n s = localProductToTotal (F := F) n s)
    (hp : a.proper.hom ≫ p n s = p n s ≫ σ.hom)
    : FillingCompatible (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s))
      (originalStalk_fillingIso (F := F) n ℓ s compare)
      (Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s) σ.hom hb)
      (fun z : originalCharacter n ℓ s => (z : CompactHOne (primeCoefficientField 3 ℓ) (j n s)))
      (compactHOneAction (primeCoefficientField 3 ℓ) a) :=
  fillingCompatible_viaCharacter (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s))
    (descendedFamilyCharacterIso (F := F) n ℓ) (rawStalk_fillingEquivariant (F := F) n ℓ s compare).choose
    (Suzuki.pointSectionsAction (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s) σ.hom hb)
    (fun z : originalCharacter n ℓ s => (z : CompactHOne (primeCoefficientField 3 ℓ) (j n s)))
    (compactHOneAction (primeCoefficientField 3 ℓ) a)
    ((rawStalk_fillingEquivariant (F := F) n ℓ s compare).choose_spec σ hb a₀ a ho ht hp)

end Ree.FourierGrossStalk
