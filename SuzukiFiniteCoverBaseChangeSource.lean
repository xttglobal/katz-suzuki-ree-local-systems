/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiFiniteCoverStalk
import ReeCohomologyCoverBaseChange
import Ladic.CoefficientOpenPullback
import Ladic.CoefficientPullbackIdentity

/-! The simultaneous semilinear and deck comparisons for the Suzuki
family specialize the unprojected finite-cover theorem on the entire
integration line. -/
noncomputable section
namespace Suzuki.FiniteCoverStalk
open CategoryTheory AlgebraicGeometry Ladic Polynomial Katz.CoverCharacter
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000

private def openExtensionIdentity (X : Scheme.{0}) (E : Type) [Field E]
    [TopologicalSpace E] [IsTopologicalRing E] :
    largeCoefficientOpenExtension E (𝟙 X) ≅ 𝟭 _ :=
  Adjunction.leftAdjointUniq
    ((largeCoefficientOpenExtensionPullbackAdjunction E (𝟙 X)).ofNatIsoRight
      (largeCoefficientPullbackIdentityIso X E)) Adjunction.id

theorem finiteCoverBaseChange (ℓ : ℕ) [Fact ℓ.Prime]
    (bc : FiniteCoverCompactBaseChange ℓ (fourthCoefficientField ℓ)) : FiniteCoverBaseChange ℓ := by
  intro k F _ _ _ _ _ hℓ U _ _ b V P u j _ p _ cart
  letI : NeZero (ℓ : k) := ⟨fun h => hℓ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : ℓ.Prime)).mp
    ((CharP.cast_eq_zero_iff k 2 ℓ).mp h)).symm⟩
  letI : NeZero (ℓ : F) := ⟨fun h => hℓ ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (Fact.out : ℓ.Prime)).mp
    ((CharP.cast_eq_zero_iff F 2 ℓ).mp h)).symm⟩
  let E := fourthCoefficientField ℓ
  let X := Spec (.of k[X][X])
  let Q := relativeCompactificationCohomologyFunctor E (actualAiryProjection (K := k)) actualAiryCompactification 1
  let S := pointSections E b
  let L := coefficientModuleLiftFunctor X E
  let M := coveringModule (coefficientRing X E) U
  let θ := (openExtensionIdentity X E).symm
  let cIso := Q.mapIso (θ.app (L.obj M))
  obtain ⟨e, deck, field⟩ := bc.compare (F := k) (𝟙 X) actualAiryProjection
    actualAiryCompactification U b u j p ((congrArg
      (fun m : X ⟶ Spec (.of k[X]) => IsPullback u (j ≫ p) (U.hom ≫ m) b)
      (Category.id_comp (actualAiryProjection (K := k)))).mpr cart)
  refine ⟨(S.mapIso cIso).toLinearEquiv.trans e, ?_, ?_⟩
  · intro g hg a hu hp x
    refine (congrArg e (ConcreteCategory.congr_hom ((pointSectionsAction E b g.hom hg).naturality cIso.hom).symm x)).trans
      (field g hg a hu hp _)
  · intro d a hu hp x
    let f := L.map (coveringMap (coefficientRing X E) U d.hom)
    have h' := congrArg (Q ⋙ S).map (θ.hom.naturality f)
    simp only [Functor.map_comp, Functor.comp_map, Functor.id_map] at h'
    refine (congrArg e (ConcreteCategory.congr_hom h' x)).trans (deck d.symm a hu ?_ _)
    rw [← Category.assoc, a.square, Category.assoc, hp]

end Suzuki.FiniteCoverStalk
