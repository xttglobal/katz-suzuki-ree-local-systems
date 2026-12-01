/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.NormalizationDifferentLengthTower
public import Ladic.SchemeStalkRamification

/-! The different length tower relation uses the Borel scheme map at the
original source point, including its intrinsic stalk ramification index. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

universe u

private theorem algebraChart_stalk_index {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (Q : PrimeSpectrum B) :
    Ladic.schemeStalkRamificationIndex f (i Q) = Q.asIdeal.ramificationIdx A :=
  (Ladic.schemeStalkRamificationIndex_chart f _ i j h Q).trans
    (Ladic.schemeStalkRamificationIndex_Spec (CommRingCat.ofHom (algebraMap A B)) Q)

private theorem algebraChart_prime_image {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {X Y : Scheme.{u}} (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    (h : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (Q : PrimeSpectrum B) :
    j ⟨Q.asIdeal.under A, inferInstance⟩ = f (i Q) := by
  have hp : Spec.map (CommRingCat.ofHom (algebraMap A B)) Q =
      (⟨Q.asIdeal.under A, inferInstance⟩ : PrimeSpectrum A) := rfl
  have hh := congrArg (fun g => g Q) h
  simpa only [Scheme.Hom.comp_apply, hp] using hh.symm

theorem reeNormalizationTower_prime_image (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientNormalization n)) :
    reeIntermediateNormalizationChart n
        ⟨Q.asIdeal.under (reeIntermediateNormalization n), inferInstance⟩ =
      gluedCoverMap n (reeQuotientNormalizationChart n Q) :=
  algebraChart_prime_image (gluedCoverMap n) (reeQuotientNormalizationChart n)
    (reeIntermediateNormalizationChart n) (reeNormalizationTowerChart_factor n).symm Q

theorem reeInverseNormalizationTower_prime_image (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    reeIntermediateInverseNormalizationChart n
        ⟨Q.asIdeal.under (reeIntermediateInverseNormalization n), inferInstance⟩ =
      gluedCoverMap n (reeQuotientInverseNormalizationChart n Q) :=
  algebraChart_prime_image (gluedCoverMap n) (reeQuotientInverseNormalizationChart n)
    (reeIntermediateInverseNormalizationChart n) (reeInverseNormalizationTowerChart_factor n).symm Q

theorem reeNormalizationTower_stalk_index (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientNormalization n)) :
    Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientNormalizationChart n Q) =
      Q.asIdeal.ramificationIdx (reeIntermediateNormalization n) :=
  algebraChart_stalk_index (gluedCoverMap n) (reeQuotientNormalizationChart n)
    (reeIntermediateNormalizationChart n) (reeNormalizationTowerChart_factor n).symm Q

theorem reeInverseNormalizationTower_stalk_index (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientInverseNormalization n)) :
    Ladic.schemeStalkRamificationIndex (gluedCoverMap n) (reeQuotientInverseNormalizationChart n Q) =
      Q.asIdeal.ramificationIdx (reeIntermediateInverseNormalization n) :=
  algebraChart_stalk_index (gluedCoverMap n) (reeQuotientInverseNormalizationChart n)
    (reeIntermediateInverseNormalizationChart n) (reeInverseNormalizationTowerChart_factor n).symm Q

private theorem nativeLength_replace_point_index {a b c d : ℕ∞} {e e' : ℕ}
    (h : a = b + e*c) (he : e' = e) (hc : c = d) : a = b + e'*d := by
  rw [he, ← hc]
  exact h

theorem reeNormalizationTower_actualGlobalDifferent_length (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientNormalization n)) (hQ : Q.asIdeal ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientPolynomialRing n) (reeQuotientNormalization n) Q.asIdeal =
      Ladic.localizedDifferentLength (reeIntermediateNormalization n) (reeQuotientNormalization n) Q.asIdeal +
        (Ladic.schemeStalkRamificationIndex (gluedCoverMap n)
          (reeQuotientNormalizationChart n Q) : ℕ∞) *
          reeIntermediateDifferentIdealSheafLength n
            (gluedCoverMap n (reeQuotientNormalizationChart n Q)) :=
  nativeLength_replace_point_index (reeNormalizationTower_globalDifferent_length n Q.asIdeal hQ)
    (reeNormalizationTower_stalk_index n Q)
    (congrArg (reeIntermediateDifferentIdealSheafLength n) (reeNormalizationTower_prime_image n Q))

theorem reeInverseNormalizationTower_actualGlobalDifferent_length (n : ℕ)
    (Q : PrimeSpectrum (reeQuotientInverseNormalization n)) (hQ : Q.asIdeal ≠ ⊥) :
    Ladic.localizedDifferentLength (reeQuotientInversePolynomialRing n)
        (reeQuotientInverseNormalization n) Q.asIdeal =
      Ladic.localizedDifferentLength (reeIntermediateInverseNormalization n)
          (reeQuotientInverseNormalization n) Q.asIdeal +
        (Ladic.schemeStalkRamificationIndex (gluedCoverMap n)
          (reeQuotientInverseNormalizationChart n Q) : ℕ∞) *
          reeIntermediateDifferentIdealSheafLength n
            (gluedCoverMap n (reeQuotientInverseNormalizationChart n Q)) :=
  nativeLength_replace_point_index (reeInverseNormalizationTower_globalDifferent_length n Q.asIdeal hQ)
    (reeInverseNormalizationTower_stalk_index n Q)
    (congrArg (reeIntermediateDifferentIdealSheafLength n) (reeInverseNormalizationTower_prime_image n Q))

end Ree.RationalEquationField
