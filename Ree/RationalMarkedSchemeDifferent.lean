/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalMarkedKaehler
public import Ree.RationalMarkedStalk
public import Ladic.SchemeLocalizationStalkMap
public import Ladic.LocalSpecDifferentialComparison
public import Ladic.DvrIdealQuotientLength

/-! The computed marked Borel different exponent is the differential length
of the original glued-cover stalk map. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance markedBorel_algebraMap_local (n : ℕ) :
    IsLocalHom (algebraMap (baseValuationRing n) (valuationRing n)) := by
  letI : FaithfulSMul (baseValuationRing n) (valuationRing n) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (localBaseMap_injective n)
  exact Algebra.IsIntegral.isLocalHom _ _

theorem localCover_marked_closedPoint (n : ℕ) :
    localCover n (IsLocalRing.closedPoint (valuationRing n)) =
      IsLocalRing.closedPoint (baseValuationRing n) :=
  IsLocalRing.comap_closedPoint (algebraMap (baseValuationRing n) (valuationRing n))

instance localToAffine_marked_stalk_isIso (n : ℕ) :
    IsIso ((localToAffine n).stalkMap (IsLocalRing.closedPoint (valuationRing n))) :=
  Ladic.localizedStalkMap_closedPoint_isIso (.of (affineNormalization n)) (.of (valuationRing n))
    (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)

instance localBaseToAffine_marked_stalk_isIso (n : ℕ) :
    IsIso ((localBaseToAffine n).stalkMap (IsLocalRing.closedPoint (baseValuationRing n))) :=
  Ladic.localizedStalkMap_closedPoint_isIso (.of (PolynomialBase n)) (.of (baseValuationRing n))
    (basePrime n).asIdeal.primeCompl

theorem markedLocalCover_differential_length (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (localCover n)
      (IsLocalRing.closedPoint (valuationRing n)) = (markedDifferentExponent n : ℕ∞) :=
  (Ladic.schemeStalkDifferentialLength_localAlgebra
    (baseValuationRing n) (valuationRing n)).trans
      (markedKaehler_length n)

theorem markedAffineCover_differential_length (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (affineCoverMap n) (markedAffinePoint n) =
      (markedDifferentExponent n : ℕ∞) := by
  haveI : IsIso ((localBaseToAffine n).stalkMap
      (localCover n (IsLocalRing.closedPoint (valuationRing n)))) := by
    rw [localCover_marked_closedPoint]
    infer_instance
  exact (Ladic.schemeStalkDifferentialLength_square_stalkIsos
    (affineCoverMap n) (localCover n) (localToAffine n) (localBaseToAffine n)
    (affineCoverMap_localization n).w (IsLocalRing.closedPoint (valuationRing n))).trans
      (markedLocalCover_differential_length n)

theorem markedGluedCover_differential_length (n : ℕ) :
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n) (markedPoint n) =
      (markedDifferentExponent n : ℕ∞) :=
  (Ladic.schemeStalkDifferentialLength_chart (gluedCoverMap n) (affineCoverMap n)
    (affineToGlued n) (affineBaseToGlued n) (affineToGlued_cover n) (markedAffinePoint n)).trans
      (markedAffineCover_differential_length n)

/-- The geometric stalk equivalence is the canonical map to the local ring. -/
theorem markedStalkEquiv_eq_closedPointTo (n : ℕ) :
    CommRingCat.ofHom (markedStalkEquiv n).toRingHom =
      Scheme.stalkClosedPointTo (localToAffine n ≫ affineToGlued n) := by
  rw [Scheme.stalkClosedPointTo_comp]
  have hl : Scheme.stalkClosedPointTo (localToAffine n) =
      CommRingCat.ofHom (markedAffineStalkEquiv n).toRingHom :=
    Ladic.localizedStalkClosedPointTo_eq (.of (affineNormalization n)) (.of (valuationRing n))
      (Algebra.algebraMapSubmonoid (affineNormalization n) (basePrime n).asIdeal.primeCompl)
  rw [hl]
  rfl

/-- The intrinsic annihilator at the original marked point is the already computed different. -/
theorem markedGluedCover_annihilator (n : ℕ) :
    (Ladic.schemeStalkKaehlerAnnihilator (gluedCoverMap n) (markedPoint n)).map
      (markedStalkEquiv n).toRingHom =
        differentIdeal (baseValuationRing n) (valuationRing n) := by
  let i := localToAffine n ≫ affineToGlued n
  let j := localBaseToAffine n ≫ affineBaseToGlued n
  haveI : IsIso (i.stalkMap (IsLocalRing.closedPoint (valuationRing n))) := by
    dsimp [i]
    rw [Scheme.Hom.stalkMap_comp]
    infer_instance
  haveI : IsIso (j.stalkMap
      (Spec.map (CommRingCat.ofHom (algebraMap (baseValuationRing n) (valuationRing n)))
        (IsLocalRing.closedPoint (valuationRing n)))) := by
    change IsIso (j.stalkMap (localCover n (IsLocalRing.closedPoint (valuationRing n))))
    rw [localCover_marked_closedPoint]
    dsimp [j]
    rw [Scheme.Hom.stalkMap_comp]
    infer_instance
  have hs : i ≫ gluedCoverMap n = localCover n ≫ j := by
    dsimp [i, j]
    rw [Category.assoc, affineToGlued_cover, ← Category.assoc,
      (affineCoverMap_localization n).w, Category.assoc]
  have he := Ladic.schemeStalkKaehlerAnnihilator_square_localAlgebra
    (baseValuationRing n) (valuationRing n) (gluedCoverMap n) i j hs
  have hm : (markedStalkEquiv n).toRingHom = (Scheme.stalkClosedPointTo i).hom :=
    congrArg CommRingCat.Hom.hom (markedStalkEquiv_eq_closedPointTo n)
  rw [hm]
  exact he.trans (markedDifferent_eq_kaehler_annihilator n).symm

/-- The original stalk's intrinsic annihilator quotient has the classical different length. -/
theorem markedGluedCover_annihilator_quotient_length (n : ℕ) :
    Module.length ((gluedScheme n).presheaf.stalk (markedPoint n))
      (((gluedScheme n).presheaf.stalk (markedPoint n)) ⧸
        Ladic.schemeStalkKaehlerAnnihilator (gluedCoverMap n) (markedPoint n)) =
          (markedDifferentExponent n : ℕ∞) := by
  rw [← Ladic.ringEquiv_ideal_quotient_length (markedStalkEquiv n)]
  change Module.length (valuationRing n) ((valuationRing n) ⧸
    (Ladic.schemeStalkKaehlerAnnihilator (gluedCoverMap n) (markedPoint n)).map
      (markedStalkEquiv n).toRingHom) = _
  rw [markedGluedCover_annihilator, markedDifferent_eq_maximalIdeal_pow,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]

/-- The intrinsic ideal at the original scheme point is exactly the stated power. -/
theorem markedGluedCover_annihilator_pow (n : ℕ) :
    Ladic.schemeStalkKaehlerAnnihilator (gluedCoverMap n) (markedPoint n) =
      IsLocalRing.maximalIdeal ((gluedScheme n).presheaf.stalk (markedPoint n)) ^
        markedDifferentExponent n :=
  Ladic.dvr_ideal_eq_pow_of_quotient_length _ _
    (markedGluedCover_annihilator_quotient_length n)

end Ree.RationalEquationField
