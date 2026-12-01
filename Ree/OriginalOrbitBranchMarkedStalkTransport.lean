/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalReeOrbitSumTameValue
import Ree.ActualFullQuotientMarkedStalkRingCompletion
import Ladic.SchemeStalkAction

/-! The tau-beta normalization transports the marked local ring to the
canonical infinity local ring. Its maximal-ideal-adic completion retains
the original Laurent embedding, rather than replacing the original
marked stalk with a coordinate-chosen valuation ring. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Topology
set_option autoImplicit false

local instance normalizedInfinityStalkWithIdeal (n : ℕ) :
    WithIdeal ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :=
  ⟨IsLocalRing.maximalIdeal _⟩

local instance normalizedOriginalStalkWithIdeal (n : ℕ) :
    WithIdeal ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) :=
  ⟨IsLocalRing.maximalIdeal _⟩

def originalOrbitMarkedStalkRingEquiv {n : ℕ} (hn : 1 ≤ n) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) ≃+*
      (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) :=
  (asIso (Ladic.stalkMapAt (originalOrbitBranchNormalizedCurve hn).hom
    (reeQuotientCurve n (markedPoint n)) (baseInfinityPoint n)
    (originalOrbitBranchNormalizedCurve_wild hn))).commRingCatIsoToRingEquiv

theorem originalOrbitMarkedStalkRingEquiv_maximalIdeal {n : ℕ} (hn : 1 ≤ n) :
    (IsLocalRing.maximalIdeal
      ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n))).map
      (originalOrbitMarkedStalkRingEquiv hn).toRingHom =
    IsLocalRing.maximalIdeal ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) :=
  IsLocalRing.map_ringEquiv_maximalIdeal (originalOrbitMarkedStalkRingEquiv hn)

def originalOrbitMarkedStalkAdicUniformEquiv {n : ℕ} (hn : 1 ≤ n) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) ≃ᵤ
      (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) :=
  Ladic.maximalAdicRingEquivUniform rfl rfl (originalOrbitMarkedStalkRingEquiv hn)

def originalOrbitInfinityStalkLaurentEmbedding {n : ℕ} (hn : 1 ≤ n) :
    (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n) →
      (LaurentTower.baseValuation n).valuationSubring :=
  reeActualFullStalkLaurentIntegerEmbedding n ∘ originalOrbitMarkedStalkAdicUniformEquiv hn

theorem originalOrbitInfinityStalkLaurentEmbedding_originalMap {n : ℕ} (hn : 1 ≤ n)
    (r : (gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) :
    (originalOrbitInfinityStalkLaurentEmbedding hn r).val =
      reeFullQuotientGenericLaurentBaseEmbedding n
        (algebraMap ((gluedBaseScheme n).presheaf.stalk
          (reeQuotientCurve n (markedPoint n))) (gluedBaseScheme n).functionField
            (originalOrbitMarkedStalkRingEquiv hn r)) :=
  reeActualFullStalkLaurentIntegerEmbedding_original_map n
    (originalOrbitMarkedStalkRingEquiv hn r)

theorem originalOrbitInfinityStalkLaurentEmbedding_isUniformEmbedding {n : ℕ} (hn : 1 ≤ n) :
    IsUniformEmbedding (originalOrbitInfinityStalkLaurentEmbedding hn) :=
  (reeActualFullStalkLaurentIntegerEmbedding_isUniformEmbedding n).comp
    (originalOrbitMarkedStalkAdicUniformEquiv hn).isUniformEmbedding

theorem originalOrbitInfinityStalkLaurentEmbedding_denseRange {n : ℕ} (hn : 1 ≤ n) :
    DenseRange (originalOrbitInfinityStalkLaurentEmbedding hn) :=
  (reeActualFullStalkLaurentIntegerEmbedding_denseRange n).comp
    (originalOrbitMarkedStalkAdicUniformEquiv hn).surjective.denseRange
    (reeActualFullStalkLaurentIntegerEmbedding_isUniformEmbedding n).uniformContinuous.continuous

def originalOrbitInfinityStalkCompletion {n : ℕ} (hn : 1 ≤ n) :
    AbstractCompletion ((gluedBaseScheme n).presheaf.stalk (baseInfinityPoint n)) where
  space := (LaurentTower.baseValuation n).valuationSubring
  coe := originalOrbitInfinityStalkLaurentEmbedding hn
  uniformStruct := inferInstance
  complete := (Valued.isClosed_valuationSubring (LaurentTower.Base n)).isComplete.completeSpace_coe
  separation := inferInstance
  isUniformInducing := (originalOrbitInfinityStalkLaurentEmbedding_isUniformEmbedding hn).isUniformInducing
  dense := originalOrbitInfinityStalkLaurentEmbedding_denseRange hn

end Ree.RationalEquationField
