/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFullInvariantLaurentCompletion
public import Ree.ActualFullQuotientMarkedStalkValuation

/-! The full quotient's generic field, with the adic uniformity of its
marked DVR stalk, completes to the original Laurent base. The valuation
compatibility is proved from the original stalk image theorem; the
density comes from the separable trace approximation proof.
-/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry
open scoped Topology WithZero
set_option backward.isDefEq.respectTransparency false

local instance actualQuotientMarkedStalkDVR (n : ℕ) :
    IsDiscreteValuationRing ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) :=
  gluedBaseScheme_nongeneric_discrete n _
    (reeFullDifferentialBranchLocus_nonGeneric n _ (reeFull_marked_mem_differential_branch n))

def reeFullQuotientMarkedAdicValuation (n : ℕ) :
    Valuation (gluedBaseScheme n).functionField ℤᵐ⁰ :=
  (IsDiscreteValuationRing.maximalIdeal
    ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))).valuation _

instance reeFullQuotientMarkedValued (n : ℕ) :
    Valued (gluedBaseScheme n).functionField ℤᵐ⁰ :=
  Valued.mk' (reeFullQuotientMarkedAdicValuation n)

def reeFullQuotientGenericLaurentEmbedding (n : ℕ) :
    (gluedBaseScheme n).functionField →+* LaurentTower.Extension n :=
  (embeddedField n).toSubfield.subtype.comp (reeFullMarkedGenericEmbedding n)

theorem reeFullQuotientMarkedAdicValuation_compatibility (n : ℕ) :
    (reeFullQuotientMarkedAdicValuation n).IsEquiv
      ((LaurentTower.valuation n).comap (reeFullQuotientGenericLaurentEmbedding n)) := by
  apply (Valuation.isEquiv_iff_valuationSubring
    (reeFullQuotientMarkedAdicValuation n)
    ((LaurentTower.valuation n).comap (reeFullQuotientGenericLaurentEmbedding n))).mpr
  have h := reeFullMarkedStalk_image_is_original_restricted_valuation n
  rw [IsDiscreteValuationRing.map_algebraMap_eq_valuationSubring] at h
  ext x
  exact iff_of_eq (congrArg (fun S : Subring (gluedBaseScheme n).functionField => x ∈ S) h)

theorem reeFullQuotientGenericLaurentEmbedding_isUniformEmbedding (n : ℕ) :
    IsUniformEmbedding (reeFullQuotientGenericLaurentEmbedding n) := by
  letI : (reeFullQuotientMarkedAdicValuation n).IsNontrivial := by
    unfold reeFullQuotientMarkedAdicValuation
    infer_instance
  exact Ladic.isUniformEmbedding_of_valuation_compat _
    (reeFullQuotientMarkedAdicValuation_compatibility n)

def reeFullQuotientGenericLaurentBaseEmbedding (n : ℕ) :
    (gluedBaseScheme n).functionField →+* LaurentTower.Base n :=
  (reeFullInvariantLaurentBaseEmbedding n).toRingHom.comp
    (reeQuotientBaseFieldEquiv n).toRingHom

theorem reeFullQuotientGenericLaurentBaseEmbedding_commutes (n : ℕ)
    (x : (gluedBaseScheme n).functionField) :
    algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
      (reeFullQuotientGenericLaurentBaseEmbedding n x) =
      reeFullQuotientGenericLaurentEmbedding n x := by
  have h := reeFullMarkedGenericEmbedding_inverse_comparison n (reeQuotientBaseFieldEquiv n x)
  rw [RingEquiv.symm_apply_apply] at h
  exact (reeFullInvariantLaurentBaseEmbedding_commutes n (reeQuotientBaseFieldEquiv n x)).trans
    (congrArg (fun z : embeddedField n => (z : LaurentTower.Extension n)) h.symm)

theorem reeFullQuotientGenericLaurentBaseEmbedding_isUniformEmbedding (n : ℕ) :
    IsUniformEmbedding (reeFullQuotientGenericLaurentBaseEmbedding n) := by
  apply (reeLaurentBase_isUniformEmbedding n).of_comp_iff.mp
  rw [show (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)) ∘
      (reeFullQuotientGenericLaurentBaseEmbedding n) = reeFullQuotientGenericLaurentEmbedding n from
    funext (reeFullQuotientGenericLaurentBaseEmbedding_commutes n)]
  exact reeFullQuotientGenericLaurentEmbedding_isUniformEmbedding n

theorem reeFullQuotientGenericLaurentBaseEmbedding_denseRange (n : ℕ) :
    DenseRange (reeFullQuotientGenericLaurentBaseEmbedding n) := by
  intro b
  apply closure_mono (s := Set.range (reeFullInvariantLaurentBaseEmbedding n)) ?_
    ((reeFullInvariantLaurentBaseEmbedding_denseRange n) b)
  rintro _ ⟨x, rfl⟩
  refine ⟨(reeQuotientBaseFieldEquiv n).symm x, ?_⟩
  change reeFullInvariantLaurentBaseEmbedding n
    ((reeQuotientBaseFieldEquiv n) ((reeQuotientBaseFieldEquiv n).symm x)) = _
  rw [RingEquiv.apply_symm_apply]

def reeActualFullQuotientMarkedStalkCompletion (n : ℕ) :
    AbstractCompletion (gluedBaseScheme n).functionField where
  space := LaurentTower.Base n
  coe := reeFullQuotientGenericLaurentBaseEmbedding n
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := (reeFullQuotientGenericLaurentBaseEmbedding_isUniformEmbedding n).isUniformInducing
  dense := reeFullQuotientGenericLaurentBaseEmbedding_denseRange n

end Ree.RationalEquationField
