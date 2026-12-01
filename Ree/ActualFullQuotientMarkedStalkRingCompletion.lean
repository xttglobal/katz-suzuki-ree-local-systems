/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFullQuotientMarkedStalkCompletion
public import Ladic.DenseCompletionOpenSubspace
public import Ladic.AdicRingEquivUniform
public import Ladic.CompleteValuationHenselian

/-! Complete the full quotient's marked DVR stalk with its
maximal-ideal-adic uniformity. The target is the integer subring of the
original Laurent base. The generic pullback map is retained. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry
open scoped Topology WithZero
set_option backward.isDefEq.respectTransparency false

local instance actualFullStalkDVR (n : ℕ) :
    IsDiscreteValuationRing ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) :=
  gluedBaseScheme_nongeneric_discrete n _
    (reeFullDifferentialBranchLocus_nonGeneric n _ (reeFull_marked_mem_differential_branch n))

local instance actualFullStalkWithIdeal (n : ℕ) :
    WithIdeal ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) :=
  ⟨IsLocalRing.maximalIdeal _⟩

def reeActualFullStalkIntegerRingEquiv (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) ≃+*
      (reeFullQuotientMarkedAdicValuation n).valuationSubring :=
  IsDiscreteValuationRing.equivValuationSubring
    (A := (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
    (K := (gluedBaseScheme n).functionField)

def reeActualFullStalkAdicUniformEquiv (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) ≃ᵤ
      (reeFullQuotientMarkedAdicValuation n).valuationSubring := by
  letI : (reeFullQuotientMarkedAdicValuation n).IsNontrivial := by
    unfold reeFullQuotientMarkedAdicValuation
    infer_instance
  letI : IsUniformAddGroup (gluedBaseScheme n).functionField :=
    (reeFullQuotientMarkedValued n).toIsUniformAddGroup
  letI : IsUniformAddGroup (reeFullQuotientMarkedAdicValuation n).valuationSubring :=
    IsUniformAddGroup.comap
      (reeFullQuotientMarkedAdicValuation n).valuationSubring.toSubring.subtype.toAddMonoidHom
  exact Ladic.maximalAdicRingEquivUniform rfl
    (Ladic.valuationSubring_isAdic (gluedBaseScheme n).functionField ℤᵐ⁰)
    (reeActualFullStalkIntegerRingEquiv n)

theorem reeActualFullQuotientLaurentBase_valuation_compatibility (n : ℕ) :
    (reeFullQuotientMarkedAdicValuation n).IsEquiv
      ((LaurentTower.baseValuation n).comap
        (reeFullQuotientGenericLaurentBaseEmbedding n)) := by
  have hK := reeFullQuotientMarkedAdicValuation_compatibility n
  have hB := Valuation.HasExtension.val_isEquiv_comap
    (vR := LaurentTower.baseValuation n) (vA := LaurentTower.valuation n)
  intro x y
  calc
    reeFullQuotientMarkedAdicValuation n x ≤ reeFullQuotientMarkedAdicValuation n y ↔
        LaurentTower.valuation n (reeFullQuotientGenericLaurentEmbedding n x) ≤
          LaurentTower.valuation n (reeFullQuotientGenericLaurentEmbedding n y) := hK x y
    _ ↔ LaurentTower.valuation n
          (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
            (reeFullQuotientGenericLaurentBaseEmbedding n x)) ≤
        LaurentTower.valuation n
          (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
            (reeFullQuotientGenericLaurentBaseEmbedding n y)) := by
      rw [reeFullQuotientGenericLaurentBaseEmbedding_commutes,
        reeFullQuotientGenericLaurentBaseEmbedding_commutes]
    _ ↔ LaurentTower.baseValuation n (reeFullQuotientGenericLaurentBaseEmbedding n x) ≤
        LaurentTower.baseValuation n (reeFullQuotientGenericLaurentBaseEmbedding n y) :=
      (hB _ _).symm

def reeActualFullStalkIntegerPreimageUniformEquiv (n : ℕ) :
    (reeFullQuotientMarkedAdicValuation n).valuationSubring ≃ᵤ
      ((reeFullQuotientGenericLaurentBaseEmbedding n) ⁻¹'
        ((LaurentTower.baseValuation n).valuationSubring : Set (LaurentTower.Base n))) :=
  (UniformEquiv.refl (gluedBaseScheme n).functionField).subtype (fun x => by
    have h := reeActualFullQuotientLaurentBase_valuation_compatibility n x 1
    change reeFullQuotientMarkedAdicValuation n x ≤ 1 ↔
      LaurentTower.baseValuation n (reeFullQuotientGenericLaurentBaseEmbedding n x) ≤ 1
    simpa only [Valuation.comap_apply, map_one] using h)

def reeActualFullStalkLaurentIntegerEmbedding (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) →
      (LaurentTower.baseValuation n).valuationSubring :=
  Ladic.completionSubspaceRestriction (reeFullQuotientGenericLaurentBaseEmbedding n)
    ((LaurentTower.baseValuation n).valuationSubring : Set (LaurentTower.Base n)) ∘
      ((reeActualFullStalkAdicUniformEquiv n).trans
        (reeActualFullStalkIntegerPreimageUniformEquiv n))

theorem reeActualFullStalkLaurentIntegerEmbedding_original_map (n : ℕ)
    (a : (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n))) :
    (reeActualFullStalkLaurentIntegerEmbedding n a).val =
      reeFullQuotientGenericLaurentBaseEmbedding n
        (algebraMap _ (gluedBaseScheme n).functionField a) := by
  change reeFullQuotientGenericLaurentBaseEmbedding n
      ((reeActualFullStalkIntegerRingEquiv n a).val) = _
  congr 1

theorem reeActualFullStalkLaurentIntegerEmbedding_isUniformEmbedding (n : ℕ) :
    IsUniformEmbedding (reeActualFullStalkLaurentIntegerEmbedding n) :=
  (Ladic.completionSubspaceRestriction_isUniformEmbedding
    (reeFullQuotientGenericLaurentBaseEmbedding_isUniformEmbedding n)).comp
      ((reeActualFullStalkAdicUniformEquiv n).trans
        (reeActualFullStalkIntegerPreimageUniformEquiv n)).isUniformEmbedding

theorem reeActualFullStalkLaurentIntegerEmbedding_denseRange (n : ℕ) :
    DenseRange (reeActualFullStalkLaurentIntegerEmbedding n) := by
  have hd := Ladic.completionSubspaceRestriction_denseRange
    (reeFullQuotientGenericLaurentBaseEmbedding_denseRange n)
    (Valued.isOpen_valuationSubring (LaurentTower.Base n))
  exact hd.comp
    ((reeActualFullStalkAdicUniformEquiv n).trans
      (reeActualFullStalkIntegerPreimageUniformEquiv n)).surjective.denseRange
    (Ladic.completionSubspaceRestriction_isUniformEmbedding
      (reeFullQuotientGenericLaurentBaseEmbedding_isUniformEmbedding n)).uniformContinuous.continuous

def reeActualFullQuotientMarkedStalkRingCompletion (n : ℕ) :
    AbstractCompletion ((gluedBaseScheme n).presheaf.stalk
      (reeQuotientCurve n (markedPoint n))) where
  space := (LaurentTower.baseValuation n).valuationSubring
  coe := reeActualFullStalkLaurentIntegerEmbedding n
  uniformStruct := inferInstance
  complete := (Valued.isClosed_valuationSubring (LaurentTower.Base n)).isComplete.completeSpace_coe
  separation := inferInstance
  isUniformInducing := (reeActualFullStalkLaurentIntegerEmbedding_isUniformEmbedding n).isUniformInducing
  dense := reeActualFullStalkLaurentIntegerEmbedding_denseRange n

end Ree.RationalEquationField
