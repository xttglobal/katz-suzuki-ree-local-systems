/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DVRDominatingValuationSubring
public import Ree.GrossGenericDegree
public import Ree.RationalMarkedFunctionField
public import Ree.FullActualDifferentialBranch

/-! Identify the full quotient's marked stalk with the restriction of the
original marked valuation to its generic field. The proof uses the original
quotient stalk map, its locality, and the proved generic map comparison. No
independently chosen rational coordinate is substituted.
-/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

private theorem valuationStalkImage_fieldEquiv
    {A K F E : Type*} [CommRing A] [Field K] [Field F] [Field E]
    (j : A →+* K) (e : K ≃+* F) (g : K →+* E) (f : F →+* E)
    (R : ValuationSubring E)
    (hj : Subring.map j ⊤ = (R.comap g).toSubring)
    (hg : g.comp e.symm.toRingHom = f) :
    Subring.map (e.toRingHom.comp j) ⊤ = (R.comap f).toSubring := by
  have hc (x : F) : g (e.symm x) = f x := RingHom.congr_fun hg x
  ext x
  constructor
  · intro hx
    obtain ⟨z, _, rfl⟩ := Subring.mem_map.mp hx
    have hmem : j z ∈ (R.comap g).toSubring := by
      rw [← hj]
      exact Subring.mem_map.mpr ⟨z, trivial, rfl⟩
    have he := hc (e (j z))
    rw [RingEquiv.symm_apply_apply] at he
    change f (e (j z)) ∈ R
    rw [← he]
    exact hmem
  · intro hx
    have hm : e.symm x ∈ (R.comap g).toSubring := by
      change g (e.symm x) ∈ R
      rw [hc]
      exact hx
    rw [← hj] at hm
    obtain ⟨z, _, hz⟩ := Subring.mem_map.mp hm
    apply Subring.mem_map.mpr
    refine ⟨z, trivial, ?_⟩
    change e (j z) = x
    rw [hz, RingEquiv.apply_symm_apply]

def reeFullMarkedGenericEmbedding (n : ℕ) :
    (gluedBaseScheme n).functionField →+* embeddedField n :=
  (equationFunctionFieldEquiv n).toRingHom.comp (reeQuotientFunctionFieldMap n)

def reeFullMarkedRestrictedValuationRing (n : ℕ) :
    ValuationSubring (gluedBaseScheme n).functionField :=
  (valuationRing n).comap (reeFullMarkedGenericEmbedding n)

def reeFullMarkedStalkToMarkedRing (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) →+*
      valuationRing n :=
  (markedStalkEquiv n).toRingHom.comp ((reeQuotientCurve n).stalkMap (markedPoint n)).hom

theorem reeFullMarkedStalk_generic_compatibility (n : ℕ)
    (z : (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n))) :
    reeFullMarkedGenericEmbedding n (algebraMap _ (gluedBaseScheme n).functionField z) =
      (reeFullMarkedStalkToMarkedRing n z).val := by
  have h := RingHom.congr_fun (Ladic.functionFieldMap_stalk (reeQuotientCurve n)
    (reeQuotientCurve_genericPoint n) (markedPoint n)) z
  exact (congrArg (equationFunctionFieldEquiv n) h).trans
    (markedStalk_to_functionField n (((reeQuotientCurve n).stalkMap (markedPoint n)).hom z))

def reeFullMarkedStalkToRestrictedRing (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) →+*
      reeFullMarkedRestrictedValuationRing n :=
  (algebraMap _ (gluedBaseScheme n).functionField).codRestrict
    (reeFullMarkedRestrictedValuationRing n) (fun z => by
      change reeFullMarkedGenericEmbedding n (algebraMap _ _ z) ∈ valuationRing n
      rw [reeFullMarkedStalk_generic_compatibility]
      exact (reeFullMarkedStalkToMarkedRing n z).property)

def reeFullMarkedRestrictedRingToMarkedRing (n : ℕ) :
    reeFullMarkedRestrictedValuationRing n →+* valuationRing n where
  toFun x := ⟨reeFullMarkedGenericEmbedding n x.val, x.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' x y := Subtype.ext (map_mul _ x.val y.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add _ x.val y.val)

instance reeFullMarkedStalkToRestrictedRing_local (n : ℕ) :
    IsLocalHom (reeFullMarkedStalkToRestrictedRing n) where
  map_nonunit z hz := by
    have hu := hz.map (reeFullMarkedRestrictedRingToMarkedRing n)
    have he : reeFullMarkedRestrictedRingToMarkedRing n
        (reeFullMarkedStalkToRestrictedRing n z) = reeFullMarkedStalkToMarkedRing n z :=
      Subtype.ext (reeFullMarkedStalk_generic_compatibility n z)
    rw [he] at hu
    have hu' := isUnit_of_map_unit (markedStalkEquiv n)
      (((reeQuotientCurve n).stalkMap (markedPoint n)).hom z) hu
    exact isUnit_of_map_unit ((reeQuotientCurve n).stalkMap (markedPoint n)).hom z hu'

theorem reeFullMarkedStalk_image_is_original_restricted_valuation (n : ℕ) :
    Subring.map
      (algebraMap ((gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)))
        (gluedBaseScheme n).functionField) ⊤ =
      (reeFullMarkedRestrictedValuationRing n).toSubring := by
  letI := gluedBaseScheme_nongeneric_discrete n (reeQuotientCurve n (markedPoint n))
    (reeFullDifferentialBranchLocus_nonGeneric n _ (reeFull_marked_mem_differential_branch n))
  exact Ladic.dvr_dominating_valuationSubring_image
    (reeFullMarkedRestrictedValuationRing n) (reeFullMarkedStalkToRestrictedRing n) rfl

theorem reeFullMarkedGenericEmbedding_inverse_comparison (n : ℕ) (x : reeInvariantField n) :
    reeFullMarkedGenericEmbedding n ((reeQuotientBaseFieldEquiv n).symm x) = x.val := by
  have h := RingHom.congr_fun (reeQuotientFunctionField_inverse_comparison n) x
  change reeQuotientFunctionFieldMap n ((reeQuotientBaseFieldEquiv n).symm x) =
    (equationFunctionFieldEquiv n).symm x.val at h
  change equationFunctionFieldEquiv n
      (reeQuotientFunctionFieldMap n ((reeQuotientBaseFieldEquiv n).symm x)) = _
  rw [h, RingEquiv.apply_symm_apply]

def reeActualFullQuotientMarkedStalkEmbedding (n : ℕ) :
    (gluedBaseScheme n).presheaf.stalk (reeQuotientCurve n (markedPoint n)) →+*
      reeInvariantField n :=
  (reeQuotientBaseFieldEquiv n).toRingHom.comp (algebraMap _ (gluedBaseScheme n).functionField)

theorem reeActualFullQuotientMarkedStalkEmbedding_image (n : ℕ) :
    Subring.map (reeActualFullQuotientMarkedStalkEmbedding n) ⊤ =
      ((valuationRing n).comap (reeInvariantField n).toSubfield.subtype).toSubring := by
  exact valuationStalkImage_fieldEquiv
    (algebraMap _ (gluedBaseScheme n).functionField) (reeQuotientBaseFieldEquiv n)
    (reeFullMarkedGenericEmbedding n) (reeInvariantField n).toSubfield.subtype (valuationRing n)
    (reeFullMarkedStalk_image_is_original_restricted_valuation n)
    (RingHom.ext (reeFullMarkedGenericEmbedding_inverse_comparison n))

end Ree.RationalEquationField
