/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartTateTopology
import GaussChartLocalizationSpectrum

/-! The analytic generic locus is the adic spectrum of the localized
Tate ring with bounds from the ring of definition. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
set_option quotPrecheck false
variable {R : Type*} [CommRing R] [TopologicalSpace R] (π : R) (T : Type*)
  [CommRing T] [Algebra R T] [IsLocalization.Away π T] (adic : IsAdic (Ideal.span {π}))
local notation "ι" => algebraMap R T
local notation "S" => Submonoid.powers π
local notation "topT" => tateTopology π T
local notation "plus" => (⊤ : Subring R).map ι

include adic in
theorem tateValuation_continuous {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation T Γ) (hc : (v.comap ι).IsContinuous) :
    @Valuation.IsContinuous T _ Γ _ topT v := by
  letI := topT
  intro γ
  by_cases zero : γ = 0
  · subst γ
    simp
  have openBall := hc γ
  have zeroBall : (0 : R) ∈ {a : R | (v.comap ι) a < γ} := by simpa using pos_iff_ne_zero.mpr zero
  obtain ⟨n,_,h⟩ := adic.hasBasis_nhds_zero.mem_iff.mp (openBall.mem_nhds zeroBall)
  rw [isOpen_iff_mem_nhds]
  intro x hx
  apply (tateBasis π T).hasBasis_nhds x |>.mem_iff.mpr
  refine ⟨n,trivial,?_⟩
  rintro y ⟨a,ha,eq⟩
  have hy : v (y-x) < γ := by rw [← eq]; exact h ha
  change v y < γ
  calc
    v y = v ((y-x)+x) := by rw [sub_add_cancel]
    _ ≤ max (v (y-x)) (v x) := v.map_add _ _
    _ < γ := max_lt hy hx

private theorem disjoint_support (w : genericPoints π) : S ≤ w.val.supp.primeCompl :=
  Submonoid.powers_le.mpr (fun h => w.property.2.1 ((mem_supp_iff _ _).mp h))

include adic in
private theorem lifted_continuous (w : genericPoints π) :
    @ValuationSpectrum.IsContinuous T _ topT (localizationLift S T w.val (disjoint_support π w)) := by
  letI := topT
  letI := w.val.toValuativeRel
  let v := ValuativeRel.valuation R
  have disj : S ≤ v.supp.primeCompl := by
    intro s hs
    change s ∉ v.supp
    rw [← @ValuativeRel.supp_eq_valuation_supp R _ w.val.toValuativeRel]
    exact disjoint_support π w hs
  let l := v.extendToLocalization disj T
  apply isContinuous_ofValuation_of l
  apply tateValuation_continuous π T adic
  have restrict : l.comap ι = v := Valuation.ext fun a => Valuation.extendToLocalization_apply_map_apply _ disj T a
  rw [restrict]
  exact w.property.1.1

abbrev genericSpa := @Spa T _ topT plus

include adic in
def genericToTate (w : genericPoints π) : genericSpa π T := by
  letI := topT
  let l := localizationLift S T w.val (disjoint_support π w)
  have eq : comap ι l = w.val := comap_localizationLift S T _ _
  refine ⟨l,lifted_continuous π T adic w,?_⟩
  rintro _ ⟨r,_,rfl⟩
  have h := w.property.1.2 r trivial
  rw [← eq] at h
  simpa only [comap_vle,map_one] using h

def tateToGeneric (w : genericSpa π T) : genericPoints π := by
  letI := topT
  have hc := comap_isContinuous (continuous_tateMap π T adic) w.property.1
  refine ⟨comap ι w.val, ⟨hc,fun r _ => ?_⟩,?_,continuous_parameter_small π adic _ hc⟩
  · change w.val.vle (ι r) (ι 1)
    rw [map_one]
    exact w.property.2 (ι r) ⟨r,trivial,rfl⟩
  · change ¬w.val.vle (ι π) (ι 0)
    rw [map_zero]
    exact not_vle_zero_of_isUnit (IsLocalization.Away.algebraMap_isUnit π) _

def genericTateHomeomorph : genericPoints π ≃ₜ genericSpa π T where
  toFun := genericToTate π T adic
  invFun := tateToGeneric π T adic
  left_inv w := Subtype.ext (comap_localizationLift S T w.val (disjoint_support π w))
  right_inv w := Subtype.ext (localizationRestriction_injective S T (comap_localizationLift S T
    (comap ι w.val) (disjoint_support π (tateToGeneric π T adic w))))
  continuous_toFun := by
    let i : genericPoints π → localizationLocus S := fun w => ⟨w.val,disjoint_support π w⟩
    have hi : Continuous i := continuous_subtype_val.subtype_mk _
    exact (((valuationLocalization S T).symm.continuous).comp hi).subtype_mk _
  continuous_invFun := ((comap_continuous ι).comp continuous_subtype_val).subtype_mk _

end Katz.FormalSpecialization
