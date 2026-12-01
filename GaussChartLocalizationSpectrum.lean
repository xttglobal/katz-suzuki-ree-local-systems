/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartGenericOpen
import Mathlib.RingTheory.Localization.Integer

/-! The valuation spectrum of a localization is the subspace of
valuations whose support is disjoint from the denominators. -/
noncomputable section
namespace Katz.FormalSpecialization
open ValuationSpectrum Topology
variable {R : Type*} [CommRing R] (S : Submonoid R) (T : Type*) [CommRing T] [Algebra R T] [IsLocalization S T]
local notation "res" => comap (algebraMap R T)

private theorem common_denom (x y : T) :
    ∃ (d : S) (a b : R), algebraMap R T a = algebraMap R T d * x ∧
      algebraMap R T b = algebraMap R T d * y := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite S (fun i : Bool => if i then x else y)
  obtain ⟨a,ha⟩ := h true
  obtain ⟨b,hb⟩ := h false
  exact ⟨d,a,b,by simpa [Algebra.smul_def] using ha,by simpa [Algebra.smul_def] using hb⟩

private theorem denom_rel (w : ValuationSpectrum T) (d : S) (x y : T) :
    w.vle (algebraMap R T d * x) (algebraMap R T d * y) ↔ w.vle x y := by
  letI := w.toValuativeRel
  exact ValuativeRel.mul_vle_mul_iff_right (not_vle_zero_of_isUnit (IsLocalization.map_units T d) w)

include S in
theorem localizationRestriction_injective : Function.Injective res := by
  intro v w eq
  apply ValuationSpectrum.ext
  funext x y
  obtain ⟨d,a,b,ha,hb⟩ := common_denom S T x y
  have h := congrArg (fun t : ValuationSpectrum R => t.vle a b) eq
  change v.vle (algebraMap R T a) (algebraMap R T b) = w.vle (algebraMap R T a) (algebraMap R T b) at h
  simpa only [ha,hb,denom_rel S T] using h

include S in
private theorem clear_basicOpen (x y : T) :
    ∃ (a b : R), res ⁻¹' basicOpen a b = basicOpen x y := by
  obtain ⟨d,a,b,ha,hb⟩ := common_denom S T x y
  refine ⟨a,b,?_⟩
  ext w
  change (w.vle (algebraMap R T a) (algebraMap R T b) ∧ ¬ w.vle (algebraMap R T b) (algebraMap R T 0)) ↔ _
  rw [map_zero, ha,hb,denom_rel S T]
  have zero := denom_rel S T w d y 0
  rw [mul_zero] at zero
  simp only [zero, basicOpen, Set.mem_setOf_eq]

abbrev localizationLocus := {w : ValuationSpectrum R // S ≤ w.supp.primeCompl}

def valuationLocalization : ValuationSpectrum T ≃ₜ localizationLocus S where
  toFun w := ⟨res w, submonoid_le_supp_primeCompl_comap_algebraMap S T w⟩
  invFun w := localizationLift S T w.val w.property
  left_inv w := localizationRestriction_injective S T (comap_localizationLift S T _ _)
  right_inv w := Subtype.ext (comap_localizationLift S T _ _)
  continuous_toFun := (comap_continuous _).subtype_mk _
  continuous_invFun := by
    apply continuous_generateFrom_iff.mpr
    rintro _ ⟨x,y,rfl⟩
    obtain ⟨a,b,eq⟩ := clear_basicOpen S T x y
    rw [← eq]
    change IsOpen ((fun w : localizationLocus S => res (localizationLift S T w.val w.property)) ⁻¹' basicOpen a b)
    simp_rw [comap_localizationLift]
    apply continuous_subtype_val.isOpen_preimage
    exact TopologicalSpace.GenerateOpen.basic _ ⟨_,_,rfl⟩

end Katz.FormalSpecialization
