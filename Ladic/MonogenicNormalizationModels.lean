/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RationalChartNormalization
public import Ladic.RationalPoleCoordinate

/-! Transport lemmas for identifying a monogenic rational chart with a
normalization under its target-ring and function-field maps. -/

@[expose] public noncomputable section
namespace Ladic

theorem fractionRing_transport_field {R L : Type*} [CommRing R] [Field L]
    [Algebra R L] [IsFractionRing R L] (σ : L ≃+* L) :
    letI := (σ.toRingHom.comp (algebraMap R L)).toAlgebra
    IsFractionRing R L := by
  let m : R →+* L := algebraMap R L
  have hinj : Function.Injective m := IsFractionRing.injective R L
  have hsurj := fun z : L => IsFractionRing.div_surjective R z
  letI := (σ.toRingHom.comp (algebraMap R L)).toAlgebra
  letI : SMul R L := Algebra.toSMul
  letI : FaithfulSMul R L :=
    (faithfulSMul_iff_algebraMap_injective R L).mpr (σ.injective.comp hinj)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨a, b, _, hab⟩ := hsurj (σ.symm z)
  refine ⟨a, b, ?_⟩
  change z = σ (m a) / σ (m b)
  rw [← map_div₀, hab, σ.apply_symm_apply]

set_option diagnostics true in
theorem adjoin_top_of_surjective_base {A R B : Type*}
    [CommRing A] [CommRing R] [CommRing B]
    [Algebra A R] [Algebra R B] [Algebra A B] [IsScalarTower A R B]
    (hmap : Function.Surjective (algebraMap A R)) (s : Set B)
    (hs : Algebra.adjoin R s = ⊤) : Algebra.adjoin A s = ⊤ := by
  let S := Algebra.adjoin A s
  have hcoeff (r : R) : algebraMap R B r ∈ S := by
    obtain ⟨a, rfl⟩ := hmap r
    rw [← IsScalarTower.algebraMap_apply A R B]
    exact S.algebraMap_mem a
  let T : Subalgebra R B := {
    carrier := S
    zero_mem' := S.zero_mem
    one_mem' := S.one_mem
    add_mem' := S.add_mem
    mul_mem' := S.mul_mem
    algebraMap_mem' := hcoeff }
  have hle : Algebra.adjoin R s ≤ T :=
    Algebra.adjoin_le (fun x hx => Algebra.subset_adjoin hx)
  apply top_unique
  intro x _
  exact hle (by rw [hs]; trivial)

end Ladic
