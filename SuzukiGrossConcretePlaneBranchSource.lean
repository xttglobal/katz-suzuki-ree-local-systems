/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneCompletionSource

/-! Construct the published branch data on a marked completion factor
of the explicit Suzuki quotient. Only field-factor and valuation-ring
compatibility are required from the identification with a scheme fiber. -/
noncomputable section
namespace Suzuki.GrossPlane
open GrossMonodromy WithZero
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) {L : Type} [Field L] [Algebra F L]
local notation "Q" => quotientField n
local notation "K" => FieldModel n

abbrev quotientCompletionAlgebra : Algebra Q F := (quotientCompletion n).toRingHom.toAlgebra
local instance : Algebra Q F := quotientCompletionAlgebra n

abbrev quotientFactorAlgebra : Algebra Q L :=
  ((algebraMap F L).comp (quotientCompletion n).toRingHom).toAlgebra
local instance : Algebra Q L := quotientFactorAlgebra n

instance quotientFactorTower : IsScalarTower Q F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def finiteConstants : SuzukiField n →+* K := (algebraMap k K).comp (geometricFiniteEmbedding n)

theorem factor_evaluates_quotient (π : F ⊗[Q] K →ₐ[F] L) :
    factorMap π (quotientCoordinate n) = algebraMap F L (localS k) := by
  have h := (factorMap π).commutes (baseCoordinate n)
  change factorMap π (baseCoordinate n : K) =
    algebraMap F L (quotientCompletion n (baseCoordinate n)) at h
  rwa [baseCoordinate_val,completion_coordinate] at h

/-- The plane equation, generation, affine inertia, coordinate pole, and
ramification-on-all-series fields of the older interface are conclusions.
The marked factor extends the displayed valuation on the plane field and
takes the lower power series ring into the upper valuation ring. -/
def publishedBranchOfCompletion [IsGalois F L] (π : F ⊗[Q] K →ₐ[F] L) (onto : Function.Surjective π)
    (v : Valuation L (WithZero (Multiplicative ℤ)))
    (marked : v.comap (factorMap π).toRingHom = place n)
    (bounded : ∀ a : PowerSeries k, v (algebraMap F L (seriesInclusion k a)) ≤ 1) :
    PublishedPlaneBranch n L := by
  let j := factorMap π
  have hv (a : K) : v (j a) = place n a := DFunLike.congr_fun marked a
  have ht : j (quotientCoordinate n) = algebraMap F L (localS k) := factor_evaluates_quotient n π
  have hpar : v (algebraMap F L (localParameter k)) = exp (-(wildIndex n : ℤ)) := by
    have h := (hv (quotientCoordinate n)).trans (place_quotientCoordinate n)
    rw [ht,localS,map_inv₀,map_inv₀] at h
    simpa only [inv_inv,←exp_neg] using congrArg Inv.inv h
  have hsmall : v (algebraMap F L (localParameter k)) < 1 := by
    rw [hpar,←exp_zero,exp_lt_exp]
    have := wildIndex_pos n
    omega
  have hB : 1 < v (j (borelCoordinate n)) := by
    rw [hv,place_borelCoordinate,←exp_zero,exp_lt_exp]
    exact_mod_cast wildIndex_pos n
  letI : CharP L 2 := charP_of_injective_ringHom (algebraMap F L).injective 2
  refine {
    K₀ := Q
    «K» := K
    constants := finiteConstants n
    factor := π
    onto := onto
    r := R n
    z := Z n
    equation := relation n
    generates := quotientField_generate n
    affine := ?_
    valuation := v
    pole := (hv _).trans (place_R n)
    ramification := laurent_restriction v (algebraMap F L) (wildIndex n) bounded hpar (wildIndex_pos n) }
  intro σ
  obtain ⟨η,a,ha⟩ := evaluated_affine n v j.toRingHom (j.toRingHom.comp (finiteConstants n))
    ht bounded hsmall hB σ
  exact ⟨η,a,by simpa only [RingHom.comp_apply,AlgHom.toRingHom_eq_coe,RingHom.coe_coe,map_mul,map_add] using ha⟩

end Suzuki.GrossPlane
