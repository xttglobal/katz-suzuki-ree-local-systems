/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticGluedLocalPoints
import Suzuki.QuadraticValuationCoordinates

/-! The existence and uniqueness halves of the valuative criterion for the
glued residue curve, proved by extending the two chart coordinates over a
valuation ring. -/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial

universe u

variable {K : Type u} [Field K]

theorem quadraticGluedASPoint_restrict (n : ℕ) {R S : Type u} [CommRing R] [CommRing S]
    [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (f : ASAlgebra (quadraticASPolynomial (K := K) n) →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ quadraticGluedASPoint n f =
      quadraticGluedASPoint n ((IsScalarTower.toAlgHom K R S).comp f) :=
  quadraticGluedASPoint_comp n f (IsScalarTower.toAlgHom K R S)

theorem quadraticGluedInfinityChartPoint_restrict (n : ℕ) {R S : Type u} [CommRing R]
    [CommRing S] [Algebra K R] [Algebra K S] [Algebra R S] [IsScalarTower K R S]
    (f : QuadraticInfinityAlgebra K n →ₐ[K] R) :
    Spec.map (CommRingCat.ofHom (algebraMap R S)) ≫ quadraticGluedInfinityChartPoint n f =
      quadraticGluedInfinityChartPoint n ((IsScalarTower.toAlgHom K R S).comp f) :=
  quadraticGluedInfinityChartPoint_comp n f (IsScalarTower.toAlgHom K R S)

variable {R F : Type u} [CommRing R] [IsDomain R] [Field F]
  [Algebra R F] [IsFractionRing R F] [Algebra K R] [Algebra K F] [IsScalarTower K R F]

/-- Every point of the glued curve with values in the fraction field of a
valuation ring `R` extends to an `R`-point. -/
theorem quadraticGluedCurve_lift_exists [ValuationRing R] (n : ℕ)
    (i₁ : Spec (CommRingCat.of F) ⟶ quadraticGluedCurve (K := K) n)
    (hi₁ : i₁ ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K F))) :
    ∃ l : Spec (CommRingCat.of R) ⟶ quadraticGluedCurve (K := K) n,
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ l = i₁ ∧
        l ≫ quadraticGluedCurveStructureMap (K := K) n =
          Spec.map (CommRingCat.ofHom (algebraMap K R)) := by
  rcases quadraticGluedCurve_localPoint_cases n i₁ hi₁ with ⟨φ, hφ⟩ | ⟨ψ, hψ⟩
  · have hv := quadraticASPoint_equation n φ
    rcases quadraticAS_valuation_coordinates (R := R) (F := F) (h n)
        (φ (quadraticASU n)) (φ (quadraticASV n)) hv with
      ⟨a, b, ha, hb, hab⟩ | ⟨hu0, a, b, ha, hb, hab⟩
    · refine ⟨quadraticGluedASPoint n (quadraticASPoint (K := K) n a b hab), ?_,
        quadraticGluedASPoint_over n _⟩
      rw [quadraticGluedASPoint_restrict, ← hφ]
      congr 1
      refine quadraticAS_algHom_ext n ?_ ?_
      · rw [AlgHom.comp_apply, quadraticASPoint_U]; exact ha
      · rw [AlgHom.comp_apply, quadraticASPoint_V]; exact hb
    · refine ⟨quadraticGluedInfinityChartPoint n (quadraticInfinityPoint (K := K) n a b hab), ?_,
        quadraticGluedInfinityChartPoint_over n _⟩
      rw [quadraticGluedInfinityChartPoint_restrict, ← hφ]
      refine (quadraticGluedPoint_change n φ _ (φ (quadraticASU n))⁻¹
        (mul_inv_cancel₀ hu0) ?_ ?_).symm
      · rw [AlgHom.comp_apply, quadraticInfinityPoint_Z]; exact ha
      · rw [AlgHom.comp_apply, quadraticInfinityPoint_W]; exact hb
  · have hw := quadraticInfinityPoint_equation n ψ
    rcases quadraticInfinity_valuation_coordinates (R := R) (F := F) (h n)
        (ψ (quadraticInfinityZ n)) (ψ (quadraticInfinityW n)) hw with
      ⟨a, b, ha, hb, hab⟩ | ⟨hz0, a, b, ha, hb, hab⟩
    · refine ⟨quadraticGluedInfinityChartPoint n (quadraticInfinityPoint (K := K) n a b hab), ?_,
        quadraticGluedInfinityChartPoint_over n _⟩
      rw [quadraticGluedInfinityChartPoint_restrict, ← hψ]
      congr 1
      refine quadraticInfinity_algHom_ext n ?_ ?_
      · rw [AlgHom.comp_apply, quadraticInfinityPoint_Z]; exact ha
      · rw [AlgHom.comp_apply, quadraticInfinityPoint_W]; exact hb
    · refine ⟨quadraticGluedASPoint n (quadraticASPoint (K := K) n a b hab), ?_,
        quadraticGluedASPoint_over n _⟩
      rw [quadraticGluedASPoint_restrict, ← hψ]
      refine quadraticGluedPoint_change n _ ψ (ψ (quadraticInfinityZ n)) ?_ rfl ?_
      · rw [AlgHom.comp_apply, quadraticASPoint_U]
        show algebraMap R F a * ψ (quadraticInfinityZ n) = 1
        rw [ha]
        exact inv_mul_cancel₀ hz0
      · rw [AlgHom.comp_apply, quadraticASPoint_V]
        show ψ (quadraticInfinityW n) =
          algebraMap R F b * ψ (quadraticInfinityZ n) ^ (h n + 1)
        rw [hb, mul_assoc, ← mul_pow, inv_mul_cancel₀ hz0, one_pow, mul_one]

omit [IsDomain R] in
/-- An `R`-point of the glued curve is determined by its restriction to the
fraction field of `R`. -/
theorem quadraticGluedCurve_lift_unique [IsLocalRing R] (n : ℕ)
    (l₁ l₂ : Spec (CommRingCat.of R) ⟶ quadraticGluedCurve (K := K) n)
    (h₁ : l₁ ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (h₂ : l₂ ≫ quadraticGluedCurveStructureMap (K := K) n =
      Spec.map (CommRingCat.ofHom (algebraMap K R)))
    (he : Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ l₁ =
      Spec.map (CommRingCat.ofHom (algebraMap R F)) ≫ l₂) :
    l₁ = l₂ := by
  have hinj : Function.Injective (algebraMap R F) := IsFractionRing.injective R F
  rcases quadraticGluedCurve_localPoint_cases n l₁ h₁ with ⟨φ₁, hφ₁⟩ | ⟨ψ₁, hψ₁⟩ <;>
    rcases quadraticGluedCurve_localPoint_cases n l₂ h₂ with ⟨φ₂, hφ₂⟩ | ⟨ψ₂, hψ₂⟩
  · rw [← hφ₁, ← hφ₂, quadraticGluedASPoint_restrict, quadraticGluedASPoint_restrict] at he
    have := quadraticGluedASPoint_injective n he
    rw [← hφ₁, ← hφ₂]
    congr 1
    refine quadraticAS_algHom_ext n (hinj ?_) (hinj ?_)
    · exact congrArg (fun g => g (quadraticASU (K := K) n)) this
    · exact congrArg (fun g => g (quadraticASV (K := K) n)) this
  · rw [← hφ₁, ← hψ₂, quadraticGluedASPoint_restrict,
      quadraticGluedInfinityChartPoint_restrict] at he
    obtain ⟨hcU, hcW⟩ := quadraticGluedChartPoint_coords n _ _ he
    rw [← hφ₁, ← hψ₂]
    refine quadraticGluedPoint_change n φ₁ ψ₂ (ψ₂ (quadraticInfinityZ n)) (hinj ?_) rfl (hinj ?_)
    · rw [map_mul, map_one]
      exact hcU
    · rw [map_mul, map_pow]
      exact hcW
  · rw [← hψ₁, ← hφ₂, quadraticGluedInfinityChartPoint_restrict,
      quadraticGluedASPoint_restrict] at he
    obtain ⟨hcU, hcW⟩ := quadraticGluedChartPoint_coords n _ _ he.symm
    rw [← hψ₁, ← hφ₂]
    refine (quadraticGluedPoint_change n φ₂ ψ₁ (ψ₁ (quadraticInfinityZ n)) (hinj ?_) rfl
      (hinj ?_)).symm
    · rw [map_mul, map_one]
      exact hcU
    · rw [map_mul, map_pow]
      exact hcW
  · rw [← hψ₁, ← hψ₂, quadraticGluedInfinityChartPoint_restrict,
      quadraticGluedInfinityChartPoint_restrict] at he
    have := quadraticGluedInfinityChartPoint_injective n he
    rw [← hψ₁, ← hψ₂]
    congr 1
    refine quadraticInfinity_algHom_ext n (hinj ?_) (hinj ?_)
    · exact congrArg (fun g => g (quadraticInfinityZ (K := K) n)) this
    · exact congrArg (fun g => g (quadraticInfinityW (K := K) n)) this

end Suzuki
