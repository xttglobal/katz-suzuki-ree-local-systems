/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossLocalInertia
import Ladic.FiniteEtaleGeometricFiber
import Ladic.FiberFunctorMonodromyTopology
import Mathlib.RepresentationTheory.Basic

/-! The usual pointed lisse ℓ-adic realization, with the same geometric
point on finite étale objects and on the coefficient sheaf. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Bhatt–Scholze, Astérisque 369, Lemma 7.4.7 and Remark 7.4.8, restricted
to connected normal locally Noetherian schemes. Normality identifies the
pro-étale and classical étale fundamental groups. The pointed equivalence
acts by the same precomposition on covers and on the lisse stalk. -/
def PointedLadicRealization (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {K : Type} [Field K] [IsAlgClosed K] [NeZero (ℓ : K)]
    {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    (ξ : Spec (.of K) ⟶ Spec (.of R))
    (C : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (d : ℕ),
    IsUnit (ℓ : R) → IsLisseOfRank C d →
    let V := (Suzuki.pointSections E ξ).obj C
    let Γ := FiniteEtaleFundamentalGroup ξ
    letI : TopologicalSpace Γ := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber ξ)
    ∃ (ρ : Representation E Γ V) (basis : Module.Basis (Fin d) E V),
      (∀ i j, Continuous (fun g : Γ => basis.repr (ρ g (basis j)) i)) ∧
      ∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hσ : σ.hom ≫ ξ = ξ) (x : V),
        ρ (finiteEtaleFiberPrecompose ξ σ hσ) x =
          ((Suzuki.pointSectionsAction E ξ σ.hom hσ).app C) x

section Descended
open Polynomial
variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

/-- On the relative Fourier cohomology sheaf of the descended parameter
line, the realization gives the action of every semilinear automorphism
fixing the geometric point. -/
theorem descendedStalk_pointed (n ℓ d : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]
    [IsAlgClosed K] (s : Kˣ)
    (realize : PointedLadicRealization ℓ (primeCoefficientField 3 ℓ))
    (lisse : IsLisseOfRank (descendedFourierCoefficientCohomologySheaf F ℓ n 1) d) :
    let E := primeCoefficientField 3 ℓ
    let b := descendedPoint (F := F) n s
    let C := descendedFourierCoefficientCohomologySheaf F ℓ n 1
    let V := (Suzuki.pointSections E b).obj C
    let Γ := FiniteEtaleFundamentalGroup b
    letI : TopologicalSpace Γ := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber b)
    ∃ (ρ : Representation E Γ V) (basis : Module.Basis (Fin d) E V),
      (∀ i j, Continuous (fun g : Γ => basis.repr (ρ g (basis j)) i)) ∧
      ∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hσ : σ.hom ≫ b = b) (x : V),
        ρ (finiteEtaleFiberPrecompose b σ hσ) x =
          ((Suzuki.pointSectionsAction E b σ.hom hσ).app C) x := by
  let A := LaurentPolynomial F
  let M := Submonoid.powers (X : F[X])
  haveI : IsNoetherianRing A := IsLocalization.isNoetherianRing M A inferInstance
  haveI : IsIntegrallyClosed A := isIntegrallyClosed_of_isLocalization A M (by
    rintro f ⟨m, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ X_ne_zero))
  have hℓ : (ℓ : F) ≠ 0 := by
    intro h
    have hx : (algebraMap F K) (ℓ : F) = 0 := by rw [h, map_zero]
    rw [map_natCast] at hx
    exact NeZero.ne (ℓ : K) hx
  have hunit : IsUnit (ℓ : A) := by
    rw [← map_natCast (LaurentPolynomial.C : F →+* A)]
    exact (isUnit_iff_ne_zero.mpr hℓ).map LaurentPolynomial.C
  obtain ⟨ρ, basis, hcont, hρ⟩ := realize (descendedPoint (F := F) n s)
    (descendedFourierCoefficientCohomologySheaf F ℓ n 1) d hunit lisse
  exact ⟨ρ, basis, hcont, hρ⟩

end Descended

end Ree.FourierGrossStalk
