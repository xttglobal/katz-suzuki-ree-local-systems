/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ValuationProductSquare
public import Ladic.FlatCartesianTensor
public import Ladic.WeaklyEtaleProductClosure

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- Weakly étale base change preserves integral closure in a field.
The valuation square supplies the product base, and flatness descends
compatible tensor pairs back to B. -/
theorem weaklyEtale_fieldTensor_integrallyClosed (A B K : Type u)
    [CommRing A] [CommRing B] [Field K] [Algebra A B] [Algebra A K]
    [IsIntegrallyClosedIn A K] [Algebra.WeaklyEtale A B] :
    IsIntegrallyClosedIn B (B ⊗[A] K) := by
  let V := ValuationCoverRing A K
  let L := ValuationCoverFields A K
  let C := V ⊗[A] B
  let D := L ⊗[A] B
  let φ : C →ₐ[V] D := Algebra.TensorProduct.map (Algebra.ofId V L) (AlgHom.id A B)
  letI : Algebra C D := φ.toRingHom.toAlgebra
  haveI : IsScalarTower V C D := .of_algebraMap_eq fun v ↦ (φ.commutes v).symm
  haveI : IsScalarTower B C D := .of_algebraMap_eq fun b ↦ by
    change (1 : L) ⊗ₜ[A] b = φ ((1 : V) ⊗ₜ[A] b)
    change (1 : L) ⊗ₜ[A] b = algebraMap V L 1 ⊗ₜ[A] b
    rw [map_one]
  let M := Submonoid.pi Set.univ fun i : ValuationCoverIndex A K ↦ nonZeroDivisors i.1
  haveI : IsLocalization M L := valuationCover_isLocalization A K
  haveI : IsLocalization (Algebra.algebraMapSubmonoid C M) D :=
    IsLocalization.tensorProduct_tensorProduct A B M L (by
      ext b
      change φ ((1 : V) ⊗ₜ[A] b) = (1 : L) ⊗ₜ[A] b
      change algebraMap V L 1 ⊗ₜ[A] b = (1 : L) ⊗ₜ[A] b
      rw [map_one])
  haveI : Module.Flat C D := IsLocalization.flat _ (Algebra.algebraMapSubmonoid C M)
  haveI : Algebra.IsEpi C D := localization_isEpi C D (Algebra.algebraMapSubmonoid C M)
  have hinj : Function.Injective (algebraMap C D) := by
    change Function.Injective ((valuationCoverInclusion A K).toLinearMap.rTensor B)
    exact Module.Flat.rTensor_preserves_injective_linearMap _
      (valuationCoverInclusion_injective A K)
  haveI : IsIntegrallyClosedIn C D :=
    weaklyEtale_flat_epi_integrallyClosed_of_fg_ideals_flat V C D
      (valuationCover_fg_ideal_flat A K) hinj
  apply isIntegrallyClosedIn_iff.mpr
  refine ⟨Algebra.TensorProduct.includeLeft_injective (S := B)
    (IsIntegralClosure.algebraMap_injective A A K), ?_⟩
  intro x hx
  let ψ₀ : (B ⊗[A] K) →ₐ[A] D :=
    (Algebra.TensorProduct.map (valuationCoverDiagonal A K) (AlgHom.id A B)).comp
      (Algebra.TensorProduct.comm A B K).toAlgHom
  let ψ : (B ⊗[A] K) →ₐ[B] D :=
    { ψ₀.toRingHom with
      commutes' := fun b ↦ by
        change valuationCoverDiagonal A K 1 ⊗ₜ[A] b = (1 : L) ⊗ₜ[A] b
        rw [map_one] }
  have hxD : IsIntegral C (ψ x) := (hx.map ψ).tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hxD
  let E := Algebra.TensorProduct.comm A L B
  have hψ : (valuationCoverDiagonal A K).toLinearMap.lTensor B =
      E.toLinearMap.comp ψ₀.toLinearMap := by
    apply TensorProduct.ext'
    intro b k
    rfl
  have hφ : (valuationCoverInclusion A K).toLinearMap.lTensor B ∘ₗ
      (Algebra.TensorProduct.comm A V B).toLinearMap =
      E.toLinearMap.comp (φ.restrictScalars A).toLinearMap := by
    apply TensorProduct.ext'
    intro v b
    rfl
  have hxy : (valuationCoverDiagonal A K).toLinearMap.lTensor B x =
      (valuationCoverInclusion A K).toLinearMap.lTensor B
        (Algebra.TensorProduct.comm A V B y) := by
    calc
      _ = E (ψ x) := LinearMap.congr_fun hψ x
      _ = E (algebraMap C D y) := congrArg E hy.symm
      _ = _ := (LinearMap.congr_fun hφ y).symm
  obtain ⟨b, hb, _⟩ := flat_tensor_cartesian_algebra A B K V L
    (valuationCoverDiagonal A K) (valuationCoverInclusion A K)
    (valuationCover_exact A K) x (Algebra.TensorProduct.comm A V B y) hxy
  exact ⟨b, hb⟩

/-- Stacks 092W: a weakly étale algebra over a normal domain is
integrally closed in its tensor product with the base fraction field. -/
theorem weaklyEtale_normalDomain_fractionTensor_integrallyClosed (A B K : Type u)
    [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [CommRing B] [Field K]
    [Algebra A B] [Algebra A K] [IsFractionRing A K] [Algebra.WeaklyEtale A B] :
    IsIntegrallyClosedIn B (B ⊗[A] K) := by
  haveI : IsIntegrallyClosedIn A K :=
    (isIntegrallyClosed_iff_isIntegrallyClosedIn K).mp inferInstance
  exact weaklyEtale_fieldTensor_integrallyClosed A B K

end Ladic
