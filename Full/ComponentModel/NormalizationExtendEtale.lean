/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.NormalizationExtend
import Mathlib.RingTheory.Smooth.IntegralClosure
import Mathlib.RingTheory.Unramified.Field
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.LocalizationLocalization

/-! # Finite étale domains over `k[X]` are affine charts of their complete curve

Let `A` be a domain, finite and étale over `k[X]` with injective structure map. Then
`L = k(X) ⊗[k[X]] A` is a field, finite separable over `k(X)`, and `A` is the integral
closure of `k[X]` in `L` (`A` is normal: integral closure commutes with smooth base change,
`TensorProduct.toIntegralClosure_bijective_of_smooth`, and `k[X]` is normal). Hence
`normalization_extend` applies to `Spec A` (`normalization_extend_of_etale`).
-/
noncomputable section
namespace Katz.ComponentModel
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

section Etale
attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable (k : Type) [Field k] (A : Type) [CommRing A] [IsDomain A] [Algebra k[X] A]
  [Module.Finite k[X] A] [Algebra.Etale k[X] A] [FaithfulSMul k[X] A]

/-- `k(X) ⊗[k[X]] A`. -/
abbrev nxL := RatFunc k ⊗[k[X]] A

theorem nx_submonoid_le :
    Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X]) ≤ nonZeroDivisors A := by
  rintro _ ⟨p, hp, rfl⟩
  apply mem_nonZeroDivisors_of_ne_zero
  intro h
  have : p = 0 := (FaithfulSMul.algebraMap_injective k[X] A) (by rw [h, map_zero])
  exact nonZeroDivisors.coe_ne_zero ⟨p, hp⟩ this

instance nx_isLocalization :
    IsLocalization (Algebra.algebraMapSubmonoid A (nonZeroDivisors k[X])) (nxL k A) :=
  IsLocalization.tensorRight (R := k[X]) (S := A) (RatFunc k) (nonZeroDivisors k[X])

instance nx_isDomain : IsDomain (nxL k A) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (M := Algebra.algebraMapSubmonoid A
    (nonZeroDivisors k[X])) (nxL k A) (nx_submonoid_le k A)

theorem nx_isField : IsField (nxL k A) := by
  haveI : IsDomain (nxL k A) := nx_isDomain k A
  haveI : Nontrivial (nxL k A) := IsDomain.toNontrivial
  have hinj : Function.Injective (algebraMap (RatFunc k) (nxL k A)) :=
    (algebraMap (RatFunc k) (nxL k A)).injective
  exact (Algebra.IsIntegral.isField_iff_isField hinj).mp (Field.toIsField _)

/-- The field structure on `k(X) ⊗[k[X]] A`. -/
abbrev nxField : Field (nxL k A) := (nx_isField k A).toField

theorem nx_algebraMap_comp :
    (algebraMap A (nxL k A)).comp (algebraMap k[X] A) =
      (algebraMap (RatFunc k) (nxL k A)).comp (algebraMap k[X] (RatFunc k)) := by
  apply RingHom.ext
  intro q
  change (1 : RatFunc k) ⊗ₜ[k[X]] algebraMap k[X] A q =
    algebraMap k[X] (RatFunc k) q ⊗ₜ[k[X]] (1 : A)
  rw [Algebra.algebraMap_eq_smul_one (A := A), Algebra.algebraMap_eq_smul_one (A := RatFunc k),
    TensorProduct.smul_tmul]

/-- `A` is integrally closed in `k(X) ⊗[k[X]] A`. -/
theorem nx_integrallyClosed (z : nxL k A) (hz : IsIntegral A z) :
    ∃ a : A, algebraMap A (nxL k A) a = z := by
  let τ := Algebra.TensorProduct.comm k[X] A (RatFunc k)
  have hτ : (algebraMap A (A ⊗[k[X]] RatFunc k)).comp (RingHom.id A) =
      (τ.symm : nxL k A →+* A ⊗[k[X]] RatFunc k).comp (algebraMap A (nxL k A)) := by
    ext a
    change a ⊗ₜ[k[X]] (1 : RatFunc k) = τ.symm ((1 : RatFunc k) ⊗ₜ[k[X]] a)
    rfl
  have hz' : IsIntegral A (τ.symm z) := IsIntegral.map_of_comp_eq (RingHom.id A) _ hτ hz
  obtain ⟨t, ht⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth
    (R := k[X]) (S := A) (B := RatFunc k)).2 ⟨τ.symm z, hz'⟩
  have key : ∀ t : A ⊗[k[X]] integralClosure k[X] (RatFunc k), ∃ a : A,
      ((TensorProduct.toIntegralClosure k[X] A (RatFunc k) t : _) : A ⊗[k[X]] RatFunc k) =
        a ⊗ₜ[k[X]] (1 : RatFunc k) := by
    intro t
    induction t with
    | zero => exact ⟨0, by simp⟩
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, by rw [map_add, Subalgebra.coe_add, ha, hb, TensorProduct.add_tmul]⟩
    | tmul a r =>
      obtain ⟨p, hp⟩ := (IsIntegrallyClosed.isIntegral_iff (R := k[X]) (K := RatFunc k)).mp r.2
      refine ⟨a * algebraMap k[X] A p, ?_⟩
      change a ⊗ₜ[k[X]] (r : RatFunc k) = _
      rw [← hp, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
        mul_comm]
  obtain ⟨a, ha⟩ := key t
  refine ⟨a, ?_⟩
  have h1 : τ.symm z = a ⊗ₜ[k[X]] (1 : RatFunc k) := by
    rw [← ha, ht]
  have h2 := congrArg τ h1
  rw [AlgEquiv.apply_symm_apply] at h2
  rw [h2]
  rfl

theorem nx_finiteDimensional :
    letI := nxField k A
    FiniteDimensional (RatFunc k) (nxL k A) := by
  letI := nxField k A
  exact inferInstanceAs (Module.Finite (RatFunc k) (RatFunc k ⊗[k[X]] A))

theorem nx_isSeparable :
    letI := nxField k A
    Algebra.IsSeparable (RatFunc k) (nxL k A) := by
  letI := nxField k A
  haveI : Module.Finite (RatFunc k) (nxL k A) := nx_finiteDimensional k A
  exact Algebra.FormallyUnramified.isSeparable (RatFunc k) (nxL k A)

theorem nx_chart_comp :
    letI := nxField k A
    (algebraMap A (nxL k A)).comp (algebraMap k[X] A) =
      pcChartMap k (nxL k A) (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k) := by
  letI := nxField k A
  rw [nx_algebraMap_comp]
  rfl

/-- `A → integralClosure k[X] L`. -/
def nxToClosure :
    letI := nxField k A
    haveI := nx_finiteDimensional k A
    haveI := nx_isSeparable k A
    A →+* pcAffineRing k (nxL k A) := by
  letI := nxField k A
  haveI := nx_finiteDimensional k A
  haveI := nx_isSeparable k A
  letI := (pcChartMap k (nxL k A) (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)).toAlgebra
  exact (algebraMap A (nxL k A)).codRestrict (integralClosure k[X] (nxL k A)).toSubring
    (fun a => IsIntegral.map_of_comp_eq (RingHom.id k[X]) (algebraMap A (nxL k A))
      (by rw [RingHom.comp_id, nx_chart_comp]; rfl) (Algebra.IsIntegral.isIntegral a))

theorem nxToClosure_bijective :
    letI := nxField k A
    haveI := nx_finiteDimensional k A
    haveI := nx_isSeparable k A
    Function.Bijective (nxToClosure k A) := by
  letI := nxField k A
  haveI := nx_finiteDimensional k A
  haveI := nx_isSeparable k A
  letI := (pcChartMap k (nxL k A) (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)).toAlgebra
  constructor
  · intro a b hab
    have h := congrArg Subtype.val hab
    exact IsLocalization.injective (nxL k A) (nx_submonoid_le k A) h
  · rintro ⟨z, hz⟩
    obtain ⟨p, hpm, hp⟩ := hz
    have hzA : IsIntegral A z := by
      refine ⟨p.map (algebraMap k[X] A), hpm.map _, ?_⟩
      rw [Polynomial.eval₂_map, nx_chart_comp]
      exact hp
    obtain ⟨a, ha⟩ := nx_integrallyClosed k A z hzA
    exact ⟨a, Subtype.ext ha⟩

/-- **`A ≅ integralClosure k[X] (k(X) ⊗[k[X]] A)`.** -/
def nxEquiv :
    letI := nxField k A
    haveI := nx_finiteDimensional k A
    haveI := nx_isSeparable k A
    A ≃+* pcAffineRing k (nxL k A) := by
  letI := nxField k A
  haveI := nx_finiteDimensional k A
  haveI := nx_isSeparable k A
  exact RingEquiv.ofBijective (nxToClosure k A) (nxToClosure_bijective k A)

/-- **Extension to the relative normalization, for `A` finite étale over `k[X]`.** -/
theorem normalization_extend_of_etale
    {P : Scheme} (pP : P ⟶ Spec (.of k)) [IsProper pP]
    (J : Spec (.of A) ⟶ P) [IsOpenImmersion J] [QuasiCompact J] [QuasiSeparated J]
    (hJ : J ≫ pP = Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)))
    {O : Type} [CommRing O] (ψ : O →+* k)
    {Y : Scheme} (π : Y ⟶ Spec (.of O)) [LocallyOfFiniteType π] [IsSeparated π]
    (hY : ValuativeCriterion.Existence π) (f : Spec (.of A) ⟶ Y)
    (hf : f ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)) ≫
      Spec.map (CommRingCat.ofHom ψ)) :
    ∃ g : J.normalization ⟶ Y, J.toNormalization ≫ g = f ∧
      g ≫ π = J.fromNormalization ≫ pP ≫ Spec.map (CommRingCat.ofHom ψ) := by
  letI := nxField k A
  haveI := nx_finiteDimensional k A
  haveI := nx_isSeparable k A
  refine normalization_extend k (nxL k A) A (nxEquiv k A) (fun q => ?_) pP J hJ ψ π hY f hf
  change algebraMap A (nxL k A) (algebraMap k[X] A q) = _
  rw [← nx_chart_comp k A]
  rfl

end Etale

end Katz.ComponentModel

#print axioms Katz.ComponentModel.normalization_extend_of_etale
