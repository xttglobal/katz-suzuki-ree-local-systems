/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeQcqsIntegralContinuousQuotientHOneTorsion
import Ladic.PadicRationalTensorKernel
import Ladic.ProetaleSheafCohomologySections
import Ladic.ContinuousRationalCohomologyPullback
import Mathlib.RingTheory.Localization.BaseChange

/-! Integral to rational coefficient exchange on any qcqs scheme in degree
one. This uses a quotient-coefficient argument, stated for proper curves
in characteristic three. -/
noncomputable section
namespace Katz.FiniteCoefficients
open Ladic CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
  AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
/-- The coefficient cokernel's degree-zero sections supply the kernel
bound, through the long exact sequence. -/
private theorem quotientExactHOneKernel
    (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
    (p : ℕ) [Fact p.Prime] (x : X.EllAdicCohomology p 1)
    (hx : integralContinuousRationalCohomologyMap X p 1 x = 0) :
    ∃ n : ℕ, (p ^ n) • x = 0 := by
  let S := integralContinuousRationalCoefficientSequence X p
  let hS := integralContinuousRationalCoefficientSequence_shortExact X p
  let Z := (constantSheaf (ProEt.topology X) Ab.{1}).obj
    (AddCommGrpCat.of (ULift ℤ))
  obtain ⟨y, he⟩ := Ext.covariant_sequence_exact₁ Z hS x hx
    (by rfl : 0 + 1 = 1)
  let e := Sheaf.H.equiv₀ (integralContinuousRationalCoefficientQuotient X p)
    (proetaleIdentityIsTerminal X)
  letI : CompactSpace (ProEt.mk (𝟙 X)).left := by
    change CompactSpace X
    infer_instance
  letI : QuasiSeparatedSpace (ProEt.mk (𝟙 X)).left := by
    change QuasiSeparatedSpace X
    infer_instance
  obtain ⟨n, hn⟩ := compactIntegralContinuousQuotient_section_power_torsion X p
    (ProEt.mk (𝟙 X)) (e y)
  have hy : (p ^ n) • y = 0 := by
    apply e.injective
    exact (map_nsmul e (p ^ n) y).trans (hn.trans (map_zero e).symm)
  let D := hS.extClass.postcomp Z (by rfl : 0 + 1 = 1)
  change D y = x at he
  exact ⟨n, (congrArg (fun z => (p ^ n) • z) he.symm).trans
    (((map_nsmul D (p ^ n) y).symm).trans ((congrArg D hy).trans (map_zero D)))⟩

/-- Quotient H1 power torsion supplies scaled integral preimages. -/
private theorem quotientExactHOneScaledIntegral
    (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
    (p : ℕ) [Fact p.Prime] (y : ContinuousRationalCohomology X p 1) :
    ∃ (n : ℕ) (x : X.EllAdicCohomology p 1),
      integralContinuousRationalCohomologyMap X p 1 x = (p : ℚ_[p]) ^ n • y := by
  let S := integralContinuousRationalCoefficientSequence X p
  let hS := integralContinuousRationalCoefficientSequence_shortExact X p
  let Z := (constantSheaf (ProEt.topology X) Ab.{1}).obj
    (AddCommGrpCat.of (ULift ℤ))
  let D := (Ext.mk₀ S.g).postcomp Z (add_zero 1)
  obtain ⟨n, hn⟩ := nativeQcqsIntegralContinuousQuotient_HOne_power_torsion X p (D y)
  have hz : D ((p ^ n) • y) = 0 := (map_nsmul D (p ^ n) y).trans hn
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₂ Z hS ((p ^ n) • y) hz
  have hscalar : (p ^ n) • y = (p : ℚ_[p]) ^ n • y := by
    calc
      _ = ((p ^ n : ℕ) : ℚ_[p]) • y := (Nat.cast_smul_eq_nsmul ℚ_[p] (p ^ n) y).symm
      _ = _ := by rw [Nat.cast_pow]
  exact ⟨n, x, hx.trans hscalar⟩

theorem quotientExactHOneComparisonBijective
    (X : Scheme.{0}) [CompactSpace X] [QuasiSeparatedSpace X]
    (p : ℕ) [Fact p.Prime] :
    Function.Bijective (continuousRationalCohomologyComparisonMap X p 1) := by
  constructor
  · let M := X.EllAdicCohomology p 1
    let F := continuousRationalCohomologyComparisonMap X p 1
    apply (injective_iff_map_eq_zero F.toAddMonoidHom).mpr
    intro z hz
    have hz' : F z = 0 := hz
    obtain ⟨⟨x, s⟩, hs⟩ := IsLocalizedModule.surj (nonZeroDivisors ℤ_[p])
      (TensorProduct.mk ℤ_[p] ℚ_[p] M 1) z
    have hs' : (s : ℤ_[p]) • z = (1 ⊗ₜ[ℤ_[p]] x) := hs
    have hx : integralContinuousRationalCohomologyMap X p 1 x = 0 := by
      calc
        _ = F (1 ⊗ₜ[ℤ_[p]] x) := by
          exact ((continuousRationalCohomologyComparisonMap_tmul X p 1 1 x).trans
            (one_smul _ _)).symm
        _ = F ((s : ℤ_[p]) • z) := congrArg F hs'.symm
        _ = (s : ℤ_[p]) • F z := (F.restrictScalars ℤ_[p]).map_smul _ _
        _ = 0 := by rw [hz', smul_zero]
    obtain ⟨n, hn⟩ := quotientExactHOneKernel X p x hx
    have ht : (1 ⊗ₜ[ℤ_[p]] x : ℚ_[p] ⊗[ℤ_[p]] M) = 0 :=
      (padicRationalTensor_one_tmul_eq_zero_iff p x).mpr ⟨n, hn⟩
    have hsz : (algebraMap ℤ_[p] ℚ_[p] (s : ℤ_[p])) • z = 0 := by
      rw [algebraMap_smul]
      exact hs'.trans ht
    have hu : IsUnit (algebraMap ℤ_[p] ℚ_[p] (s : ℤ_[p])) :=
      isUnit_iff_ne_zero.mpr (PadicInt.coe_ne_zero.mpr (nonZeroDivisors.coe_ne_zero s))
    exact hu.smul_eq_zero.mp hsz
  · intro y
    obtain ⟨n, x, hx⟩ := quotientExactHOneScaledIntegral X p y
    refine ⟨((p : ℚ_[p]) ^ n)⁻¹ ⊗ₜ[ℤ_[p]] x, ?_⟩
    rw [continuousRationalCohomologyComparisonMap_tmul]
    change ((p : ℚ_[p]) ^ n)⁻¹ • integralContinuousRationalCohomologyMap X p 1 x = y
    rw [hx, ← mul_smul, inv_mul_cancel₀
      (pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)), one_smul]

end Katz.FiniteCoefficients
