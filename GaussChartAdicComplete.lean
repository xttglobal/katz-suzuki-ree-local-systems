/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartThickening
import Mathlib.RingTheory.AdicCompletion.Topology
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Completeness of the integral chart models for their principal ideals of
definition, including over a nondiscrete algebraically closed valued field. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial
open scoped Topology TensorProduct
variable {L k : Type} [Field L] [Field k] (v : Valuation L NNReal)

theorem gauss_disc_isAdic (π : L) (nz : π ≠ 0) (small : v π < 1) :
    IsAdic (Ideal.span {gaussUniformizer v π small}) := by
  let I : Ideal (integralGauss v) := Ideal.span {gaussUniformizer v π small}
  have rad : 0 < (v π : ℝ) := by exact_mod_cast v.pos_iff.mpr nz
  have basis := Metric.nhds_basis_closedBall_pow (x := (0 : integralGauss v)) rad
    (show (v π : ℝ) < 1 by exact_mod_cast small)
  have ball (n : ℕ) : ((I^n : Ideal (integralGauss v)) : Set (integralGauss v)) =
      Metric.closedBall 0 ((v π : ℝ)^n) := by
    ext x
    rw [Metric.mem_closedBall]
    change x ∈ (I^n : Ideal (integralGauss v)) ↔ dist (x : unitGaussCompletion v) 0 ≤ _
    rw [dist_zero_right]
    exact gauss_mem_parameter_power v π nz small n x
  apply isAdic_iff.mpr
  constructor
  · intro n
    apply (I^n).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
    change ((I^n : Ideal (integralGauss v)) : Set (integralGauss v)) ∈ 𝓝 0
    rw [ball]
    exact basis.mem_of_mem trivial
  · intro U hU
    obtain ⟨n, _, hn⟩ := basis.mem_iff.mp hU
    exact ⟨n, (ball n) ▸ hn⟩

theorem gauss_disc_complete (π : L) (nz : π ≠ 0) (small : v π < 1) :
    IsAdicComplete (Ideal.span {gaussUniformizer v π small}) (integralGauss v) := by
  have closed : IsClosed ((integralGauss v : Subring (unitGaussCompletion v)) : Set (unitGaussCompletion v)) := by
    change IsClosed {x : unitGaussCompletion v | ‖x‖ ≤ 1}
    exact isClosed_le continuous_norm continuous_const
  exact (gauss_disc_isAdic v π nz small).isAdicComplete_iff.mpr
    ⟨closed.completeSpace_coe, inferInstance⟩

private theorem finiteBasis_complete {R V ι : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [Fintype ι] (I : Ideal R) [IsAdicComplete I R] (b : Module.Basis ι R V) :
    IsAdicComplete I V := by
  classical
  let e := b.equivFun
  let c := (AdicCompletion.congr I e).trans (AdicCompletion.piEquivOfFintype I (fun _ : ι => R))
  let p := e.toEquiv.trans (Equiv.piCongrRight fun _ : ι => (AdicCompletion.ofLinearEquiv I R).toEquiv)
  have eq (x : V) : c (AdicCompletion.of I V x) = p x := by
    funext i
    rfl
  apply AdicCompletion.of_bijective_iff.mp
  constructor
  · intro x y h
    apply p.injective
    rw [← eq, ← eq, h]
  · intro z
    obtain ⟨x, hx⟩ := p.surjective (c z)
    exact ⟨x, c.injective ((eq x).trans hx)⟩

/-- Completeness for the finite chart. The residue algebra's finite free
basis lifts by base change to the bounded Gauss ring. -/
theorem boundedChart_complete (constants : k →+* L)
    (unit : ∀ x : k, x ≠ 0 → v (constants x) = 1)
    (D : Type) [CommRing D] [Algebra k[X] D] [Module.Free k[X] D] [Module.Finite k[X] D]
    (π : L) (nz : π ≠ 0) (small : v π < 1) :
    IsAdicComplete (Ideal.span {chartUniformizer v constants unit D π small})
      (boundedConstantPullback v constants unit D) := by
  classical
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v constants unit).toAlgebra
  let B := integralGauss v ⊗[k[X]] D
  let I := Ideal.span {gaussUniformizer v π small}
  letI : IsAdicComplete I (integralGauss v) := gauss_disc_complete v π nz small
  let b := (Module.Free.chooseBasis k[X] D).baseChange (integralGauss v)
  have complete := finiteBasis_complete I b
  have h := (IsAdicComplete.map_algebraMap_iff (S := B) I B).mpr complete
  change IsAdicComplete (Ideal.span {(algebraMap (integralGauss v) B) (gaussUniformizer v π small)}) B
  simpa only [I, Ideal.map_span, Set.image_singleton] using h

end Katz.GaussChartSpecialization
