/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartGaussNorm
import GaussChartEtaleLevels

/-! The integral constant chart is integrally closed inside its generic
Tate algebra when the residue algebra is reduced. The proof uses the
largest Gauss norm of a coordinate in a finite free basis. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 4000000

private theorem baseChange_coord {R S U D ι : Type} [CommRing R] [CommRing S] [CommRing U]
    [CommRing D] [Algebra R S] [Algebra R U] [Algebra R D] (f : S →ₐ[R] U)
    (b : Module.Basis ι R D) (x : S ⊗[R] D) (i : ι) :
    (b.baseChange U).repr (Algebra.TensorProduct.map f (AlgHom.id R D) x) i =
      f ((b.baseChange S).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x d => simp [Algebra.smul_def]
  | add a b ha hb => simp [ha,hb]

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "g" => (canonicalChartModel v c a r A D unit red model).generic
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce

/-- Every element of the generic ring integral over the bounded chart
belongs to the image of the bounded chart. -/
theorem boundedChart_integrallyClosed (x : T) (hx : (g).IsIntegralElem x) : ∃ b : B, g b = x := by
  classical
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  let ι := Module.Free.ChooseBasisIndex k[X] D
  let b := Module.Free.chooseBasis k[X] D
  let bB := b.baseChange (integralGauss v)
  let bT := b.baseChange (unitGaussCompletion v)
  let inc : integralGauss v →ₐ[k[X]] unitGaussCompletion v :=
    { (integralGauss v).subtype with commutes' := fun _ => rfl }
  let rd : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce, commutes' := RingHom.congr_fun red.fixesSection }
  have coord (z : B) (i : ι) : bT.repr (model (g z)) i = (bB.repr z i : unitGaussCompletion v) := by
    change bT.repr (model (model.symm _)) i = _
    rw [model.apply_symm_apply]
    exact baseChange_coord inc b z i
  have inj : Function.Injective g := by
    intro z w h
    apply bB.repr.injective
    apply Finsupp.ext
    intro i
    exact Subtype.ext ((coord z i).symm.trans ((congrArg (fun s => bT.repr (model s) i) h).trans (coord w i)))
  have mkBounded (z : T) (h : ∀ i : ι, ‖bT.repr (model z) i‖ ≤ 1) : ∃ y : B, g y = z := by
    let cvec (i : ι) : integralGauss v := ⟨_,h i⟩
    let y := bB.equivFun.symm cvec
    refine ⟨y,model.injective (bT.repr.injective ?_)⟩
    apply Finsupp.ext
    intro i
    rw [coord]
    exact congrArg Subtype.val (congrFun (bB.equivFun.apply_symm_apply cvec) i)
  by_contra bad
  have outside : ∃ i : ι, 1 < ‖bT.repr (model x) i‖ := by
    by_contra! bounded
    exact bad (mkBounded x bounded)
  obtain ⟨j,hj⟩ := outside
  obtain ⟨m,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset ι)
    (fun i => ‖bT.repr (model x) i‖) ⟨j,Finset.mem_univ _⟩
  have hm1 : 1 < ‖bT.repr (model x) m‖ := hj.trans_le (hm j (Finset.mem_univ _))
  obtain ⟨u,hu⟩ := unitGauss_norm_value v (bT.repr (model x) m)
  have hv : 1 < v u := by exact_mod_cast hu ▸ hm1
  have pos : 0 < (v u : ℝ) := by exact_mod_cast (zero_lt_one.trans hv)
  have small : v u⁻¹ < 1 := by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hv
  let s := chartUniformizer v c unit D u⁻¹ small
  let sG := polynomialUnitGaussEmbedding v (C u⁻¹)
  have gs : model (g s) = algebraMap (unitGaussCompletion v) (constantPullback v c D) sG := by
    change model (model.symm ((Algebra.TensorProduct.map inc (AlgHom.id k[X] D)) (_ ⊗ₜ[k[X]] (1 : D)))) = _
    rw [model.apply_symm_apply,Algebra.TensorProduct.map_tmul]
    rfl
  have normScaled (i : ι) :
      ‖bT.repr (model (g s * x)) i‖ = (v u : ℝ)⁻¹ * ‖bT.repr (model x) i‖ := by
    rw [map_mul,gs,← Algebra.smul_def,map_smul,Finsupp.smul_apply]
    change ‖sG * _‖ = _
    rw [show sG = polynomialUnitGaussEmbedding v (C u⁻¹) from rfl,
      unitGauss_norm_scalar,map_inv₀,NNReal.coe_inv]
  obtain ⟨y,hy⟩ := mkBounded (g s * x) (fun i => by
    rw [normScaled]
    apply (inv_mul_le_iff₀ pos).mpr
    simpa only [mul_one,← hu] using hm i (Finset.mem_univ _))
  have sy : q y = 0 := integral_scaled_reduction_zero g inj q hx
    (canonicalChart_uniformizer_reduces red model u⁻¹ small) hy
  have yr : (Algebra.TensorProduct.map rd (AlgHom.id k[X] D)) y = 0 := by
    apply (Algebra.TensorProduct.lid k[X] D).injective
    rw [map_zero]
    exact sy
  have yc : red.reduce (bB.repr y m) = 0 := by
    change rd (bB.repr y m) = 0
    rw [← baseChange_coord rd b y m,yr,map_zero,Finsupp.zero_apply]
  have mem : bB.repr y m ∈ RingHom.ker red.reduce := yc
  rw [red.kernel] at mem
  change ‖(bB.repr y m : unitGaussCompletion v)‖ < 1 at mem
  have hn := normScaled m
  rw [← hy,coord,hu,inv_mul_cancel₀ pos.ne'] at hn
  exact mem.ne hn
end Katz.GaussChartSpecialization
