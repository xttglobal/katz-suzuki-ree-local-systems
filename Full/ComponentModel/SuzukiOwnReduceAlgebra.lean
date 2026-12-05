/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.DiscChartLift
import Suzuki.WittDeck

/-! # Own-disc reduction: generic algebra

* `artinSchreier_kernel_domain`: in a domain of characteristic two, `℘(d) = 0` in `W₂` forces
  `d = wittConstant b` for some `b ∈ W₂(𝔽₂)`; hence two solutions of the same Witt equation
  differ by such a constant (`witt_solution_difference`).
* `chartIntegralHom` (`O⟨w⟩ → B = O⟨w⟩ ⊗ D`) and, for a canonical chart model with Witt residue
  algebra: its generic image is the scalar (`canonicalGeneric_chartIntegral`), its reduction is the
  Gauss reduction (`canonicalReduce_chartIntegral`); a chart lift of a map compatible with
  `discCoord` restricts on `O[X]` to `chartIntegralHom ∘ integralPolynomial`
  (`chartLift_algebraMap`); and the Gauss reduction of `integralPolynomial` is coefficientwise
  reduction along any section-compatible residue map (`gaussReduce_integralPolynomial`).
-/
noncomputable section
open Polynomial Ladic Katz.GaussChartSpecialization Suzuki Suzuki.ChartImage Katz.ComponentModel
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

namespace Suzuki

theorem sq_add_self_eq_zero_cast {S : Type*} [CommRing S] [IsDomain S] [CharP S 2] (t : S)
    (h : t ^ 2 + t = 0) : ∃ x : ZMod 2, ZMod.castHom (dvd_refl 2) S x = t := by
  have hm : t * (t + 1) = 0 := by rw [← h]; ring
  rcases mul_eq_zero.mp hm with h0 | h1
  · exact ⟨0, by rw [map_zero, h0]⟩
  · refine ⟨1, ?_⟩
    rw [map_one, eq_neg_of_add_eq_zero_left h1, CharTwo.neg_eq]

/-- The kernel of `℘` on `W₂` of a domain is `W₂(𝔽₂)`. -/
theorem artinSchreier_kernel_domain {S : Type*} [CommRing S] [IsDomain S] [CharP S 2] (d : W₂ S)
    (hd : W₂.artinSchreier d = 0) : ∃ b : W₂ (ZMod 2), d = wittConstant b := by
  rw [W₂.eq_pair d, W₂.artinSchreier_pair] at hd
  have h0 : d.coeff 0 ^ 2 + d.coeff 0 = 0 := by
    have := congrArg (fun x : W₂ S => x.coeff 0) hd
    simpa using this
  have h1 : d.coeff 1 ^ 2 + d.coeff 1 + d.coeff 0 ^ 2 + d.coeff 0 ^ 3 = 0 := by
    have := congrArg (fun x : W₂ S => x.coeff 1) hd
    simpa using this
  have h1' : d.coeff 1 ^ 2 + d.coeff 1 = 0 := by linear_combination h1 - d.coeff 0 * h0
  obtain ⟨x0, hx0⟩ := sq_add_self_eq_zero_cast _ h0
  obtain ⟨x1, hx1⟩ := sq_add_self_eq_zero_cast _ h1'
  refine ⟨W₂.pair x0 x1, ?_⟩
  rw [wittConstant, W₂.map_pair]
  ext
  · exact hx0.symm
  · exact hx1.symm

/-- Two solutions of the same length-two Witt equation in a domain differ by a constant. -/
theorem witt_solution_difference {S : Type*} [CommRing S] [IsDomain S] [CharP S 2] (s s' : W₂ S)
    (h : W₂.artinSchreier s' = W₂.artinSchreier s) : ∃ b : W₂ (ZMod 2), s' = s + wittConstant b := by
  obtain ⟨b, hb⟩ := artinSchreier_kernel_domain (s' - s) (by rw [map_sub, h, sub_self])
  exact ⟨b, by rw [← hb, add_sub_cancel]⟩

end Suzuki

namespace Suzuki.ChartImage

section Integral
variable {L k : Type} [Field L] [Field k]
  (v : Valuation L NNReal) (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
  (D : Type) [CommRing D] [Algebra k[X] D]

/-- `O⟨w⟩ → B = O⟨w⟩ ⊗_{k[X]} D`. -/
def chartIntegralHom : integralGauss v →+* boundedConstantPullback v c unit D := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact Algebra.TensorProduct.includeLeftRingHom

end Integral

variable {L k : Type} [Field L] [Field k] [CharP L 2] [CharP k 2]
  {v : Valuation L NNReal} {c : k →+* L}
  {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
  {A : Type} [CommRing A] [Algebra L[X] A] (φ : W₂ k[X])
  (red : GaussSectionReduction v c unit) (chosen : ChartModelEquiv v c a r A (WittAlgebra φ))

theorem canonicalGeneric_chartIntegral (g : integralGauss v) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic
        (chartIntegralHom v c unit (WittAlgebra φ) g) =
      (by
        letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
        exact algebraMap (unitGaussCompletion v) (finitePullback v a r A) (g : unitGaussCompletion v)) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  change chosen.symm ((g : unitGaussCompletion v) ⊗ₜ[k[X]] (1 : WittAlgebra φ)) =
    algebraMap (unitGaussCompletion v) (finitePullback v a r A) (g : unitGaussCompletion v)
  have h1 : ((g : unitGaussCompletion v) ⊗ₜ[k[X]] (1 : WittAlgebra φ)) =
      algebraMap (unitGaussCompletion v) (constantPullback v c (WittAlgebra φ))
        (g : unitGaussCompletion v) := by
    rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  rw [h1, AlgEquiv.commutes]

theorem canonicalReduce_chartIntegral (g : integralGauss v) :
    (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).reduce
        (chartIntegralHom v c unit (WittAlgebra φ) g) =
      algebraMap k[X] (WittAlgebra φ) (red.reduce g) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  change (Algebra.TensorProduct.lid k[X] (WittAlgebra φ)) ((Algebra.TensorProduct.map _ _
    (g ⊗ₜ[k[X]] (1 : WittAlgebra φ)))) = _
  rw [Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.lid_tmul, Algebra.smul_def, map_one,
    mul_one]
  rfl

/-- A chart lift of a map compatible with the disc coordinate is, on `O[X]`, the inclusion
of integral polynomials. -/
theorem chartLift_algebraMap {R : Type} [CommRing R] [Algebra v.valuationSubring[X] R]
    (ψ : R →+* A)
    (hψ : ψ.comp (algebraMap v.valuationSubring[X] R) = (algebraMap L[X] A).comp (discCoord v a r))
    (χ : R →+* boundedConstantPullback v c unit (WittAlgebra φ))
    (hχ : (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).generic.comp χ =
      (canonicalChartModel v c a r A (WittAlgebra φ) unit red chosen).restrict.comp ψ) :
    χ.comp (algebraMap v.valuationSubring[X] R) =
      (chartIntegralHom v c unit (WittAlgebra φ)).comp (integralPolynomial v) := by
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  apply RingHom.ext
  intro q
  apply canonicalGeneric_injective φ red chosen
  rw [RingHom.comp_apply, RingHom.comp_apply, canonicalGeneric_chartIntegral]
  have e1 := RingHom.congr_fun hχ (algebraMap _ R q)
  rw [RingHom.comp_apply, RingHom.comp_apply] at e1
  rw [e1, ← RingHom.comp_apply ψ, hψ, RingHom.comp_apply]
  have e2 := RingHom.congr_fun (coordinate_discCoord v a r) q
  rw [RingHom.comp_apply, RingHom.comp_apply] at e2
  change (Algebra.TensorProduct.includeRight : A →ₐ[L[X]] unitGaussCompletion v ⊗[L[X]] A)
    (algebraMap L[X] A (discCoord v a r q)) = _
  rw [AlgHom.commutes, Algebra.TensorProduct.algebraMap_apply]
  change algebraMap (unitGaussCompletion v) (finitePullback v a r A)
    (coordinate v a r (discCoord v a r q)) = _
  rw [e2]
  rfl

theorem norm_gaussConstant (x : L) : ‖polynomialUnitGaussEmbedding v (C x)‖ = (v x : ℝ) := by
  rw [polynomialUnitGaussEmbedding_norm, gaussNorm_C]
  rfl

/-- Gauss reduction of integral polynomials is coefficientwise reduction. -/
theorem gaussReduce_integralPolynomial (s : v.valuationSubring →+* k)
    (hs : ∀ o : v.valuationSubring, v ((o : L) - c (s o)) < 1) :
    red.reduce.comp (integralPolynomial v) = Polynomial.mapRingHom s := by
  have hsec := red.fixesSection
  apply Polynomial.ringHom_ext
  · intro o
    have hfix := RingHom.congr_fun hsec (C (s o))
    rw [RingHom.comp_apply, RingHom.id_apply] at hfix
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, ← hfix, ← sub_eq_zero,
      ← map_sub]
    change _ ∈ RingHom.ker red.reduce
    rw [red.kernel]
    change ‖polynomialUnitGaussEmbedding v ((C o).map v.valuationSubring.subtype) -
      polynomialUnitGaussEmbedding v ((C (s o)).map c)‖ < 1
    rw [Polynomial.map_C, Polynomial.map_C, ← map_sub, ← C_sub, norm_gaussConstant]
    exact_mod_cast hs o
  · have hfix := RingHom.congr_fun hsec X
    rw [RingHom.comp_apply, RingHom.id_apply] at hfix
    rw [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, ← hfix]
    congr 1
    apply Subtype.ext
    change polynomialUnitGaussEmbedding v (X.map v.valuationSubring.subtype) =
      polynomialUnitGaussEmbedding v (X.map c)
    rw [Polynomial.map_X, Polynomial.map_X]

end Suzuki.ChartImage

#print axioms Suzuki.witt_solution_difference
#print axioms Suzuki.ChartImage.canonicalReduce_chartIntegral
#print axioms Suzuki.ChartImage.chartLift_algebraMap
#print axioms Suzuki.ChartImage.gaussReduce_integralPolynomial
