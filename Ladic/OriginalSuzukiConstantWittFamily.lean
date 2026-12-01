/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiCompletedWittChart
import Suzuki.WittAlgebraBaseChange
import Suzuki.QuadraticWittModel

/-! The completed cover is a scalar extension of the original
nonconstant quadratic cover over Fbar_2[w]. Its residue-cluster label is
the same label appearing in the exact stationary scalar. All assertions
use the same constructed second field and bounded Gauss chart. -/
noncomputable section
namespace Suzuki
open Polynomial
open scoped TensorProduct
set_option autoImplicit false

def originalSuzukiSecondConstantEmbedding (n : ℕ) :
    GeometricConstants →+* SecondExtension GeometricConstants n :=
  ((algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n)).comp
    (algebraMap GeometricLocalField (FirstExtension GeometricConstants n))).comp
      (algebraMap GeometricConstants GeometricLocalField)

def originalSuzukiConstantChartEmbedding (n : ℕ) :
    GeometricConstants[X] →+* originalSuzukiBoundedChartRing n :=
  (originalSuzukiBoundedChartEmbedding n).comp
    (Polynomial.mapRingHom (originalSuzukiSecondConstantEmbedding n))

instance originalSuzukiBoundedChartConstantAlgebra (n : ℕ) :
    Algebra GeometricConstants[X] (originalSuzukiBoundedChartRing n) :=
  (originalSuzukiConstantChartEmbedding n).toAlgebra

def originalSuzukiConstantQuadraticPhase (n : ℕ) (z : (SuzukiField n)ˣ) :
    W₂ GeometricConstants[X] :=
  Q n (C (geometricFiniteEmbedding n z ^ (e n - 1)) * X)

theorem originalSuzukiConstantQuadraticPhase_baseChange (n : ℕ) (z : (SuzukiField n)ˣ) :
    W₂.map (algebraMap GeometricConstants[X] (originalSuzukiBoundedChartRing n))
      (originalSuzukiConstantQuadraticPhase n z) = originalSuzukiCompletedQuadraticPhase n z := by
  change W₂.map ((originalSuzukiBoundedChartEmbedding n).comp
    (Polynomial.mapRingHom (originalSuzukiSecondConstantEmbedding n)))
      (Q n (C (geometricFiniteEmbedding n z ^ (e n - 1)) * X)) = _
  rw [← W₂.map_comp, map_Q]
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X]
  rw [map_pow]
  rfl

theorem originalSuzukiConstantQuadraticPhase_nonconstant (n : ℕ) (z : (SuzukiField n)ˣ) :
    W₂.classMap (originalSuzukiConstantQuadraticPhase n z) ≠ 0 ∧
      ((originalSuzukiConstantQuadraticPhase n z).coeff 0).natDegree = 1 := by
  refine ⟨geometric_quadratic_model_class_ne_zero n z, ?_⟩
  change (C (geometricFiniteEmbedding n z ^ (e n - 1)) * X).natDegree = 1
  rw [natDegree_C_mul (pow_ne_zero _
    ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero)), natDegree_X]

theorem originalSuzukiClusterCompletedChart_coboundary (n : ℕ) (hn : 1 ≤ n)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    ∃ b : W₂ (originalSuzukiBoundedChartRing n),
      originalSuzukiCompletedPhase n
        (firstClusterCenter GeometricConstants n hn (geometricFiniteEmbedding n) z t) =
          originalSuzukiCompletedQuadraticPhase n z + W₂.artinSchreier b := by
  let a := firstClusterCenter GeometricConstants n hn (geometricFiniteEmbedding n) z t
  let ρ := algebraMap (FirstExtension GeometricConstants n) (SecondExtension GeometricConstants n)
  let Φ := Polynomial.mapRingHom ρ
  obtain ⟨b, E, hE, hid⟩ := firstClusterCenter_wittChart_positive_error
    GeometricConstants n (geometricFiniteEmbedding n) hn z t
  obtain ⟨b₀, hb₀⟩ := geometric_second_center_phase_coboundary n hn a
    (firstClusterCenter_isRoot GeometricConstants n hn (geometricFiniteEmbedding n) z t)
  have hh := congrArg (W₂.map Φ) hid
  dsimp only [Φ] at hh
  simp only [map_add, map_wittChartPhase, map_wittPolynomial_constant, map_Q, map_localPhase,
    W₂.map_artinSchreier, Polynomial.coe_mapRingHom, Polynomial.map_mul, map_C, map_X, map_pow ρ] at hh
  change wittChartPhase n (secondS GeometricConstants n) (ρ a) =
    W₂.map C (localPhase n (secondS GeometricConstants n) (ρ a)) +
      Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) +
        W₂.map Φ E + W₂.artinSchreier (W₂.map Φ b) at hh
  have hsmall : ∀ i : Fin 2, ∀ j : ℕ,
      originalSuzukiSecondRealValuation n (((W₂.map Φ E).coeff i).coeff j) < 1 := by
    intro i j
    apply (Ladic.discreteRealValuation_strict (secondValuation GeometricConstants n) _).mpr
    rw [map_wittPolynomial_coeff]
    have hx := (Valuation.HasExtension.val_map_lt_iff
      (firstValuation GeometricConstants n) (secondValuation GeometricConstants n)
        ((E.coeff i).coeff j) 1).mpr (by simpa only [map_one] using hE i j)
    simpa only [map_one] using hx
  have hsecond : wittChartPhase n (secondS GeometricConstants n) (ρ a) =
      Q n (C (secondConstants GeometricConstants n (geometricFiniteEmbedding n) z ^ (e n - 1)) * X) +
        W₂.map Φ E + W₂.artinSchreier (W₂.map Φ b + W₂.map C b₀) := by
    rw [hh, ← hb₀, W₂.map_artinSchreier, map_add]
    abel
  obtain ⟨g, hg⟩ := Ladic.unitGaussWittPositiveError_coboundary
    (originalSuzukiSecondRealValuation n) (W₂.map Φ E) hsmall
  refine ⟨W₂.map (originalSuzukiBoundedChartEmbedding n) (W₂.map Φ b + W₂.map C b₀) + g, ?_⟩
  have hc := congrArg (W₂.map (originalSuzukiBoundedChartEmbedding n)) hsecond
  change originalSuzukiCompletedPhase n a = _ at hc
  rw [map_add, map_add, W₂.map_artinSchreier] at hc
  rw [hc]
  simp only [map_add, hg]
  dsimp only [originalSuzukiCompletedQuadraticPhase, originalSuzukiBoundedChartEmbedding]
  abel

theorem originalSuzukiClusterCompletedChart_constantFamily (n : ℕ) (hn : 1 ≤ n)
    (z : (SuzukiField n)ˣ) (t : {t : SuzukiField n // V n t = 0}) :
    Nonempty (WittAlgebra (originalSuzukiCompletedPhase n
      (firstClusterCenter GeometricConstants n hn (geometricFiniteEmbedding n) z t))
        ≃ₐ[originalSuzukiBoundedChartRing n]
      (originalSuzukiBoundedChartRing n ⊗[GeometricConstants[X]]
        WittAlgebra (originalSuzukiConstantQuadraticPhase n z))) := by
  obtain ⟨b, hb⟩ := originalSuzukiClusterCompletedChart_coboundary n hn z t
  have econst := wittBaseChangeEquiv (B := originalSuzukiBoundedChartRing n)
    (originalSuzukiConstantQuadraticPhase n z)
  rw [originalSuzukiConstantQuadraticPhase_baseChange] at econst
  exact ⟨(wittCoboundaryEquiv _ _ b hb).trans econst.symm⟩

end Suzuki
