/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartInvolution
import Ree.PhaseEvaluationRingHom

/- Coupled auxiliary C2 descent on the full phase: the field
automorphism negates b and the Kummer root, while Z maps to -Z. The
complete scalar-removed phase is preserved exactly. -/
noncomputable section
namespace Ree
open Polynomial
set_option autoImplicit false

theorem quadraticChartPhase_map {K L : Type*} [Field K] [Field L]
    (phi : K →+* L) (n : ℕ) (s c b : K) :
    (quadraticChartPhase n s c b).map phi = quadraticChartPhase n (phi s) (phi c) (phi b) := by
  simp only [quadraticChartPhase, Polynomial.map_sub, Polynomial.map_comp, Polynomial.map_add,
    Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, descentPhase_map, descentPhase_eval_map]

theorem quadraticChartPhase_scaleNeg {K : Type*} [Field K] (n : ℕ) (s c b : K) :
    (quadraticChartPhase n s c (-b)).comp (-X) = quadraticChartPhase n s c b := by
  simp only [quadraticChartPhase, sub_comp, comp_assoc, C_comp, add_comp, mul_comp, X_comp,
    map_neg, neg_mul, mul_neg, neg_neg, neg_comp]

theorem quadraticChartPhase_coupled {K : Type*} [Field K]
    (phi : K →+* K) (n : ℕ) (s c b : K) (hs : phi s = s) (hc : phi c = c) (hb : phi b = -b) :
    ((quadraticChartPhase n s c b).map phi).comp (-X) = quadraticChartPhase n s c b := by
  rw [quadraticChartPhase_map, hs, hc, hb]
  exact quadraticChartPhase_scaleNeg n s c b

theorem quadraticKummerConjugate_involutive {K L : Type*} [Field K] [Field L] [Algebra K L]
    (alpha : K) (e : Ladic.QuadraticKummerAlgebra alpha ≃ₐ[K] L) :
    (e.symm.trans ((Ladic.quadraticKummerDeckEquiv alpha (-1)).trans e)) *
      (e.symm.trans ((Ladic.quadraticKummerDeckEquiv alpha (-1)).trans e)) = 1 := by
  let d := Ladic.quadraticKummerDeckEquiv alpha (-1)
  have hd : d * d = 1 := by
    change Ladic.quadraticKummerDeckAction alpha (-1) * Ladic.quadraticKummerDeckAction alpha (-1) = 1
    rw [← map_mul]
    simp
  apply AlgEquiv.ext
  intro x
  change e (d (e.symm (e (d (e.symm x))))) = x
  rw [AlgEquiv.symm_apply_apply]
  exact (congrArg e (AlgEquiv.congr_fun hd (e.symm x))).trans (e.apply_symm_apply x)

namespace LaurentTower

theorem originalQuadraticChartInvolution_involutive {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    originalQuadraticChartInvolution hn eta a * originalQuadraticChartInvolution hn eta a = 1 :=
  quadraticKummerConjugate_involutive (originalQuadraticChartKummerParameter hn eta a)
    (originalQuadraticChartKummerEquiv hn eta a)

theorem originalQuadraticChartCoupledPhase_invariant {n : ℕ} (hn : 1 ≤ n)
    (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ((originalQuadraticChartPhase hn eta a).map
      (originalQuadraticChartInvolution hn eta a).toRingHom).comp (-X) =
      originalQuadraticChartPhase hn eta a := by
  let sigma := originalQuadraticChartInvolution hn eta a
  have hs : sigma (originalQuadraticChartS hn eta a) = originalQuadraticChartS hn eta a :=
    sigma.commutes (originalFirstClusterS n)
  have hc : sigma (originalQuadraticChartCenter hn eta a) = originalQuadraticChartCenter hn eta a :=
    sigma.commutes (originalExactCriticalCenter hn eta a)
  have hb : sigma (originalQuadraticChartScale hn eta a) = -originalQuadraticChartScale hn eta a :=
    originalQuadraticChartInvolution_scale hn eta a
  exact quadraticChartPhase_coupled sigma.toRingHom n (originalQuadraticChartS hn eta a)
    (originalQuadraticChartCenter hn eta a) (originalQuadraticChartScale hn eta a) hs hc hb

end LaurentTower
end Ree
