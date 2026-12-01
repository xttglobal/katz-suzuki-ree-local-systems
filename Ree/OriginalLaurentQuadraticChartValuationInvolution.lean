/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticChartRealValuation
import Ree.OriginalLaurentQuadraticChartInvolution
import Ladic.ValuationPowerBasisSignIsometry

/-! The quadratic Galois involution preserves its valuation and real
normalization. The coefficient norm used in the convergent full-disc AS
gauge therefore retains the C2 geometry. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false
variable {n : ℕ} (hn : 1 ≤ n) (eta : (FiniteConstants n)ˣ) (a : FiniteConstants n)

theorem originalQuadraticChartInvolution_valuePole :
    originalQuadraticChartInvolution hn eta a (originalQuadraticValuePole hn eta a) =
      -originalQuadraticValuePole hn eta a := by
  simp only [originalQuadraticValuePole, map_div₀, map_pow,
    (originalQuadraticChartInvolution hn eta a).commutes,
    originalQuadraticChartInvolution_KummerRoot, neg_div]

theorem originalQuadraticChartInvolution_preserves_valuation
    (x : originalQuadraticChartField hn eta a) :
    originalQuadraticChartValuation hn eta a (originalQuadraticChartInvolution hn eta a x) =
      originalQuadraticChartValuation hn eta a x :=
  Ladic.valuationPowerBasis_sign_automorphism (originalQuadraticChartValuation hn eta a)
    (originalQuadraticValuePole hn eta a) 2 (originalQuadraticValuePole_value_gt_one hn eta a)
    (originalQuadraticValuePole_base_values hn eta a)
    (originalQuadraticChartField_degree_two hn eta a).symm
    (originalQuadraticChartInvolution hn eta a) (originalQuadraticChartInvolution_valuePole hn eta a) x

theorem originalQuadraticChartInvolution_preserves_real_valuation
    (x : originalQuadraticChartField hn eta a) :
    originalQuadraticChartRealValuation hn eta a (originalQuadraticChartInvolution hn eta a x) =
      originalQuadraticChartRealValuation hn eta a x := by
  apply (Valuation.IsEquiv.eq_iff (originalQuadraticChartRealValuation_isEquiv hn eta a)).mp
  exact originalQuadraticChartInvolution_preserves_valuation hn eta a x

end Ree.LaurentTower
