/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalFiniteReeOrbitSum
import Ree.RationalInvolutionBase
import Ree.RationalInvolutionSeparation

/-! The invariant orbit sum has leading coefficient minus one at the
original marked valuation: tau + S^(q-1) has valuation strictly below
one. All other coset terms are small by the Bruhat decomposition, Weyl
pole inversion, and Borel valuation preservation. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange Matrix
open scoped Classical
set_option autoImplicit false

local instance orbitSumValuationCosetsFintype (n : ℕ) : Fintype (ReeBorelCosets n) :=
  Fintype.ofFinite _

theorem originalTameOrbitTerm_weyl_small (n : ℕ) :
    valuation n (matrixFieldAction n ⟨reeWeylGL n, reeWeyl_mem n⟩
      (originalTameOrbitTerm n)) < 1 := by
  have hp : fieldInvolution n (pole n) = invertedPole n := by
    simp only [pole, lang, map_sub, map_pow, fieldInvolution_R,
      invertedPole, invertedCoordinates_R]
  rw [matrixFieldAction_weyl]
  change valuation n (fieldInvolution n (pole n ^ (q n - 1))) < 1
  rw [map_pow, hp, map_pow, invertedPole_value]
  exact pow_lt_one₀ zero_le (uniformizer_value_lt_one n)
    (Nat.sub_pos_of_lt (q_gt_one n)).ne'

theorem originalTameCosetTerm_small (n : ℕ) (c : ReeBorelCosets n)
    (hc : c ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    valuation n (originalTameCosetTerm n c) < 1 := by
  induction c using Quotient.inductionOn' with | _ g
  have hg : g.val ∈ matrixBorelCell n ∪ matrixBigCell n :=
    (matrixGroup_bruhat n).1 ▸ g.property
  rcases hg with ⟨b, hb⟩ | ⟨⟨u, b⟩, hb⟩
  · have he : g = matrixGroupBorel n b := Subtype.ext hb.symm
    exfalso
    apply hc
    apply QuotientGroup.eq.mpr
    rw [he, mul_one]
    exact (matrixGroupBorel n).range.inv_mem ⟨b, rfl⟩
  · let ga : ReeMatrixGroup n := matrixGroupBorel n (borelWild n u)
    let gw : ReeMatrixGroup n := ⟨reeWeylGL n, reeWeyl_mem n⟩
    let gb : ReeMatrixGroup n := matrixGroupBorel n b
    have hv : g.val = (ga * gw * gb).val := by
      change g.val = klmBorelGL n (borelWild n u) * reeWeylGL n * klmBorelGL n b
      rw [klmBorelGL_wild]
      exact hb.symm
    have he : g = ga * gw * gb := Subtype.ext hv
    change valuation n (matrixFieldAction n g (originalTameOrbitTerm n)) < 1
    rw [he, map_mul, map_mul]
    change valuation n (matrixFieldAction n ga
      (matrixFieldAction n gw (matrixFieldAction n gb (originalTameOrbitTerm n)))) < 1
    rw [originalTameOrbitTerm_borel, matrixFieldAction_borel]
    change valuation n (borelGaloisEquiv n (borelWild n u)
      (matrixFieldAction n gw (originalTameOrbitTerm n))) < 1
    have hp := automorphism_preserves_valuation n
      (borelGaloisEquiv n (borelWild n u))
      (matrixFieldAction n gw (originalTameOrbitTerm n))
    change valuation n (borelGaloisEquiv n (borelWild n u)
      (matrixFieldAction n gw (originalTameOrbitTerm n))) =
        valuation n (matrixFieldAction n gw (originalTameOrbitTerm n)) at hp
    rw [hp]
    exact originalTameOrbitTerm_weyl_small n

theorem originalReeOrbitSum_leading_error (n : ℕ) :
    valuation n (originalReeOrbitSum n + originalTameOrbitTerm n) < 1 := by
  let c₀ : ReeBorelCosets n := ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
  have h₀ : originalTameCosetTerm n c₀ = originalTameOrbitTerm n := by
    change matrixFieldAction n 1 (originalTameOrbitTerm n) = _
    rw [map_one]
    rfl
  have hs := Finset.sum_erase_add (Finset.univ : Finset (ReeBorelCosets n))
    (originalTameCosetTerm n) (Finset.mem_univ c₀)
  have he : originalReeOrbitSum n + originalTameOrbitTerm n =
      - ∑ c ∈ Finset.univ.erase c₀, originalTameCosetTerm n c := by
    unfold originalReeOrbitSum
    rw [← hs, h₀]
    ring
  rw [he, (valuation n).map_neg]
  apply (valuation n).map_sum_lt one_ne_zero
  intro c hc
  exact originalTameCosetTerm_small n c (Finset.mem_erase.mp hc).1

theorem originalTameOrbitTerm_value_gt_one (n : ℕ) :
    1 < valuation n (originalTameOrbitTerm n) := by
  change 1 < LaurentTower.valuation n
    ((pole n : LaurentTower.Extension n) ^ (q n - 1))
  rw [pole_coe, map_pow]
  exact one_lt_pow₀ (LaurentTower.pole_value n).1
    (Nat.sub_pos_of_lt (q_gt_one n)).ne'

theorem originalReeOrbitSum_value (n : ℕ) :
    valuation n (originalReeOrbitSum n) = valuation n (pole n) ^ (q n - 1) := by
  have he := (valuation n).map_sub_eq_of_lt_left
    ((originalReeOrbitSum_leading_error n).trans (originalTameOrbitTerm_value_gt_one n))
  have hn : originalTameOrbitTerm n -
      (originalReeOrbitSum n + originalTameOrbitTerm n) = -originalReeOrbitSum n := by ring
  rw [hn, (valuation n).map_neg] at he
  exact he.trans ((valuation n).map_pow _ _)

theorem originalReeOrbitSum_ne_zero (n : ℕ) : originalReeOrbitSum n ≠ 0 := by
  intro hz
  have hv : 1 < valuation n (originalReeOrbitSum n) := by
    rw [originalReeOrbitSum_value]
    simpa only [originalTameOrbitTerm, map_pow] using originalTameOrbitTerm_value_gt_one n
  rw [hz, map_zero] at hv
  exact (not_lt_of_ge zero_le) hv

theorem originalReeOrbitSum_transcendental (n : ℕ) :
    Transcendental (LaurentTower.Constants n) (originalReeOrbitSum n) := by
  apply Valuation.transcendental_of_ne_one (LaurentTower.Constants n)
    (v := valuation n) _ (originalReeOrbitSum_ne_zero n)
  have hv : 1 < valuation n (originalReeOrbitSum n) := by
    rw [originalReeOrbitSum_value]
    simpa only [originalTameOrbitTerm, map_pow] using originalTameOrbitTerm_value_gt_one n
  exact hv.ne'

end Ree.RationalEquationField
