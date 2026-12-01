/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ValuedReeWeylParameterBound
import Ree.OriginalFiniteReeOrbitSum

/-! Every field valuation for which the original tame parameter is a
unit bounds the same full-Ree invariant. This directly excludes finite
nonzero base poles, with no curve/stalk or normalized-ring unit factory. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
open scoped Classical
set_option autoImplicit false
local instance valuativeOrbitCosetsFintype (n : ℕ) : Fintype (ReeBorelCosets n) :=
  Fintype.ofFinite _
variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]

theorem originalPole_valuation_eq_one_of_tame_unit (n : ℕ)
    (v : Valuation (embeddedField n) Γ) (hT : v (originalTameOrbitTerm n) = 1) :
    v (pole n) = 1 := by
  change v (pole n ^ (q n - 1)) = 1 at hT
  rw [map_pow] at hT
  exact (pow_eq_one_iff_of_nonneg zero_le
    (Nat.ne_of_gt (Nat.sub_pos_of_lt (q_gt_one n)))).mp hT

theorem originalTameOrbitTerm_weyl_valuation_le_one (n : ℕ)
    (v : Valuation (embeddedField n) Γ) (hT : v (originalTameOrbitTerm n) = 1) :
    v (matrixFieldAction n ⟨reeWeylGL n, reeWeyl_mem n⟩
      (originalTameOrbitTerm n)) ≤ 1 := by
  have hS := originalPole_valuation_eq_one_of_tame_unit n v hT
  have hb := valuedRee_weyl_parameter_le_one v n (pole n) (coordinates n) (equations n) hS
  have hR := congrArg Coordinates.R (fieldInvolution_coordinates n)
  change fieldInvolution n (coordinates n).R = (involutionCoordinates n (coordinates n)).R at hR
  have hp : fieldInvolution n (pole n) =
      lang n (involutionCoordinates n (coordinates n)).R := by
    rw [← (equations n).1]
    simp only [lang, map_sub, map_pow, hR]
  rw [matrixFieldAction_weyl]
  change v (fieldInvolution n (pole n ^ (q n - 1))) ≤ 1
  rw [map_pow, hp, map_pow]
  exact pow_le_one₀ zero_le hb

theorem originalTameCosetTerm_valuation_le_one (n : ℕ)
    (v : Valuation (embeddedField n) Γ) (hT : v (originalTameOrbitTerm n) = 1)
    (c : ReeBorelCosets n) : v (originalTameCosetTerm n c) ≤ 1 := by
  induction c using Quotient.inductionOn' with | _ g
  change v (matrixFieldAction n g (originalTameOrbitTerm n)) ≤ 1
  have hg : g.val ∈ matrixBorelCell n ∪ matrixBigCell n :=
    (matrixGroup_bruhat n).1 ▸ g.property
  rcases hg with ⟨b, hb⟩ | ⟨⟨u, b⟩, hb⟩
  · have he : g = matrixGroupBorel n b := Subtype.ext hb.symm
    rw [he, originalTameOrbitTerm_borel]
    exact hT.le
  · let ga : ReeMatrixGroup n := matrixGroupBorel n (borelWild n u)
    let gw : ReeMatrixGroup n := ⟨reeWeylGL n, reeWeyl_mem n⟩
    let gb : ReeMatrixGroup n := matrixGroupBorel n b
    have he : g = ga * gw * gb := by
      apply Subtype.ext
      change g.val = klmBorelGL n (borelWild n u) * reeWeylGL n * klmBorelGL n b
      rw [klmBorelGL_wild]
      exact hb.symm
    rw [he, map_mul, map_mul]
    change v (matrixFieldAction n ga
      (matrixFieldAction n gw (matrixFieldAction n gb (originalTameOrbitTerm n)))) ≤ 1
    rw [originalTameOrbitTerm_borel]
    let w : Valuation (embeddedField n) Γ :=
      v.comap (matrixFieldAction n ga).toRingEquiv.toRingHom
    have hTw : w (originalTameOrbitTerm n) = 1 := by
      change v (matrixFieldAction n (matrixGroupBorel n (borelWild n u))
        (originalTameOrbitTerm n)) = 1
      rw [originalTameOrbitTerm_borel]
      exact hT
    exact originalTameOrbitTerm_weyl_valuation_le_one n w hTw

theorem originalReeOrbitSum_valuation_le_one (n : ℕ)
    (v : Valuation (embeddedField n) Γ) (hT : v (originalTameOrbitTerm n) = 1) :
    v (originalReeOrbitSum n) ≤ 1 := by
  unfold originalReeOrbitSum
  rw [v.map_neg]
  exact v.map_sum_le (fun c _ => originalTameCosetTerm_valuation_le_one n v hT c)

end Ree.RationalEquationField
