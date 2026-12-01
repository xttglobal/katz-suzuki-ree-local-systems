/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchNormalizedLeadingCoefficient
import Ree.LaurentCoordinateComparison

/-! The tame-zero quotient parameter supplies a bounded Laurent error,,
in the same completed equation base. -/
noncomputable section
namespace Ree.RationalEquationField
set_option autoImplicit false

def originalBranchLaurentParameter {n : ℕ} (hn : 1 ≤ n) : LaurentTower.Base n :=
  algebraMap (Base n) (LaurentTower.Base n)
    (originalReeOrbitSumBase n - RatFunc.C (originalOrbitTameValue hn))

def originalBranchLaurentError {n : ℕ} (hn : 1 ≤ n) : LaurentTower.Base n :=
  -originalBranchLaurentParameter hn - LaurentTower.quotient n

theorem originalBranchLaurentParameter_originalMap {n : ℕ} (hn : 1 ≤ n) :
    algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (originalBranchLaurentParameter hn) =
      ((originalReeOrbitSum n - algebraMap (LaurentTower.Constants n) (embeddedField n)
        (originalOrbitTameValue hn) : embeddedField n) : LaurentTower.Extension n) := by
  have ht : algebraMap (Base n) (LaurentTower.Extension n) (originalReeOrbitSumBase n) =
      (originalReeOrbitSum n : LaurentTower.Extension n) :=
    congrArg (fun x : embeddedField n => (x : LaurentTower.Extension n))
      (originalReeOrbitSumBase_coe n)
  have hc : algebraMap (Base n) (LaurentTower.Extension n) (RatFunc.C (originalOrbitTameValue hn)) =
      ((algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn) :
        embeddedField n) : LaurentTower.Extension n) := by
    rw [← RatFunc.algebraMap_eq_C]
    rfl
  dsimp only [originalBranchLaurentParameter]
  rw [← IsScalarTower.algebraMap_apply (Base n) (LaurentTower.Base n) (LaurentTower.Extension n),
    map_sub, ht, hc]
  rfl

theorem originalBranchLaurentError_parameter {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.quotient n + originalBranchLaurentError hn = -originalBranchLaurentParameter hn := by
  dsimp only [originalBranchLaurentError]
  ring

theorem originalBranchLaurentError_bounded {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.baseValuation n (originalBranchLaurentError hn) ≤ 1 := by
  apply (Valuation.HasExtension.val_map_le_one_iff
    (LaurentTower.baseValuation n) (LaurentTower.valuation n) _).mp
  have hT : algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (LaurentTower.quotient n) =
      (originalTameOrbitTerm n : LaurentTower.Extension n) := by
    change algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (LaurentTower.quotient n) =
      (pole n : LaurentTower.Extension n) ^ (q n - 1)
    rw [pole_coe]
    exact (LaurentTower.quotient_equation n).symm
  rw [originalBranchLaurentError, map_sub, map_neg,
    originalBranchLaurentParameter_originalMap, hT]
  change valuation n (-(originalReeOrbitSum n -
    algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) -
      originalTameOrbitTerm n) ≤ 1
  have he : -(originalReeOrbitSum n -
    algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) -
      originalTameOrbitTerm n = -((originalReeOrbitSum n -
    algebraMap (LaurentTower.Constants n) (embeddedField n) (originalOrbitTameValue hn)) +
      originalTameOrbitTerm n) := by ring
  rw [he, (valuation n).map_neg]
  exact originalOrbitBranchNormalized_error_le_one hn

end Ree.RationalEquationField
