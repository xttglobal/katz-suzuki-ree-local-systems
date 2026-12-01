/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalFiniteEquationFieldAction
import Ree.GrossTameInertiaDegree

/-! An explicit full-Ree invariant in the same finite equation field. We
sum over Borel cosets, rather than over the group (whose Borel order
vanishes in characteristic three). -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
open scoped Classical
set_option autoImplicit false

local instance orbitSumCosetsFintype (n : ℕ) : Fintype (ReeBorelCosets n) :=
  Fintype.ofFinite _

def originalTameOrbitTerm (n : ℕ) : embeddedField n := pole n ^ (q n - 1)

theorem originalTameOrbitTerm_borel (n : ℕ) (b : BorelGroup n) :
    matrixFieldAction n (matrixGroupBorel n b) (originalTameOrbitTerm n) =
      originalTameOrbitTerm n := by
  change matrixFieldAction n (matrixGroupBorel n b) (pole n ^ (q n - 1)) =
    pole n ^ (q n - 1)
  rw [quotient_equation, matrixFieldAction_borel]
  change borelGaloisEquiv n b (algebraMap (Base n) (embeddedField n) (quotient n)) =
    algebraMap (Base n) (embeddedField n) (quotient n)
  exact (borelGaloisEquiv n b).commutes (quotient n)

def originalTameCosetTerm (n : ℕ) (x : ReeBorelCosets n) : embeddedField n :=
  Quotient.liftOn' x
    (fun g => matrixFieldAction n g (originalTameOrbitTerm n))
    (by
      intro c d hcd
      obtain ⟨b, hb⟩ := QuotientGroup.leftRel_apply.mp hcd
      have hd : d = c * matrixGroupBorel n b := by rw [hb, mul_inv_cancel_left]
      rw [hd, map_mul]
      change matrixFieldAction n c (originalTameOrbitTerm n) =
        matrixFieldAction n c (matrixFieldAction n (matrixGroupBorel n b)
          (originalTameOrbitTerm n))
      rw [originalTameOrbitTerm_borel])

theorem originalTameCosetTerm_smul (n : ℕ) (g : ReeMatrixGroup n)
    (x : ReeBorelCosets n) :
    originalTameCosetTerm n (g • x) = matrixFieldAction n g (originalTameCosetTerm n x) := by
  induction x using Quotient.inductionOn' with | _ c
  change matrixFieldAction n (g * c) (originalTameOrbitTerm n) = _
  rw [map_mul]
  rfl

def originalReeOrbitSum (n : ℕ) : embeddedField n :=
  - ∑ c : ReeBorelCosets n, originalTameCosetTerm n c

theorem originalReeOrbitSum_fixed (n : ℕ) (g : ReeMatrixGroup n) :
    matrixFieldAction n g (originalReeOrbitSum n) = originalReeOrbitSum n := by
  unfold originalReeOrbitSum
  rw [map_neg, map_sum]
  congr 1
  calc
    ∑ c : ReeBorelCosets n, matrixFieldAction n g (originalTameCosetTerm n c) =
        ∑ c : ReeBorelCosets n, originalTameCosetTerm n (g • c) := by
      apply Finset.sum_congr rfl
      intro c _
      exact (originalTameCosetTerm_smul n g c).symm
    _ = ∑ c : ReeBorelCosets n, originalTameCosetTerm n c :=
      Equiv.sum_comp (MulAction.toPerm g) (originalTameCosetTerm n)

theorem originalReeOrbitSum_mem_invariants (n : ℕ) :
    originalReeOrbitSum n ∈ reeInvariantField n :=
  (mem_reeInvariantField_iff n _).mpr (originalReeOrbitSum_fixed n)

theorem originalTameOrbitTerm_mem_finite (n : ℕ) :
    originalTameOrbitTerm n ∈ originalFiniteEquationField n := by
  have hR := (originalFiniteEquationField_coordinates n).1
  exact (originalFiniteEquationField n).toSubfield.pow_mem
    ((originalFiniteEquationField n).sub_mem
      ((originalFiniteEquationField n).toSubfield.pow_mem hR (q n)) hR) (q n - 1)

theorem originalReeOrbitSum_mem_finite (n : ℕ) :
    originalReeOrbitSum n ∈ originalFiniteEquationField n := by
  apply (originalFiniteEquationField n).neg_mem
  apply (originalFiniteEquationField n).sum_mem
  intro c _
  induction c using Quotient.inductionOn' with | _ g
  exact originalFiniteEquationField_stable n g _ (originalTameOrbitTerm_mem_finite n)

end Ree.RationalEquationField
