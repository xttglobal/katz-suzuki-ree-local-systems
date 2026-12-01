/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalEquationConstantSemilinearity
import Ree.GrossInvariantField
import Ladic.SemilinearProjectiveRowCommutation
import Mathlib.FieldTheory.Perfect

/-! The coefficient q-Frobenius, normalized to fix R,U,V, commutes with
the same full Ree action and preserves its invariant quotient field. The
constant automorphism is explicit, not supplied by finite descent. A
normalized rational quotient parameter is still needed. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange Matrix
open scoped Classical
set_option autoImplicit false
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def originalEquationQFrobeniusConstants (n : ℕ) :
    LaurentTower.Constants n ≃+* LaurentTower.Constants n :=
  iterateFrobeniusEquiv (LaurentTower.Constants n) 3 (2 * n + 1)

theorem originalEquationQFrobeniusConstants_finite (n : ℕ) (c : ReeField n) :
    originalEquationQFrobeniusConstants n
      (algebraMap (ReeField n) (LaurentTower.Constants n) c) =
        algebraMap (ReeField n) (LaurentTower.Constants n) c := by
  letI : Fintype (ReeField n) := Fintype.ofFinite _
  have hc : Fintype.card (ReeField n) = q n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * n + 1) (by omega)
  change (algebraMap (ReeField n) (LaurentTower.Constants n) c) ^ q n = _
  rw [← map_pow, ← hc, FiniteField.pow_card]

def originalEquationQFrobenius (n : ℕ) : embeddedField n ≃+* embeddedField n :=
  originalEquationConstantSemilinear n (originalEquationQFrobeniusConstants n)

theorem originalEquationQFrobenius_commutes (n : ℕ) (g : ReeMatrixGroup n)
    (x : embeddedField n) :
    originalEquationQFrobenius n (matrixFieldAction n g x) =
      matrixFieldAction n g (originalEquationQFrobenius n x) := by
  let f := originalEquationQFrobenius n
  have hv (i : Fin 7) : f (involutionRow n (coordinates n) i) =
      involutionRow n (coordinates n) i := by
    have he := congrFun (map_involutionRow f.toRingHom n (coordinates n)) i
    have hc : mapCoordinates f.toRingHom (coordinates n) = coordinates n :=
      originalEquationConstantSemilinear_coordinates n (originalEquationQFrobeniusConstants n)
    rw [hc] at he
    exact he.symm
  have hM (g : GL (Fin 7) (ReeField n)) (i j : Fin 7) :
      f (matrixCoefficientHom n g i j) = matrixCoefficientHom n g i j := by
    change f (algebraMap (LaurentTower.Constants n) (embeddedField n)
      (algebraMap (ReeField n) (LaurentTower.Constants n)
        (frobenius (ReeField n) 3 ((g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j)))) = _
    let c : ReeField n :=
      frobenius (ReeField n) 3 ((g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j)
    have he := originalEquationConstantSemilinear_constant n
      (originalEquationQFrobeniusConstants n)
      (algebraMap (ReeField n) (LaurentTower.Constants n) c)
    rw [originalEquationQFrobeniusConstants_finite] at he
    exact he
  exact Ladic.semilinear_projectiveRow_commutes
    (originalEquationQFrobeniusConstants n) f
    (originalEquationConstantSemilinear_constant n (originalEquationQFrobeniusConstants n))
    (matrixCoefficientHom n) (involutionRow n (coordinates n))
    (matrixCoefficientHom_fixed n) (equationRow_rigid n) hv hM
    g.val (matrixFieldAction n g) (matrixFieldAction_compatible n g) x

theorem originalEquationQFrobenius_preserves_invariants (n : ℕ) (x : embeddedField n)
    (hx : x ∈ reeInvariantField n) : originalEquationQFrobenius n x ∈ reeInvariantField n := by
  apply (mem_reeInvariantField_iff n _).mpr
  intro g
  exact (originalEquationQFrobenius_commutes n g x).symm.trans
    (congrArg (originalEquationQFrobenius n) ((mem_reeInvariantField_iff n x).mp hx g))

private theorem qFrobenius_inverse_preserves_invariants (n : ℕ) (x : embeddedField n)
    (hx : x ∈ reeInvariantField n) :
    (originalEquationQFrobenius n).symm x ∈ reeInvariantField n := by
  apply (mem_reeInvariantField_iff n _).mpr
  intro g
  apply (originalEquationQFrobenius n).injective
  rw [originalEquationQFrobenius_commutes,
    (originalEquationQFrobenius n).apply_symm_apply,
    (mem_reeInvariantField_iff n x).mp hx g]

def originalInvariantQFrobenius (n : ℕ) : reeInvariantField n ≃+* reeInvariantField n where
  toFun x := ⟨originalEquationQFrobenius n x.val,
    originalEquationQFrobenius_preserves_invariants n x.val x.property⟩
  invFun x := ⟨(originalEquationQFrobenius n).symm x.val,
    qFrobenius_inverse_preserves_invariants n x.val x.property⟩
  left_inv x := Subtype.ext ((originalEquationQFrobenius n).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((originalEquationQFrobenius n).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext (map_mul (originalEquationQFrobenius n) x.val y.val)
  map_add' x y := Subtype.ext (map_add (originalEquationQFrobenius n) x.val y.val)

theorem originalInvariantQFrobenius_coe (n : ℕ) (x : reeInvariantField n) :
    (originalInvariantQFrobenius n x : embeddedField n) = originalEquationQFrobenius n x.val := rfl

end Ree.RationalEquationField
