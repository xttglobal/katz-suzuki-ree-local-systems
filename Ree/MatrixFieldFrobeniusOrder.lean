/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixFieldAutomorphismAction
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.GroupTheory.OrderOfElement

/-! Exact orders of the coefficient-field Frobenius actions on the Ree
matrix group, including every power of Frobenius. This constructs the field
action required for the arithmetic statement; proving its outer image and
realizing arithmetic monodromy remain separate. -/

@[expose] public noncomputable section
namespace Ree
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (n : ℕ)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

def reePrimeFieldAutToRingAut :
    (ReeField n ≃ₐ[ZMod 3] ReeField n) →* RingAut (ReeField n) where
  toFun σ := σ.toRingEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

theorem reePrimeFieldAutToRingAut_injective :
    Function.Injective (reePrimeFieldAutToRingAut n) := by
  intro σ τ h
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun e : RingAut (ReeField n) => e x) h

def actualReeFieldFrobenius : RingAut (ReeField n) :=
  reePrimeFieldAutToRingAut n
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) (ReeField n))

theorem actualReeFieldFrobenius_order :
    orderOf (actualReeFieldFrobenius n) = 2 * n + 1 := by
  letI : Fintype (ReeField n) := Fintype.ofFinite _
  rw [actualReeFieldFrobenius,
    orderOf_injective (reePrimeFieldAutToRingAut n)
      (reePrimeFieldAutToRingAut_injective n),
    FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic]
  exact GaloisField.finrank 3 (by omega)

def actualReeMatrixFrobenius : MulAut (ReeMatrixGroup n) :=
  matrixFieldAutomorphismAction n (actualReeFieldFrobenius n)

theorem actualReeMatrixFrobenius_order :
    orderOf (actualReeMatrixFrobenius n) = 2 * n + 1 := by
  rw [actualReeMatrixFrobenius,
    orderOf_injective (matrixFieldAutomorphismAction n)
      (matrixFieldAutomorphismAction_faithful n)]
  exact actualReeFieldFrobenius_order n

theorem actualReeMatrixFrobenius_power_order (m : ℕ) :
    orderOf (actualReeMatrixFrobenius n ^ m) =
      (2 * n + 1) / Nat.gcd (2 * n + 1) m := by
  have hf : IsOfFinOrder (actualReeMatrixFrobenius n) :=
    orderOf_pos_iff.mp (by rw [actualReeMatrixFrobenius_order]; omega)
  rw [hf.orderOf_pow, actualReeMatrixFrobenius_order]

end Ree
