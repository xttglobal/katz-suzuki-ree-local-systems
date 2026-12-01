/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelGroup
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public noncomputable section

/-! # A primitive additive character with algebraically closed coefficients -/

namespace Ree

variable (n : ℕ) (E : Type) [Field E] [CharZero E] [IsAlgClosed E]

/-- Descend mathlib's cyclotomic-valued primitive character to the
algebraically closed coefficient field. -/
noncomputable def coefficientAddChar : AddChar (ReeField n) E := by
  let ch := AddChar.FiniteField.primitiveChar (ReeField n) E
    (by rw [ringChar.eq_zero,ringChar.eq (ReeField n) 3]; norm_num)
  exact MonoidHom.compAddChar
    (IsCyclotomicExtension.algEquiv {(ch.n : ℕ)} E (CyclotomicField ch.n E) E).toMonoidHom ch.char

theorem coefficientAddChar_isPrimitive : (coefficientAddChar n E).IsPrimitive := by
  apply AddChar.IsPrimitive.compMulHom_of_isPrimitive
    (AddChar.PrimitiveAddChar.prim _)
  exact (IsCyclotomicExtension.algEquiv _ E _ E).injective

end Ree
