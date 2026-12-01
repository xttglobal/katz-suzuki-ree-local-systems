/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BorelRestriction

@[expose] public noncomputable section

/-! # A concrete faithful degree-D Borel model

This is the local Borel type χ₂ ⊕ W. It is not a representation of the
full Ree group. Its degree, faithfulness and determinant are proved.
-/

namespace Ree

open Representation Module
open scoped Classical

variable (n : ℕ) {E : Type} [Field E] [CharZero E] [Fintype (ReeField n)]
  (ψ : AddChar (ReeField n) E) (hψ : ψ.IsPrimitive)

include hψ in
/-- The constructed irreducible Borel module is faithful. -/
theorem borelRepresentation_faithful : Function.Injective (borelRepresentation n ψ) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro g hg
  change g = 1
  have heq : borelRepresentation n ψ g = 1 := hg
  have hc : (borelRepresentation n ψ).character g =
      (q n : E)*((q n : E)-1) := by
    unfold Representation.character
    rw [heq]
    simp only [LinearMap.trace_one, borelRepresentation_finrank,
      Nat.cast_mul, Nat.cast_sub (q_pos n), Nat.cast_one]
  rw [borelRepresentation_character n ψ hψ] at hc
  have hq : (q n : E) ≠ 0 := Nat.cast_ne_zero.mpr (q_pos n).ne'
  have hq1 : (q n : E)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (q_gt_one n).ne')
  split_ifs at hc with hcoords hzero
  · apply SemidirectProduct.ext
    · exact ThreeGroup.ext hcoords.2.1 hcoords.2.2 hzero
    · exact hcoords.1
  · have hbad : (q n : E)^2 = 0 := by linear_combination -hc
    exact False.elim ((pow_ne_zero 2 hq) hbad)
  · exact False.elim ((mul_ne_zero hq hq1) hc.symm)

/-- The degree-D Borel model, identified with the full-group restriction in DegreeDLocalType. -/
noncomputable def borelDegreeD :
    Representation E (BorelGroup n) (E × ((ReeField n)ˣ × ReeField n → E)) :=
  (borelQuadraticLine (E := E) n).prod (borelRepresentation n ψ)

omit [CharZero E] [Fintype (ReeField n)] in
theorem borelDegreeD_finrank :
    finrank E (E × ((ReeField n)ˣ × ReeField n → E)) = D n := by
  rw [Module.finrank_prod, Module.finrank_self, borelRepresentation_finrank, D_sub_one]
  omega

include hψ in
theorem borelDegreeD_faithful : Function.Injective (borelDegreeD n ψ) := by
  intro g h heq
  apply borelRepresentation_faithful n ψ hψ
  apply LinearMap.ext
  intro f
  have hh := congrArg (fun T => (T (0,f)).2) heq
  exact hh

omit [CharZero E] in
theorem borelDegreeD_det (hn : 1 ≤ n) (g : BorelGroup n) :
    LinearMap.det (borelDegreeD n ψ g) = 1 := by
  change LinearMap.det (LinearMap.prodMap (borelQuadraticLine (E := E) n g)
    (borelRepresentation n ψ g)) = 1
  rw [LinearMap.det_prodMap, LinearMap.det_ring, borelQuadraticLine_apply, mul_one,
    borelRepresentation_det n ψ hn, ← pow_two, ← Int.cast_pow,
    quadraticChar_sq_one g.right.ne_zero, Int.cast_one]

end Ree
