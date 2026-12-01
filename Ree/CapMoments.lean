/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IncidenceVariance
public import Ree.CapIncidence

@[expose] public noncomputable section

/-! # Constant cap incidence at every outside singular point -/

namespace Ree

open scoped BigOperators Classical

noncomputable local instance capMomentsIndexFintype (n : ℕ) : Fintype (MatrixCosetIndex n) :=
  Fintype.ofFinite _
noncomputable local instance capMomentsQuadricFintype (n : ℕ) :
    Fintype (QuadricProjective (ReeField n)) := Fintype.ofFinite _

theorem reeCap_perp_indicator_sum (n : ℕ) (i : MatrixCosetIndex n) :
    (∑ p : QuadricProjective (ReeField n), if reeCapPerpendicular n p i then (1 : ℤ) else 0) =
      (q n : ℤ)*((q n : ℤ)+1)*((q n : ℤ)^2+1)+1 := by
  simp only [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [reeCap_perp_card_all]
  push_cast
  rfl

theorem reeCap_pair_perp_indicator_sum (n : ℕ) (i j : MatrixCosetIndex n) (hij : i ≠ j) :
    (∑ p : QuadricProjective (ReeField n),
      if reeCapPerpendicular n p i ∧ reeCapPerpendicular n p j then (1 : ℤ) else 0) =
      ((q n : ℤ)+1)*((q n : ℤ)^2+1) := by
  simp only [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  rw [reeCap_pair_perp_card_all n i j hij]
  push_cast
  rfl

theorem reeCap_square_moment (n : ℕ) :
    (∑ p : QuadricProjective (ReeField n),
      (incidenceRow (reeCapPerpendicular n) p-((q n : ℤ)^2+1))^2) =
      ((q n : ℤ)^3+1)*(1-((q n : ℤ)^2+1))^2 := by
  rw [incidence_square_moment (reeCapPerpendicular n)
    ((q n : ℤ)*((q n : ℤ)+1)*((q n : ℤ)^2+1)+1)
    (((q n : ℤ)+1)*((q n : ℤ)^2+1)) _
    (reeCap_perp_indicator_sum n) (reeCap_pair_perp_indicator_sum n)]
  rw [← Nat.card_eq_fintype_card (α := MatrixCosetIndex n),matrixCosetIndex_card,
    ← Nat.card_eq_fintype_card (α := QuadricProjective (ReeField n)),reeQuadric_projective_card]
  push_cast
  ring

theorem reeCap_outside_incidence (n : ℕ) (p : QuadricProjective (ReeField n))
    (hp : p ∉ Set.range (reeCapQuadricPoint n)) :
    incidenceRow (reeCapPerpendicular n) p = (q n : ℤ)^2+1 := by
  apply incidence_outside_constant (reeCapPerpendicular n) (reeCapQuadricPoint n)
    (reeCapQuadricPoint_injective n) (reeCapQuadricPoint_perp n) _ _ p hp
  simpa only [← Nat.card_eq_fintype_card (α := MatrixCosetIndex n),matrixCosetIndex_card,
    Nat.cast_add,Nat.cast_pow,Nat.cast_one] using reeCap_square_moment n

theorem reeCap_outside_perp_card (n : ℕ) (p : QuadricProjective (ReeField n))
    (hp : p ∉ Set.range (reeCapQuadricPoint n)) :
    Nat.card {i : MatrixCosetIndex n // reeCapPerpendicular n p i} = q n^2+1 := by
  have hh := reeCap_outside_incidence n p hp
  simp only [incidenceRow,Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card] at hh
  exact_mod_cast hh

end Ree
