/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapPerpendicular

@[expose] public noncomputable section

/-! # Cap indices embedded in the ambient singular point set -/

namespace Ree

open scoped Classical

noncomputable def reeCapQuadricPoint (n : ℕ) (i : MatrixCosetIndex n) :
    QuadricProjective (ReeField n) := ⟨reeCapPoint n i,reeCapPoint_rep_singular n i⟩

theorem reeCapQuadricPoint_injective (n : ℕ) : Function.Injective (reeCapQuadricPoint n) := by
  intro i j h
  exact reeCapPoint_injective n (congrArg Subtype.val h)

theorem reeCapQuadricPoint_perp (n : ℕ) (i j : MatrixCosetIndex n) :
    reeCapPerpendicular n (reeCapQuadricPoint n i) j ↔ i = j := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep
    (ReeField n) (reeCapVector n i) (reeCapVector_ne_zero n i)
  change reeBilinear (ReeField n) (Projectivization.mk (ReeField n) _ _).rep
    (reeCapVector n j) = 0 ↔ _
  rw [← ha]
  change reeBilinear (ReeField n) ((a : ReeField n) • reeCapVector n i)
    (reeCapVector n j) = 0 ↔ _
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul,mul_eq_zero,a.ne_zero,false_or]
  exact reeCapVector_pair_eq_zero_iff n i j

def ReeOutsideCap (n : ℕ) :=
  {p : QuadricProjective (ReeField n) // p ∉ Set.range (reeCapQuadricPoint n)}

instance (n : ℕ) : Finite (ReeOutsideCap n) := by
  unfold ReeOutsideCap
  infer_instance

theorem reeCap_common_perp_outside (n : ℕ) (i j : MatrixCosetIndex n) (hij : i ≠ j)
    (p : QuadricProjective (ReeField n))
    (hi : reeCapPerpendicular n p i) (hj : reeCapPerpendicular n p j) :
    p ∉ Set.range (reeCapQuadricPoint n) := by
  rintro ⟨k,rfl⟩
  exact hij (((reeCapQuadricPoint_perp n k i).mp hi).symm.trans
    ((reeCapQuadricPoint_perp n k j).mp hj))

end Ree
