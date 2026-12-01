/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapVectorAction

@[expose] public noncomputable section

/-! # Normalizing any ordered pair of distinct cap points -/

namespace Ree

open scoped Classical

theorem reeMatrixLinear_coset_inv (n : ℕ) (i : MatrixCosetIndex n) :
    reeMatrixLinear n (matrixCosetRep n i)⁻¹ (reeCapVector n i) =
      (((capRepSign n i)⁻¹ : (ReeField n)ˣ) : ReeField n) • reeCapVector n none := by
  have hh := congrArg (reeMatrixLinear n (matrixCosetRep n i)⁻¹)
    (reeMatrixLinear_coset_none n i)
  rw [← reeMatrixLinear_mul,inv_mul_cancel,reeMatrixLinear_one,map_smul] at hh
  have he := congrArg (fun x : Fin 7 → ReeField n => ((capRepSign n i)⁻¹ : (ReeField n)ˣ) • x) hh
  simpa only [Units.smul_def,smul_smul,Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (capRepSign n i).ne_zero,one_smul] using he.symm

theorem reeCap_pair_normalization (n : ℕ) (i j : MatrixCosetIndex n) (hij : i ≠ j) :
    ∃ (g : ReeMatrixGroup n) (a b : (ReeField n)ˣ),
      reeMatrixLinear n g (reeCapVector n i) = (a : ReeField n) • reeCapVector n none ∧
      reeMatrixLinear n g (reeCapVector n j) = (b : ReeField n) • reeCapVector n (some 1) := by
  obtain ⟨k,b,hb⟩ := reeMatrixLinear_cap n (matrixCosetRep n i)⁻¹ j
  have hk : k ≠ none := by
    intro he
    subst k
    have hh := reeMatrixLinear_pairing n (matrixCosetRep n i)⁻¹
      (reeCapVector n i) (reeCapVector n j)
    rw [reeMatrixLinear_coset_inv,hb] at hh
    have hz : reeBilinear (ReeField n) (reeCapVector n none) (reeCapVector n none) = 0 :=
      (reeCapVector_pair_eq_zero_iff n none none).mpr rfl
    simp only [map_smul,LinearMap.smul_apply,hz,smul_zero] at hh
    exact hij ((reeCapVector_pair_eq_zero_iff n i j).mp hh.symm)
  cases k with
  | none => exact False.elim (hk rfl)
  | some u =>
    refine ⟨matrixGroupWild n u⁻¹ * (matrixCosetRep n i)⁻¹,(capRepSign n i)⁻¹,b,?_,?_⟩
    · rw [reeMatrixLinear_mul,reeMatrixLinear_coset_inv,map_smul,reeMatrixLinear_wild_none]
    · rw [reeMatrixLinear_mul,hb,map_smul,reeMatrixLinear_wild_some,inv_mul_cancel]

end Ree
