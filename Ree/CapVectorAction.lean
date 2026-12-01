/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapTripleSection

@[expose] public noncomputable section

/-! # The matrix action on cap representatives -/

namespace Ree

open Matrix
open scoped Classical

noncomputable def reeMatrixLinear (n : ℕ) (g : ReeMatrixGroup n) :
    (Fin 7 → ReeField n) ≃ₗ[ReeField n] (Fin 7 → ReeField n) where
  toFun x := ((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x
  invFun x := ((g⁻¹ : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x
  map_add' := Matrix.mulVec_add _
  map_smul' := by intros; simp [Matrix.mulVec_smul]
  left_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    change ((↑(g⁻¹*g) : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x = x
    simp
  right_inv x := by
    dsimp only
    rw [Matrix.mulVec_mulVec]
    change ((↑(g*g⁻¹) : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ x = x
    simp

@[simp] theorem reeMatrixLinear_one (n : ℕ) (x : Fin 7 → ReeField n) :
    reeMatrixLinear n 1 x = x := by simp [reeMatrixLinear]

theorem reeMatrixLinear_mul (n : ℕ) (g h : ReeMatrixGroup n) (x : Fin 7 → ReeField n) :
    reeMatrixLinear n (g*h) x = reeMatrixLinear n g (reeMatrixLinear n h x) := by
  change (((g : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *
    ((h : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n))) *ᵥ x = _
  exact (Matrix.mulVec_mulVec _ _ _).symm

theorem reeMatrixLinear_quadric (n : ℕ) (g : ReeMatrixGroup n) (x : Fin 7 → ReeField n) :
    reeQuadric (reeMatrixLinear n g x) = reeQuadric x := matrixGroup_preserves_quadric n g x

theorem reeMatrixLinear_pairing (n : ℕ) (g : ReeMatrixGroup n) (x y : Fin 7 → ReeField n) :
    reeBilinear (ReeField n) (reeMatrixLinear n g x) (reeMatrixLinear n g y) =
      reeBilinear (ReeField n) x y := matrixGroup_preserves_bilinear n g x y

theorem reeMatrixLinear_wild_none (n : ℕ) (u : ThreeGroup n (ReeField n)) :
    reeMatrixLinear n (matrixGroupWild n u) (reeCapVector n none) = reeCapVector n none := by
  change ((matrixGroupWild n u : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ _ = _
  rw [matrixGroupWild_val]
  change klmWildMatrixHom n u *ᵥ Pi.single 0 1 = Pi.single 0 1
  ext i
  fin_cases i <;> simp [klmWildMatrixHom,klmMatrix]

theorem reeMatrixLinear_wild_some (n : ℕ) (u v : ThreeGroup n (ReeField n)) :
    reeMatrixLinear n (matrixGroupWild n u) (reeCapVector n (some v)) =
      reeCapVector n (some (u*v)) := by
  change ((matrixGroupWild n u : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ _ = _
  rw [matrixGroupWild_val]
  change klmWildMatrixHom n u *ᵥ (klmWildMatrixHom n v *ᵥ Pi.single 6 1) = _
  rw [Matrix.mulVec_mulVec, ← map_mul]
  rfl

theorem reeMatrixLinear_weyl_none (n : ℕ) :
    reeMatrixLinear n (matrixGroupWeyl n) (reeCapVector n none) =
      (-1 : ReeField n) • reeCapVector n (some 1) := by
  change reeWeylMatrix (ReeField n) *ᵥ Pi.single 0 1 = _
  ext i
  fin_cases i <;> simp [reeWeylMatrix,reeCapVector]

noncomputable def capRepSign (n : ℕ) : MatrixCosetIndex n → (ReeField n)ˣ
  | none => 1
  | some _ => -1

theorem reeMatrixLinear_coset_none (n : ℕ) (i : MatrixCosetIndex n) :
    reeMatrixLinear n (matrixCosetRep n i) (reeCapVector n none) =
      (capRepSign n i : ReeField n) • reeCapVector n i := by
  cases i with
  | none => simp [matrixCosetRep,capRepSign]
  | some u =>
    rw [matrixCosetRep,reeMatrixLinear_mul,reeMatrixLinear_weyl_none,map_smul,
      reeMatrixLinear_wild_some]
    simp [capRepSign]

theorem reeMatrixLinear_borel_none (n : ℕ) (b : BorelGroup n) :
    reeMatrixLinear n (matrixGroupBorel n b) (reeCapVector n none) =
      (klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) 0 : ReeField n) •
        reeCapVector n none := by
  rw [matrixGroupBorel_decompose,reeMatrixLinear_mul]
  have ht : reeMatrixLinear n (matrixGroupTorus n (thetaUnit n (thetaUnit n b.right)))
      (reeCapVector n none) =
      (klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) 0 : ReeField n) •
        reeCapVector n none := by
    change ((matrixGroupTorus n _ : GL (Fin 7) (ReeField n)) : Matrix (Fin 7) (Fin 7) (ReeField n)) *ᵥ _ = _
    rw [matrixGroupTorus_val]
    change Matrix.diagonal (fun i : Fin 7 => (klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) i : ReeField n)) *ᵥ Pi.single 0 1 = _
    ext i
    fin_cases i <;> simp [reeCapVector]
  rw [ht,map_smul,reeMatrixLinear_wild_none]

theorem reeMatrixLinear_first_column (n : ℕ) (g : ReeMatrixGroup n) :
    ∃ (j : MatrixCosetIndex n) (a : (ReeField n)ˣ),
      reeMatrixLinear n g (reeCapVector n none) = (a : ReeField n) • reeCapVector n j := by
  obtain ⟨⟨j,b⟩,rfl⟩ := (matrixBruhatEquiv n).surjective g
  refine ⟨j,klmTorusWeights n (thetaUnit n (thetaUnit n b.right)) 0 * capRepSign n j,?_⟩
  rw [matrixBruhatEquiv_apply,reeMatrixLinear_mul,reeMatrixLinear_borel_none,
    map_smul,reeMatrixLinear_coset_none,smul_smul]
  rfl

theorem reeMatrixLinear_cap (n : ℕ) (g : ReeMatrixGroup n) (i : MatrixCosetIndex n) :
    ∃ (j : MatrixCosetIndex n) (a : (ReeField n)ˣ),
      reeMatrixLinear n g (reeCapVector n i) = (a : ReeField n) • reeCapVector n j := by
  obtain ⟨j,a,ha⟩ := reeMatrixLinear_first_column n (g*matrixCosetRep n i)
  rw [reeMatrixLinear_mul,reeMatrixLinear_coset_none,map_smul] at ha
  refine ⟨j,(capRepSign n i)⁻¹*a,?_⟩
  have hh := congrArg (fun x : Fin 7 → ReeField n => ((capRepSign n i)⁻¹ : (ReeField n)ˣ) • x) ha
  simpa only [Units.smul_def, smul_smul,Units.val_inv_eq_inv_val,
    inv_mul_cancel₀ (capRepSign n i).ne_zero,one_smul,Units.val_mul] using hh

end Ree
