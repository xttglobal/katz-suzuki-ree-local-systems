/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.TowerBorelRow
public import Ree.RationalInvolutionRow

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CoordinateChange

def finiteConstantEmbedding (n : ℕ) : ReeField n →+* embeddedField n :=
  (geometricConstants n).comp (algebraMap (ReeField n) (LaurentTower.Constants n))

theorem finiteConstantEmbedding_coe (n : ℕ) (a : ReeField n) :
    (finiteConstantEmbedding n a : LaurentTower.Extension n) = LaurentTower.constantEmbedding n a := by
  change (geometricConstants n (algebraMap (ReeField n) (LaurentTower.Constants n) a) :
    LaurentTower.Extension n) = _
  rw [geometricConstants_coe]
  rfl

theorem constantAutomorphism_fixes_finiteConstants (n : ℕ)
    (e : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) (a : ReeField n) :
    e (finiteConstantEmbedding n a) = finiteConstantEmbedding n a :=
  e.commutes (algebraMap (ReeField n) (LaurentTower.Constants n) a)

theorem borel_coordinates_intrinsic (n : ℕ) (g : CoordinateBorelGroup n) :
    mapCoordinates (borelGaloisEquiv n g).toRingEquiv.toRingHom (coordinates n) =
      CoordinateBorelGroup.action (finiteConstantEmbedding n) g⁻¹ (coordinates n) := by
  apply mapCoordinates_injective (embeddedField n).val.toRingHom
  rw [borel_coordinates]
  have he (a : ReeField n) : (embeddedField n).val.toRingHom (finiteConstantEmbedding n a) =
      LaurentTower.constantEmbedding n a := finiteConstantEmbedding_coe n a
  simp only [CoordinateBorelGroup.action, mapCoordinates_wild, mapCoordinates_tame, he]
  rfl

theorem borelGalois_row (n : ℕ) (g : CoordinateBorelGroup n) :
    (fun i => borelGaloisEquiv n g (involutionRow n (coordinates n) i)) =
      (fun i => (finiteConstantEmbedding n (g⁻¹).right.val) ^ (3 * h n + 2) *
        Matrix.vecMul (involutionRow n (coordinates n))
          ((klmBorelGL n g : Matrix (Fin 7) (Fin 7) (ReeField n)).map
            ((finiteConstantEmbedding n).comp (frobenius (ReeField n) 3))) i) := by
  calc
    _ = involutionRow n
        (mapCoordinates (borelGaloisEquiv n g).toRingEquiv.toRingHom (coordinates n)) :=
      (map_involutionRow (borelGaloisEquiv n g).toRingEquiv.toRingHom n (coordinates n)).symm
    _ = involutionRow n
        (CoordinateBorelGroup.action (finiteConstantEmbedding n) g⁻¹ (coordinates n)) :=
      congrArg (involutionRow n) (borel_coordinates_intrinsic n g)
    _ = _ := by
      funext i
      have he := congrFun (involutionRow_borel_klm n (finiteConstantEmbedding n) g⁻¹ (pole n)
        (coordinates n) (equations n)) i
      simpa only [inv_inv, Pi.smul_apply, smul_eq_mul] using he

theorem borelGalois_row_projective (n : ℕ) (g : CoordinateBorelGroup n) :
    ∃ a : embeddedField n, a ≠ 0 ∧
      (fun i => borelGaloisEquiv n g (involutionRow n (coordinates n) i)) =
        (fun i => a * Matrix.vecMul (involutionRow n (coordinates n))
          ((klmBorelGL n g : Matrix (Fin 7) (Fin 7) (ReeField n)).map
            ((finiteConstantEmbedding n).comp (frobenius (ReeField n) 3))) i) :=
  ⟨(finiteConstantEmbedding n (g⁻¹).right.val) ^ (3 * h n + 2),
    pow_ne_zero _ ((map_ne_zero (finiteConstantEmbedding n)).mpr (g⁻¹).right.ne_zero),
    borelGalois_row n g⟩

end Ree.RationalEquationField
