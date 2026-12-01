/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalFiniteReeOrbitSum
import ReePrimeDegreeSeven
import Ree.MatrixFieldFrobeniusOrder

/-! Cubing the constants while fixing the three original equation coordinates
normalizes the full matrix action and permutes the Borel-coset summands. -/
noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 400000
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

private theorem primeFiniteConstant (n : ℕ) (m : ReeField n) :
    primeEquation n (finiteConstantEmbedding n m) = finiteConstantEmbedding n (m^3) := by
  let i := algebraMap (ReeField n) (LaurentTower.Constants n)
  let j := algebraMap (LaurentTower.Constants n) (embeddedField n)
  exact (originalEquationConstantSemilinear_constant n (primeConstants n) (i m)).trans
    (congrArg j ((frobeniusEquiv_def (LaurentTower.Constants n) 3 (i m)).trans
      (map_pow i m 3).symm))

private theorem coefficientEntry (n : ℕ) (g : GL (Fin 7) (ReeField n)) (i j : Fin 7) :
    matrixCoefficientHom n g i j = finiteConstantEmbedding n
      (((g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j)^3) := rfl

private theorem fieldCube (n : ℕ) (x : ReeField n) : actualReeFieldFrobenius n x = x^3 := by
  change x ^ Fintype.card (ZMod 3) = x^3
  rw [ZMod.card]

private theorem cubeEntry (n : ℕ) (g : ReeMatrixGroup n) (i j : Fin 7) :
    (((actualReeMatrixFrobenius n g).val : Matrix (Fin 7) (Fin 7) (ReeField n)) i j) =
      (((g.val : Matrix (Fin 7) (Fin 7) (ReeField n)) i j)^3) :=
  (matrixFieldGLAut_entry n (actualReeFieldFrobenius n) g.val i j).trans (fieldCube n _)

private theorem primeMatrixEntry (n : ℕ) (g : ReeMatrixGroup n) (i j : Fin 7) :
    primeEquation n (matrixCoefficientHom n g.val i j) =
      matrixCoefficientHom n (actualReeMatrixFrobenius n g).val i j := by
  rw [coefficientEntry, coefficientEntry, primeFiniteConstant, cubeEntry]

/-- The direction of conjugation agrees with entrywise cubing of the matrix. -/
theorem primeEquation_matrix (n : ℕ) (g : ReeMatrixGroup n) (x : embeddedField n) :
    primeEquation n (matrixFieldAction n g x) =
      matrixFieldAction n (actualReeMatrixFrobenius n g) (primeEquation n x) := by
  let f := primeEquation n
  let v := involutionRow n (coordinates n)
  have hv (i : Fin 7) : f (v i) = v i := by
    have he := congrFun (map_involutionRow f.toRingHom n (coordinates n)) i
    rw [originalEquationConstantSemilinear_coordinates] at he
    exact he.symm
  have hi (i : Fin 7) : f.symm (v i) = v i := by
    apply f.injective
    rw [f.apply_symm_apply, hv]
  let s := matrixFieldAction n g
  let t := Ladic.semilinearConjugateFieldAut (primeConstants n) f
    (originalEquationConstantSemilinear_constant n (primeConstants n)) s
  have compat : Ladic.RowCompatible (matrixCoefficientHom n) v
      (actualReeMatrixFrobenius n g).val t := by
    obtain ⟨c, hc, hs⟩ := matrixFieldAction_compatible n g
    refine ⟨f c, (map_ne_zero f).mpr hc, ?_⟩
    intro i
    change f (s (f.symm (v i))) = f c * Matrix.vecMul v _ i
    rw [hi, show s (v i) = c * Matrix.vecMul v (matrixCoefficientHom n g.val) i from hs i, map_mul]
    congr 1
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, hv, primeMatrixEntry, f]
  have he := Ladic.rowCompatible_unique (matrixCoefficientHom n) v
    (matrixCoefficientHom_fixed n) (equationRow_rigid n) compat
    (matrixFieldAction_compatible n (actualReeMatrixFrobenius n g))
  have hx := congrArg (fun z : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n =>
    z (f x)) he
  change f (s (f.symm (f x))) = _ at hx
  rwa [f.symm_apply_apply] at hx

private theorem matrixFieldAut_borel_mem (n : ℕ) (σ : RingAut (ReeField n))
    {g : ReeMatrixGroup n} (hg : g ∈ (matrixGroupBorel n).range) :
    matrixFieldAutomorphism n σ g ∈ (matrixGroupBorel n).range := by
  obtain ⟨b, rfl⟩ := hg
  let w := klmCoordinates n b.left
  let u := (klmCoordinates n).symm (σ w.1, σ w.2.1, σ w.2.2)
  let z := Units.mapEquiv σ.toMulEquiv b.right
  refine ⟨⟨u,z⟩, Subtype.ext ?_⟩
  change klmWildGL n u * klmTameGL n z = matrixFieldGLAut n σ (klmBorelGL n b)
  rw [klmBorelGL_apply, map_mul, matrixFieldAut_wild]
  change _ * klmTorusGL n _ = _ * matrixFieldGLAut n σ (klmTorusGL n _)
  rw [matrixFieldAut_torus]
  congr 2
  apply Units.ext
  simp [thetaUnit_val, reeTheta_apply, z, Units.coe_mapEquiv, map_pow]

def primeBorelCosets (n : ℕ) : Equiv.Perm (ReeBorelCosets n) :=
  Quotient.congr (actualReeMatrixFrobenius n).toEquiv (by
    intro c d
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply]
    change _ ↔ (actualReeMatrixFrobenius n c)⁻¹ * actualReeMatrixFrobenius n d ∈ _
    rw [← map_inv, ← map_mul]
    constructor
    · exact matrixFieldAut_borel_mem n (actualReeFieldFrobenius n)
    · intro h
      exact matrixFieldAut_borel_mem n (actualReeFieldFrobenius n).symm h |> fun h' => by
        change (actualReeMatrixFrobenius n).symm (actualReeMatrixFrobenius n (c⁻¹*d)) ∈ _ at h'
        rwa [MulEquiv.symm_apply_apply] at h')

theorem primeEquation_cosetTerm (n : ℕ) (c : ReeBorelCosets n) :
    primeEquation n (originalTameCosetTerm n c) = originalTameCosetTerm n (primeBorelCosets n c) := by
  induction c using Quotient.inductionOn' with | _ g
  change primeEquation n (matrixFieldAction n g (originalTameOrbitTerm n)) =
    matrixFieldAction n (actualReeMatrixFrobenius n g) (originalTameOrbitTerm n)
  rw [primeEquation_matrix]
  congr 1
  unfold originalTameOrbitTerm
  rw [quotient_equation, originalEquationConstantSemilinear_base]
  congr 1
  change originalEquationCoefficientBaseAut n _ RatFunc.X⁻¹ = RatFunc.X⁻¹
  rw [map_inv₀, originalEquationCoefficientBaseAut_X]

theorem primeEquation_orbitSum (n : ℕ) :
    primeEquation n (originalReeOrbitSum n) = originalReeOrbitSum n := by
  classical
  letI : Fintype (ReeBorelCosets n) := Fintype.ofFinite _
  unfold originalReeOrbitSum
  rw [map_neg, map_sum]
  simp_rw [primeEquation_cosetTerm]
  congr 1
  exact Equiv.sum_comp (primeBorelCosets n) (originalTameCosetTerm n)

end Ree.RationalEquationField
