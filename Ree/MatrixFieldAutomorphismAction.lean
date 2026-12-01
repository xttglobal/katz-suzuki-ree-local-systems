/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGenerators
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Ring.Aut

/-! Field automorphisms act faithfully on the seven-dimensional Ree matrix
group. Its generator stability and inverse are proved. This does not
identify arithmetic sheaf monodromy or the outer quotient. -/

@[expose] public noncomputable section
namespace Ree
open Matrix
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (n : ℕ) (σ : ReeField n ≃+* ReeField n)

def matrixFieldGLAut : GL (Fin 7) (ReeField n) ≃* GL (Fin 7) (ReeField n) :=
  Units.mapEquiv (σ.mapMatrix : Matrix (Fin 7) (Fin 7) (ReeField n) ≃+* _).toMulEquiv

theorem matrixFieldGLAut_entry (g : GL (Fin 7) (ReeField n)) (i j : Fin 7) :
    (matrixFieldGLAut n σ g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j =
      σ ((g : Matrix (Fin 7) (Fin 7) (ReeField n)) i j) := rfl

theorem matrixFieldAut_klmMatrix (t u v : ReeField n) :
    (klmMatrix n t u v).map σ = klmMatrix n (σ t) (σ u) (σ v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [klmMatrix, reeTheta_apply, map_add, map_sub, map_neg, map_mul, map_pow]

theorem matrixFieldAut_wild (g : ThreeGroup n (ReeField n)) :
    matrixFieldGLAut n σ (klmWildGL n g) =
      klmWildGL n ((klmCoordinates n).symm
        (σ (klmCoordinates n g).1, σ (klmCoordinates n g).2.1,
          σ (klmCoordinates n g).2.2)) := by
  apply Units.ext
  change (klmMatrix n (klmCoordinates n g).1 (klmCoordinates n g).2.1
    (klmCoordinates n g).2.2).map σ =
    klmMatrix n _ _ _
  rw [(klmCoordinates n).apply_symm_apply]
  exact matrixFieldAut_klmMatrix n σ _ _ _

theorem matrixFieldAut_torus (z : (ReeField n)ˣ) :
    matrixFieldGLAut n σ (klmTorusGL n z) =
      klmTorusGL n (Units.mapEquiv σ.toMulEquiv z) := by
  apply Units.ext
  ext i j
  by_cases hij : i = j
  · subst j
    fin_cases i <;>
      simp [matrixFieldGLAut, klmTorusGL, klmTorusMatrixHom, klmTorusWeights,
        thetaUnit_val, reeTheta_apply, Units.coe_mapEquiv, map_mul, map_pow]
  · simp [matrixFieldGLAut, klmTorusGL, klmTorusMatrixHom, Matrix.diagonal_apply, hij]

theorem matrixFieldAut_weyl : matrixFieldGLAut n σ (reeWeylGL n) = reeWeylGL n := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixFieldGLAut, reeWeylGL, reeWeylMatrix]

theorem matrixFieldAut_preserves {g : GL (Fin 7) (ReeField n)}
    (hg : g ∈ ReeMatrixGroup n) : matrixFieldGLAut n σ g ∈ ReeMatrixGroup n := by
  induction hg using Subgroup.closure_induction with
  | mem g hg =>
    rcases hg with ⟨b, rfl⟩ | hw
    · rw [klmBorelGL_apply, map_mul, matrixFieldAut_wild]
      change (klmWildGL n _) * matrixFieldGLAut n σ (klmTorusGL n _) ∈ _
      rw [matrixFieldAut_torus]
      apply (ReeMatrixGroup n).mul_mem
      · rw [← matrixGroupWild_val]
        exact (matrixGroupWild n _).property
      · exact (matrixGroupTorus n _).property
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, matrixFieldAut_weyl]
      exact reeWeyl_mem n
  | one => simpa only [map_one] using (ReeMatrixGroup n).one_mem
  | mul a b ha hb ia ib => simpa only [map_mul] using (ReeMatrixGroup n).mul_mem ia ib
  | inv a ha ia => simpa only [map_inv] using (ReeMatrixGroup n).inv_mem ia

/-- An automorphism of the finite Ree group. -/
def matrixFieldAutomorphism : ReeMatrixGroup n ≃* ReeMatrixGroup n where
  toFun g := ⟨matrixFieldGLAut n σ g.val, matrixFieldAut_preserves n σ g.property⟩
  invFun g := ⟨matrixFieldGLAut n σ.symm g.val,
    matrixFieldAut_preserves n σ.symm g.property⟩
  left_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp only [matrixFieldGLAut_entry, RingEquiv.symm_apply_apply]
  right_inv g := by
    apply Subtype.ext
    apply Units.ext
    ext i j
    simp only [matrixFieldGLAut_entry, RingEquiv.apply_symm_apply]
  map_mul' a b := Subtype.ext ((matrixFieldGLAut n σ).map_mul a.val b.val)

/-- The Ree action detects every coefficient-field automorphism. -/
theorem matrixFieldAutomorphism_injective :
    Function.Injective (matrixFieldAutomorphism n) := by
  intro σ τ h
  apply RingEquiv.ext
  intro x
  have he := congrArg (fun e : ReeMatrixGroup n ≃* ReeMatrixGroup n =>
    (((e (matrixGroupSigma n x 0 0)).val :
      Matrix (Fin 7) (Fin 7) (ReeField n)) 0 1)) h
  change (matrixFieldGLAut n σ (matrixGroupSigma n x 0 0).val :
      Matrix (Fin 7) (Fin 7) (ReeField n)) 0 1 =
    (matrixFieldGLAut n τ (matrixGroupSigma n x 0 0).val :
      Matrix (Fin 7) (Fin 7) (ReeField n)) 0 1 at he
  simp only [matrixFieldGLAut_entry, matrixGroupSigma_val, klmSigmaGL_val] at he
  simpa [klmSigmaMatrix_eq] using he

/-- The faithful family respects composition, hence is a group action. -/
def matrixFieldAutomorphismAction : RingAut (ReeField n) →* MulAut (ReeMatrixGroup n) where
  toFun := matrixFieldAutomorphism n
  map_one' := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl
  map_mul' σ τ := by
    apply MulEquiv.ext
    intro g
    apply Subtype.ext
    apply Units.ext
    ext i j
    rfl

theorem matrixFieldAutomorphismAction_faithful :
    Function.Injective (matrixFieldAutomorphismAction n) :=
  matrixFieldAutomorphism_injective n

end Ree
