/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatDecomposition

@[expose] public noncomputable section

/-! # The concrete matrix generators as elements and homomorphisms into the group -/

namespace Ree

open Matrix

noncomputable def matrixGroupWild (n : ℕ) : ThreeGroup n (ReeField n) →* ReeMatrixGroup n :=
  (matrixGroupBorel n).comp (borelWild n)

@[simp] theorem matrixGroupWild_val (n : ℕ) (p : ThreeGroup n (ReeField n)) :
    (matrixGroupWild n p : GL (Fin 7) (ReeField n)) = klmWildGL n p :=
  klmBorelGL_wild n p

noncomputable def matrixGroupTorus (n : ℕ) : (ReeField n)ˣ →* ReeMatrixGroup n :=
  (klmTorusGL n).codRestrict (ReeMatrixGroup n) (fun z =>
    matrixBruhatCells_subset_group n (Or.inl (klmTorus_mem_matrixBorelCell n z)))

@[simp] theorem matrixGroupTorus_val (n : ℕ) (z : (ReeField n)ˣ) :
    (matrixGroupTorus n z : GL (Fin 7) (ReeField n)) = klmTorusGL n z := rfl

noncomputable def matrixGroupSigma (n : ℕ) (a b c : ReeField n) : ReeMatrixGroup n :=
  ⟨klmSigmaGL n a b c,
    matrixBruhatCells_subset_group n (Or.inl (klmSigmaGL_mem_borel n a b c))⟩

@[simp] theorem matrixGroupSigma_val (n : ℕ) (a b c : ReeField n) :
    (matrixGroupSigma n a b c : GL (Fin 7) (ReeField n)) = klmSigmaGL n a b c := rfl

noncomputable def matrixGroupWeyl (n : ℕ) : ReeMatrixGroup n := ⟨reeWeylGL n,reeWeyl_mem n⟩

@[simp] theorem matrixGroupWeyl_val (n : ℕ) :
    (matrixGroupWeyl n : GL (Fin 7) (ReeField n)) = reeWeylGL n := rfl

theorem matrixGroupSigma_eq_wild (n : ℕ) (a b c : ReeField n) :
    matrixGroupSigma n a b c = matrixGroupWild n
      ((klmCoordinates n).symm (reeTitsTheta n a,reeTitsTheta n b,reeTitsTheta n c)) := by
  apply Subtype.ext
  simp only [matrixGroupSigma_val,matrixGroupWild_val]
  rfl

theorem matrixGroupWeyl_sq (n : ℕ) : matrixGroupWeyl n * matrixGroupWeyl n = 1 :=
  Subtype.ext (reeWeylGL_sq n)

theorem matrixGroupWeyl_torus_conj (n : ℕ) (z : (ReeField n)ˣ) :
    matrixGroupWeyl n * matrixGroupTorus n z * matrixGroupWeyl n = matrixGroupTorus n z⁻¹ :=
  Subtype.ext (reeWeyl_torus_conjugation n z)

theorem matrixGroup_sigma_bruhat (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    let R := bruhatRight n a b c
    matrixGroupWeyl n * matrixGroupSigma n a b c * matrixGroupWeyl n =
      matrixGroupSigma n L.1 L.2.1 L.2.2 *
        matrixGroupTorus n (bruhatTorusParameter n (Units.mk0 _ hN)) *
        matrixGroupWeyl n * matrixGroupSigma n R.1 R.2.1 R.2.2 :=
  Subtype.ext (klmSigma_bruhat n a b c hN)

theorem matrixGroupBorel_decompose (n : ℕ) (b : BorelGroup n) :
    matrixGroupBorel n b = matrixGroupWild n b.left *
      matrixGroupTorus n (thetaUnit n (thetaUnit n b.right)) := by
  apply Subtype.ext
  simp only [Subgroup.coe_mul,matrixGroupWild_val,matrixGroupTorus_val]
  exact klmBorelGL_apply n b

end Ree
