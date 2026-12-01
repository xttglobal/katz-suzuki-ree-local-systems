/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixGenerators
public import Ree.TameSquares
public import Ree.BorelAbelianization

@[expose] public noncomputable section

/-! # Every commutative quotient of the concrete Ree group is trivial for n ≥ 1 -/

namespace Ree

variable (n : ℕ) (hn : 1 ≤ n) {M : Type*} [CommGroup M]
    (φ : ReeMatrixGroup n →* M)

include hn

theorem matrixGroup_hom_wild (p : ThreeGroup n (ReeField n)) :
    φ (matrixGroupWild n p) = 1 :=
  borel_hom_wild (φ.comp (matrixGroupBorel n)) hn p

theorem matrixGroup_hom_sigma (a b c : ReeField n) :
    φ (matrixGroupSigma n a b c) = 1 := by
  rw [matrixGroupSigma_eq_wild,matrixGroup_hom_wild n hn φ]

theorem matrixGroup_hom_weyl : φ (matrixGroupWeyl n) = 1 := by
  have hN : klmSigmaMatrix n 0 0 1 0 6 ≠ 0 := by simp [klmSigmaMatrix_eq]
  have ht : bruhatTorusParameter n (Units.mk0 _ hN) = 1 := by
    apply Units.ext
    simp [bruhatTorusParameter,titsUnit,klmSigmaMatrix_eq]
  have hh : φ (matrixGroupWeyl n)*φ (matrixGroupWeyl n) = φ (matrixGroupWeyl n) := by
    simpa only [map_mul,matrixGroup_hom_sigma n hn φ,ht,map_one,one_mul,mul_one] using
      congrArg φ (matrixGroup_sigma_bruhat n 0 0 1 hN)
  exact mul_right_cancel (hh.trans (one_mul _).symm)

theorem matrixGroup_hom_neg_one : φ (matrixGroupTorus n (-1)) = 1 := by
  have hN : klmSigmaMatrix n 1 0 0 0 6 ≠ 0 := by simp [klmSigmaMatrix_eq]
  have ht : bruhatTorusParameter n (Units.mk0 _ hN) = -1 := by
    apply Units.ext
    simp [bruhatTorusParameter,titsUnit,klmSigmaMatrix_eq]
  have hh := congrArg φ (matrixGroup_sigma_bruhat n 1 0 0 hN)
  simpa only [map_mul,matrixGroup_hom_sigma n hn φ,ht,matrixGroup_hom_weyl n hn φ,
    one_mul,mul_one] using hh.symm

theorem matrixGroup_hom_torus (z : (ReeField n)ˣ) : φ (matrixGroupTorus n z) = 1 := by
  have h2 (t : (ReeField n)ˣ) : φ (matrixGroupTorus n t)^2 = 1 := by
    have hh : φ (matrixGroupTorus n t) = (φ (matrixGroupTorus n t))⁻¹ := by
      simpa only [map_mul,map_inv,matrixGroup_hom_weyl n hn φ,one_mul,mul_one] using
        congrArg φ (matrixGroupWeyl_torus_conj n t)
    simpa only [sq,mul_inv_cancel] using congrArg (fun x => φ (matrixGroupTorus n t)*x) hh
  exact tame_hom_eq_one_of_square_and_neg_one n (φ.comp (matrixGroupTorus n)) h2
    (matrixGroup_hom_neg_one n hn φ) z

theorem matrixGroup_hom_borel (b : BorelGroup n) : φ (matrixGroupBorel n b) = 1 := by
  rw [matrixGroupBorel_decompose,map_mul,matrixGroup_hom_wild n hn φ,
    matrixGroup_hom_torus n hn φ,one_mul]

theorem matrixGroup_hom_ker_eq_top : φ.ker = ⊤ := by
  have hle : ReeMatrixGroup n ≤ φ.ker.map (ReeMatrixGroup n).subtype := by
    apply Subgroup.closure_le _ |>.2
    rintro x (⟨b,rfl⟩ | rfl)
    · exact ⟨matrixGroupBorel n b,matrixGroup_hom_borel n hn φ b,rfl⟩
    · exact ⟨matrixGroupWeyl n,matrixGroup_hom_weyl n hn φ,rfl⟩
  apply Subgroup.map_injective (ReeMatrixGroup n).subtype_injective
  rw [← MonoidHom.range_eq_map,Subgroup.range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le _) hle

end Ree
