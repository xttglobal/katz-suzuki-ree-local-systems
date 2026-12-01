/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProjectiveRowDescent

/-! A semilinear coefficient map fixing the projective row and matrix
coefficients commutes with the unique row action. -/
noncomputable section
namespace Ladic
open Matrix
set_option autoImplicit false
variable {k F J G : Type*} [Field k] [Field F] [Algebra k F]
  [Fintype J] [DecidableEq J] [Group G]

def semilinearConjugateFieldAut (a : k ≃+* k) (f : F ≃+* F)
    (hc : ∀ c : k, f (algebraMap k F c) = algebraMap k F (a c))
    (s : F ≃ₐ[k] F) : F ≃ₐ[k] F where
  __ := f.symm.trans (s.toRingEquiv.trans f)
  commutes' c := by
    have hi : f.symm (algebraMap k F c) = algebraMap k F (a.symm c) := by
      apply f.injective
      rw [f.apply_symm_apply, hc, a.apply_symm_apply]
    change f (s (f.symm (algebraMap k F c))) = algebraMap k F c
    rw [hi, s.commutes, hc, a.apply_symm_apply]

theorem semilinear_projectiveRow_commutes
    (a : k ≃+* k) (f : F ≃+* F)
    (hc : ∀ c : k, f (algebraMap k F c) = algebraMap k F (a c))
    (ρ : G →* Matrix J J F) (v : J → F)
    (hf : ∀ (s : F ≃ₐ[k] F) (g : G) i j, s (ρ g i j) = ρ g i j)
    (hr : ∀ (s : F ≃ₐ[k] F) (c : F), (∀ i, s (v i) = c * v i) → s = 1)
    (hv : ∀ i, f (v i) = v i) (hM : ∀ (g : G) i j, f (ρ g i j) = ρ g i j)
    (g : G) (s : F ≃ₐ[k] F) (hs : RowCompatible ρ v g s) (x : F) :
    f (s x) = s (f x) := by
  let t := semilinearConjugateFieldAut a f hc s
  have hi (i : J) : f.symm (v i) = v i := by
    apply f.injective
    rw [f.apply_symm_apply, hv]
  have ht : RowCompatible ρ v g t := by
    obtain ⟨c, hcz, hcs⟩ := hs
    refine ⟨f c, (map_ne_zero f).mpr hcz, ?_⟩
    intro i
    change f (s (f.symm (v i))) = f c * Matrix.vecMul v (ρ g) i
    rw [hi, hcs, map_mul]
    congr 1
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, hv, hM]
  have he : s = t := rowCompatible_unique ρ v hf hr hs ht
  have he' := congrArg (fun z : F ≃ₐ[k] F => z (f x)) he
  change s (f x) = f (s (f.symm (f x))) at he'
  rw [f.symm_apply_apply] at he'
  exact he'.symm

end Ladic
