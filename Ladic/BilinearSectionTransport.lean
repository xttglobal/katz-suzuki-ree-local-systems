/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.LinearAlgebra.BilinearMap

/-! Transport of a bilinear map through additive section equivalences and
their specified scalar map, allowing different universes. -/

@[expose] public noncomputable section
namespace Ladic

variable {R S M N P M' N' P' : Type*}
  [CommRing R] [CommRing S]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [AddCommGroup M'] [AddCommGroup N'] [AddCommGroup P']
  [Module R M] [Module R N] [Module R P]
  [Module S M'] [Module S N'] [Module S P']

def bilinearSectionTransport (a : R →+* S)
    (eM : M ≃+ M') (eN : N ≃+ N') (eP : P ≃+ P')
    (hM : ∀ r m, eM (r • m) = a r • eM m)
    (hN : ∀ r n, eN (r • n) = a r • eN n)
    (hP : ∀ r p, eP (r • p) = a r • eP p)
    (b : M' →ₗ[S] N' →ₗ[S] P') : M →ₗ[R] N →ₗ[R] P :=
  LinearMap.mk₂ R (fun m n => eP.symm (b (eM m) (eN n)))
    (by intro m₁ m₂ n; simp only [map_add, LinearMap.add_apply])
    (by
      intro r m n
      apply eP.injective
      rw [eP.apply_symm_apply, hM, b.map_smul, LinearMap.smul_apply,
        hP, eP.apply_symm_apply])
    (by intro m n₁ n₂; simp only [map_add])
    (by
      intro r m n
      apply eP.injective
      rw [eP.apply_symm_apply, hN, (b (eM m)).map_smul,
        hP, eP.apply_symm_apply])

@[simp] theorem bilinearSectionTransport_apply (a : R →+* S)
    (eM : M ≃+ M') (eN : N ≃+ N') (eP : P ≃+ P')
    (hM : ∀ r m, eM (r • m) = a r • eM m)
    (hN : ∀ r n, eN (r • n) = a r • eN n)
    (hP : ∀ r p, eP (r • p) = a r • eP p)
    (b : M' →ₗ[S] N' →ₗ[S] P') (m : M) (n : N) :
    eP (bilinearSectionTransport a eM eN eP hM hN hP b m n) = b (eM m) (eN n) :=
  eP.apply_symm_apply _

/-- A linear map carrying one frame to another is bijective. -/
theorem linearMap_bijective_of_frame_image (f : M →ₗ[R] N) (m : M)
    (hm : Function.Bijective (fun r : R => r • m))
    (hn : Function.Bijective (fun r : R => r • f m)) : Function.Bijective f := by
  have h : (fun r : R => r • f m) = f ∘ (fun r : R => r • m) := by
    funext r
    exact (f.map_smul r m).symm
  rw [h] at hn
  exact (Function.Bijective.of_comp_iff f hm).mp hn

end Ladic
