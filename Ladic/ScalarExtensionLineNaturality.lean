/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ScalarExtensionLineTrivialization

/-! Scalar-extension line coordinates commute with coefficient maps. This
supplies the refinement compatibility needed to construct site frames. -/

@[expose] public noncomputable section
open TensorProduct
namespace Ladic

variable (R S B C M : Type*) [CommRing R] [CommRing S] [CommRing B] [CommRing C]
  [Algebra R S] [Algebra R B] [Algebra R C]
  [Algebra S B] [Algebra S C] [IsScalarTower R S B] [IsScalarTower R S C]
  [AddCommGroup M] [Module R M]

/-- The extended coordinates agree with the original coordinates after the
canonical scalar-extension map, on every element rather than only tensors. -/
theorem scalarExtensionLineTrivialization_baseChange
    (e : S ⊗[R] M ≃ₗ[S] S) (x : S ⊗[R] M) :
    scalarExtensionLineTrivialization R S B M e
        (TensorProduct.map (IsScalarTower.toAlgHom R S B).toLinearMap LinearMap.id x) =
      algebraMap S B (e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s m =>
    change scalarExtensionLineTrivialization R S B M e
      (algebraMap S B s ⊗ₜ[R] m) = algebraMap S B (e (s ⊗ₜ[R] m))
    have ht : s ⊗ₜ[R] m = s • ((1 : S) ⊗ₜ[R] m) := by
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [scalarExtensionLineTrivialization_tmul, ht, map_smul, smul_eq_mul, map_mul]

/-- Extend a line trivialization through either of two coefficient rings.
The resulting coordinates commute with the given coefficient map. -/
theorem scalarExtensionLineTrivialization_naturality
    (e : S ⊗[R] M ≃ₗ[S] S) (f : B →ₐ[S] C) (x : B ⊗[R] M) :
    scalarExtensionLineTrivialization R S C M e
        (TensorProduct.map (f.restrictScalars R).toLinearMap LinearMap.id x) =
      f (scalarExtensionLineTrivialization R S B M e x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul b m =>
    change scalarExtensionLineTrivialization R S C M e (f b ⊗ₜ[R] m) =
      f (scalarExtensionLineTrivialization R S B M e (b ⊗ₜ[R] m))
    rw [scalarExtensionLineTrivialization_tmul,
      scalarExtensionLineTrivialization_tmul, map_mul, f.commutes]

end Ladic
