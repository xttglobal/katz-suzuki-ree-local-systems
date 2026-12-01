/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.DualNumberInfinitesimalUnitKernel
import Mathlib.LinearAlgebra.TensorProduct.Prod
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.TensorProduct.Maps

/-! Scalar base change of the dual-number algebra. The equivalence
preserves the multiplication, not only the underlying modules, and
intertwines coefficient-ring maps. -/
noncomputable section
namespace Ladic
open scoped TensorProduct
universe u v w
variable (K : Type u) [CommRing K]
variable (A : Type v) [CommRing A] [Algebra K A]

def actualDualNumberBaseChangeLinearEquiv :
    DualNumber K ⊗[K] A ≃ₗ[K] DualNumber A :=
  (TensorProduct.prodLeft K K K K A).trans
    ((TensorProduct.lid K A).prodCongr (TensorProduct.lid K A))

theorem actualDualNumberBaseChangeLinearEquiv_tmul (x : DualNumber K) (a : A) :
    actualDualNumberBaseChangeLinearEquiv K A (x ⊗ₜ[K] a) =
      (⟨x.fst • a, x.snd • a⟩ : DualNumber A) := by
  obtain ⟨r, s⟩ := x
  rfl

def actualDualNumberBaseChangeAlgEquiv :
    DualNumber K ⊗[K] A ≃ₐ[K] DualNumber A :=
  Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct
    (actualDualNumberBaseChangeLinearEquiv K A)
    (by
      intro x y a b
      rw [actualDualNumberBaseChangeLinearEquiv_tmul,
        actualDualNumberBaseChangeLinearEquiv_tmul,
        actualDualNumberBaseChangeLinearEquiv_tmul]
      apply TrivSqZeroExt.ext <;>
        simp [DualNumber.snd_mul, Algebra.smul_def, mul_add, add_mul,
          mul_comm, mul_left_comm, mul_assoc])
    (by
      rw [actualDualNumberBaseChangeLinearEquiv_tmul]
      apply TrivSqZeroExt.ext <;> simp)

theorem actualDualNumberBaseChangeAlgEquiv_tmul (x : DualNumber K) (a : A) :
    actualDualNumberBaseChangeAlgEquiv K A (x ⊗ₜ[K] a) =
      (⟨x.fst • a, x.snd • a⟩ : DualNumber A) :=
  actualDualNumberBaseChangeLinearEquiv_tmul K A x a

theorem actualDualNumberBaseChangeAlgEquiv_naturality
    {B : Type w} [CommRing B] [Algebra K B] (f : A →ₐ[K] B)
    (x : DualNumber K ⊗[K] A) :
    actualDualNumberBaseChangeAlgEquiv K B
      (Algebra.TensorProduct.map (AlgHom.id K (DualNumber K)) f x) =
        dualNumberRingMap f.toRingHom (actualDualNumberBaseChangeAlgEquiv K A x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        actualDualNumberBaseChangeAlgEquiv_tmul]
      apply TrivSqZeroExt.ext <;>
        simp [dualNumberRingMap, Algebra.smul_def]
  | add x y hx hy => simp [hx, hy]

end Ladic
