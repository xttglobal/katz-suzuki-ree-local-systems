/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromy
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.FieldTheory.AlgebraicClosure

/-! Scalar extension of the Fourier representation, whose vector space may
be in a larger universe than its coefficient field. The basis of size `D`
identifies the tensor extension with small coordinates, while the kernel and
image retain the action of the original representation. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open Representation Module
open scoped TensorProduct

variable {T V Γ : Type*} [Field T] [AddCommGroup V] [Module T V] [Group Γ]
variable (F : Type*) [Field F] [Algebra T F] {d : ℕ} (b : Basis (Fin d) T V)

private def coordinateChange : F ⊗[T] V ≃ₗ[F] (Fin d → F) :=
  (Algebra.TensorProduct.basis F b).equivFun

/-- The scalar extension of an endomorphism, in the scalar-extended basis
rather than in a prespecified coordinate model. -/
def endScalarExtension : Module.End T V →* Module.End F (Fin d → F) :=
  (coordinateChange F b).conjRingEquiv.toMonoidHom.comp
    (Module.End.baseChangeHom T F V).toMonoidHom

theorem endScalarExtension_injective : Function.Injective (endScalarExtension F b) := by
  intro f g he
  have hfg : f.baseChange F = g.baseChange F :=
    (coordinateChange F b).conjRingEquiv.injective he
  apply (LinearMap.toMatrixAlgEquiv b).injective
  have hm := congrArg (LinearMap.toMatrix (Algebra.TensorProduct.basis F b)
    (Algebra.TensorProduct.basis F b)) hfg
  rw [LinearMap.toMatrix_baseChange, LinearMap.toMatrix_baseChange] at hm
  ext i j
  exact (algebraMap T F).injective (congrFun (congrFun hm i) j)

def scalarExtension (r : Representation T Γ V) : Representation F Γ (Fin d → F) :=
  (endScalarExtension F b).comp r

/-- This is the tensor extension, with the extended basis used only to
move from the stalk universe to finite coordinates. -/
def scalarExtensionEquiv (r : Representation T Γ V) :
    Representation.Equiv ((Module.End.baseChangeHom T F V).toMonoidHom.comp r)
      (scalarExtension F b r) := by
  refine Representation.Equiv.mk (coordinateChange F b) (fun g => ?_)
  apply LinearMap.ext
  intro x
  change coordinateChange F b ((r g).baseChange F x) =
    coordinateChange F b ((r g).baseChange F ((coordinateChange F b).symm (coordinateChange F b x)))
  rw [LinearEquiv.symm_apply_apply]

theorem scalarExtension_eq_one (r : Representation T Γ V) (g : Γ) :
    scalarExtension F b r g = 1 ↔ r g = 1 := by
  change endScalarExtension F b (r g) = 1 ↔ r g = 1
  exact map_eq_one_iff _ (endScalarExtension_injective F b)

theorem scalarExtension_ker (r : Representation T Γ V) :
    (scalarExtension F b r).toHomUnits.ker = r.toHomUnits.ker := by
  ext g
  change (scalarExtension F b r).toHomUnits g = 1 ↔ r.toHomUnits g = 1
  constructor
  · intro h
    apply Units.ext
    exact (scalarExtension_eq_one F b r g).mp (congrArg Units.val h)
  · intro h
    apply Units.ext
    exact (scalarExtension_eq_one F b r g).mpr (congrArg Units.val h)

/-- Scalar extension preserves the geometric image as a group. -/
def scalarExtension_imageEquiv (r : Representation T Γ V) :
    r.toHomUnits.range ≃* (scalarExtension F b r).toHomUnits.range :=
  (QuotientGroup.quotientKerEquivRange r.toHomUnits).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq (scalarExtension_ker F b r).symm).trans
      (QuotientGroup.quotientKerEquivRange (scalarExtension F b r).toHomUnits))

section Closure
variable {T : Type} {V Γ : Type*} [Field T] [AddCommGroup V] [Module T V] [Group Γ]
  [FiniteDimensional T V]

/-- Extend a rank-`D` Fourier stalk over its original finite coefficient
field to an algebraically closed coefficient field. -/
def suzukiScalarExtension (n : ℕ) (r : Representation T Γ V)
    (rank : finrank T V = D n) : Representation (AlgebraicClosure T) Γ (W n (AlgebraicClosure T)) :=
  scalarExtension (AlgebraicClosure T) (Module.finBasisOfFinrankEq T V rank) r

theorem suzukiScalarExtension_image (n : ℕ) (r : Representation T Γ V)
    (rank : finrank T V = D n) :
    Nonempty (r.toHomUnits.range ≃* G n) ↔
      Nonempty ((suzukiScalarExtension n r rank).toHomUnits.range ≃* G n) := by
  let e := scalarExtension_imageEquiv (AlgebraicClosure T) (Module.finBasisOfFinrankEq T V rank) r
  exact ⟨fun ⟨f⟩ => ⟨e.symm.trans f⟩, fun ⟨f⟩ => ⟨e.trans f⟩⟩

/-- Kernel containment on a specified inertia group is preserved by the
extension from the original coefficient field. -/
theorem suzukiScalarExtension_inertiaKernel (n : ℕ) (r : Representation T Γ V)
    (rank : finrank T V = D n) {I : Type*} [Group I] (i : I →* Γ)
    (N : Subgroup I) :
    N ≤ ((suzukiScalarExtension n r rank).comp i).ker ↔ N ≤ (r.comp i).ker := by
  constructor
  · intro h g hg
    exact (scalarExtension_eq_one (AlgebraicClosure T) (Module.finBasisOfFinrankEq T V rank)
      r (i g)).mp (h hg)
  · intro h g hg
    exact (scalarExtension_eq_one (AlgebraicClosure T) (Module.finBasisOfFinrankEq T V rank)
      r (i g)).mpr (h hg)

end Closure
end Suzuki.GrossMonodromy
