/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoveryLinear
public import Mathlib.RingTheory.Flat.Equalizer

/-! Flat scalar extension of the matching-scalar module. This is the kernel
step in base-changing effective unit-cocycle descent. -/

@[expose] public noncomputable section
open TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- The defect of the unit-cocycle matching equation. -/
def cechUnitMatchingDefect (g : CechUnitCocycle R S) : S →ₗ[R] S ⊗[R] S :=
  (cechUnitCoaction R S g.unit).restrictScalars R -
    (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap

theorem cechUnitMatchingDefect_apply (g : CechUnitCocycle R S) (s : S) :
    cechUnitMatchingDefect R S g s =
      (s ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) - (1 : S) ⊗ₜ[R] s := by
  change cechUnitCoaction R S g.unit s - (1 : S) ⊗ₜ[R] s = _
  rw [cechUnitCoaction_apply]

/-- The previously constructed matching submodule is precisely this kernel. -/
theorem cechUnitMatchingSubmodule_eq_ker (g : CechUnitCocycle R S) :
    cechUnitMatchingSubmodule R S g = (cechUnitMatchingDefect R S g).ker := by
  ext s
  change ((s ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] s) ↔
    cechUnitMatchingDefect R S g s = 0
  rw [cechUnitMatchingDefect_apply, sub_eq_zero]

/-- This identification is identity on the scalar. -/
def cechUnitMatchingKernelEquiv (g : CechUnitCocycle R S) :
    cechUnitMatchingSubmodule R S g ≃ₗ[R] (cechUnitMatchingDefect R S g).ker :=
  LinearEquiv.ofEq _ _ (cechUnitMatchingSubmodule_eq_ker R S g)

variable (A : Type u) [CommRing A] [Algebra R A] [Module.Flat R A]

/-- Flat base change preserves the matching equation kernel, with its
canonical inclusion into A ⊗ S retained. -/
def cechUnitMatchingTensorKernelEquiv (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitMatchingSubmodule R S g ≃ₗ[A]
      ((cechUnitMatchingDefect R S g).baseChange A).ker :=
  (AlgebraTensorModule.congr (LinearEquiv.refl A A)
    (cechUnitMatchingKernelEquiv R S g)).trans
      ((cechUnitMatchingDefect R S g).tensorKerEquiv A A)

/-- On generators, the comparison sends a ⊗ s to a ⊗ s. -/
theorem cechUnitMatchingTensorKernelEquiv_tmul (g : CechUnitCocycle R S)
    (a : A) (s : cechUnitMatchingSubmodule R S g) :
    (cechUnitMatchingTensorKernelEquiv R S A g (a ⊗ₜ[R] s)).val =
      a ⊗ₜ[R] (s.val : S) := rfl

/-- The entire map has the canonical tensorized scalar inclusion, so the
comparison cannot differ by an unspecified automorphism of the local line. -/
theorem cechUnitMatchingTensorKernelEquiv_val (g : CechUnitCocycle R S)
    (x : A ⊗[R] cechUnitMatchingSubmodule R S g) :
    (cechUnitMatchingTensorKernelEquiv R S A g x).val =
      (cechUnitMatchingSubmodule R S g).subtype.baseChange A x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, Submodule.coe_zero]
  | add x y hx hy =>
      simpa only [map_add, Submodule.coe_add] using congrArg₂ (· + ·) hx hy
  | tmul a s => rfl

end Ladic
