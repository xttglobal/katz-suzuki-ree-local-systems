/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitDescentBaseChangeKernel
public import Ladic.CechUnitBaseChange

/-! Effective unit-cocycle descent commutes with flat base change. The
comparison is constructed from the matching equations and retains the
canonical local scalar coordinates, not just existence of an isomorphism. -/

@[expose] public noncomputable section
open TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

/-- Base change of the matching defect, on the original scalar generators. -/
theorem cechUnitMatchingDefect_baseChange_one (g : CechUnitCocycle R S) (s : S) :
    cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A) ((1 : A) ⊗ₜ[R] s) =
      cechUnitBaseChangeMap R S A (cechUnitMatchingDefect R S g s) := by
  simp only [cechUnitMatchingDefect_apply, CechUnitCocycle.baseChange_unit,
    map_sub, map_mul, cechUnitBaseChangeMap_tmul, ← Algebra.TensorProduct.one_def]

/-- The double-overlap comparison is A-linear on arbitrary tensors. -/
theorem cechUnitBaseChangeDoubleEquiv_scalar (a : A) (z : S ⊗[R] S) :
    cechUnitBaseChangeDoubleEquiv R S A (a ⊗ₜ[R] z) =
      a • cechUnitBaseChangeMap R S A z := by
  change cechUnitBaseChangeDoubleEquiv R S A (a ⊗ₜ[R] z) =
    a • cechUnitBaseChangeDoubleEquiv R S A ((1 : A) ⊗ₜ[R] z)
  calc
    _ = cechUnitBaseChangeDoubleEquiv R S A (a • ((1 : A) ⊗ₜ[R] z)) := by
      congr 1
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = _ := (cechUnitBaseChangeDoubleEquiv R S A).toLinearEquiv.map_smul a _

/-- The base-changed matching equation is the scalar extension of the old
one through the canonical double-overlap equivalence. -/
theorem cechUnitMatchingDefect_baseChange (g : CechUnitCocycle R S) :
    cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A) =
      (cechUnitBaseChangeDoubleEquiv R S A).toLinearMap.comp
        ((cechUnitMatchingDefect R S g).baseChange A) := by
  apply AlgebraTensorModule.ext
  intro a s
  change cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A) (a ⊗ₜ[R] s) =
    cechUnitBaseChangeDoubleEquiv R S A (a ⊗ₜ[R] cechUnitMatchingDefect R S g s)
  calc
    _ = cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A)
        (a • ((1 : A) ⊗ₜ[R] s)) := by
      congr 1
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = a • cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A)
        ((1 : A) ⊗ₜ[R] s) := map_smul _ _ _
    _ = a • cechUnitBaseChangeMap R S A (cechUnitMatchingDefect R S g s) :=
      congrArg (fun z => a • z) (cechUnitMatchingDefect_baseChange_one R S A g s)
    _ = _ := (cechUnitBaseChangeDoubleEquiv_scalar R S A a _).symm

/-- The equivalence of double-overlap coordinates preserves exactly the
kernel defining matching local scalars. No flatness is needed for this step. -/
theorem cechUnitMatchingDefect_baseChange_ker (g : CechUnitCocycle R S) :
    ((cechUnitMatchingDefect R S g).baseChange A).ker =
      (cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A)).ker := by
  ext x
  change (cechUnitMatchingDefect R S g).baseChange A x = 0 ↔
    cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A) x = 0
  have hx := LinearMap.congr_fun (cechUnitMatchingDefect_baseChange R S A g) x
  change cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A) x =
    cechUnitBaseChangeDoubleEquiv R S A ((cechUnitMatchingDefect R S g).baseChange A x) at hx
  constructor
  · intro h
    exact hx.trans ((congrArg (cechUnitBaseChangeDoubleEquiv R S A) h).trans (map_zero _))
  · intro h
    exact (cechUnitBaseChangeDoubleEquiv R S A).injective
      (hx.symm.trans (h.trans (map_zero _).symm))

variable [Module.Flat R A]

/-- Matching scalar modules commute with flat base change by the
canonical tensor map, rather than an arbitrary module equivalence. -/
def cechUnitMatchingBaseChangeEquiv (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitMatchingSubmodule R S g ≃ₗ[A]
      cechUnitMatchingSubmodule A (A ⊗[R] S) (g.baseChange R S A) :=
  (cechUnitMatchingTensorKernelEquiv R S A g).trans
    ((LinearEquiv.ofEq _ _ (cechUnitMatchingDefect_baseChange_ker R S A g)).trans
      (cechUnitMatchingKernelEquiv A (A ⊗[R] S) (g.baseChange R S A)).symm)

theorem cechUnitMatchingBaseChangeEquiv_tmul (g : CechUnitCocycle R S)
    (a : A) (s : cechUnitMatchingSubmodule R S g) :
    (cechUnitMatchingBaseChangeEquiv R S A g (a ⊗ₜ[R] s)).val = a ⊗ₜ[R] (s.val : S) := rfl

theorem cechUnitMatchingBaseChangeEquiv_val (g : CechUnitCocycle R S)
    (x : A ⊗[R] cechUnitMatchingSubmodule R S g) :
    (cechUnitMatchingBaseChangeEquiv R S A g x).val =
      (cechUnitMatchingSubmodule R S g).subtype.baseChange A x :=
  cechUnitMatchingTensorKernelEquiv_val R S A g x

variable [Module.FaithfullyFlat R S]

/-- The effectively descended module commutes with flat scalar extension.
Faithful flatness of A⊗S over A is inferred from that of S over R. -/
def cechUnitDescentBaseChangeEquiv (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitDescendedModule R S g ≃ₗ[A]
      cechUnitDescendedModule A (A ⊗[R] S) (g.baseChange R S A) :=
  (AlgebraTensorModule.congr (LinearEquiv.refl A A)
    (cechUnitDescendedModuleMatchingLinearEquiv R S g)).trans
    ((cechUnitMatchingBaseChangeEquiv R S A g).trans
      (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S)
        (g.baseChange R S A)).symm)

/-- In the matching scalar coordinates, base change is precisely
extension of scalars. This retains the local descent normalization. -/
theorem cechUnitDescentBaseChangeEquiv_tmul (g : CechUnitCocycle R S)
    (a : A) (m : cechUnitDescendedModule R S g) :
    (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S) (g.baseChange R S A)
      (cechUnitDescentBaseChangeEquiv R S A g (a ⊗ₜ[R] m))).val =
    a ⊗ₜ[R] (cechUnitDescendedModuleMatchingLinearEquiv R S g m).val := by
  let e := cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S) (g.baseChange R S A)
  change (e (e.symm (cechUnitMatchingBaseChangeEquiv R S A g
    (a ⊗ₜ[R] cechUnitDescendedModuleMatchingLinearEquiv R S g m)))).val = _
  exact (congrArg (fun x : cechUnitMatchingSubmodule A (A ⊗[R] S) (g.baseChange R S A) => x.val)
    (e.apply_symm_apply _)).trans (cechUnitMatchingBaseChangeEquiv_tmul R S A g a _)

end Ladic
