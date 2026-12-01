/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitDescentBaseChange
public import Ladic.CechUnitDescentMatchingTrivialization
public import Ladic.FaithfullyFlatLineMap

/-! Effective descent of a unit cocycle commutes with every ring base
change. The comparison retains the matching-scalar coordinate and uses
faithful flatness of the original cover, not flatness of the new base ring. -/

@[expose] public noncomputable section
open TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S A : Type u) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Algebra R A]

/-- The tensorized matching inclusion lands in the base-changed matching
module, without any flatness hypothesis. -/
def cechUnitMatchingArbitraryBaseChangeMap (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitMatchingSubmodule R S g →ₗ[A]
      cechUnitMatchingSubmodule A (A ⊗[R] S) (g.baseChange R S A) :=
  ((cechUnitMatchingSubmodule R S g).subtype.baseChange A).codRestrict _ (by
    intro x
    induction x using TensorProduct.induction_on with
    | zero =>
        simpa only [map_zero] using (cechUnitMatchingSubmodule A (A ⊗[R] S)
          (g.baseChange R S A)).zero_mem
    | add x y hx hy =>
        simpa only [map_add] using (cechUnitMatchingSubmodule A _ _).add_mem hx hy
    | tmul a s =>
        rw [cechUnitMatchingSubmodule_eq_ker]
        change cechUnitMatchingDefect A (A ⊗[R] S) (g.baseChange R S A)
          (a ⊗ₜ[R] (s.val : S)) = 0
        have hs : cechUnitMatchingDefect R S g (s.val : S) = 0 := by
          rw [cechUnitMatchingDefect_apply, sub_eq_zero]
          exact s.property
        rw [cechUnitMatchingDefect_baseChange]
        change cechUnitBaseChangeDoubleEquiv R S A
          (a ⊗ₜ[R] cechUnitMatchingDefect R S g s.val) = 0
        rw [hs, TensorProduct.tmul_zero, map_zero])

theorem cechUnitMatchingArbitraryBaseChangeMap_tmul (g : CechUnitCocycle R S)
    (a : A) (s : cechUnitMatchingSubmodule R S g) :
    (cechUnitMatchingArbitraryBaseChangeMap R S A g (a ⊗ₜ[R] s)).val =
      a ⊗ₜ[R] (s.val : S) := rfl

variable [Module.FaithfullyFlat R S]

/-- The canonical comparison of the effectively descended modules. -/
def cechUnitDescentArbitraryBaseChangeMap (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitDescendedModule R S g →ₗ[A]
      cechUnitDescendedModule A (A ⊗[R] S) (g.baseChange R S A) :=
  (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S)
      (g.baseChange R S A)).symm.toLinearMap.comp
    ((cechUnitMatchingArbitraryBaseChangeMap R S A g).comp
      ((cechUnitDescendedModuleMatchingLinearEquiv R S g).toLinearMap.baseChange A))

/-- The comparison has the expected scalar on every tensor generator. -/
theorem cechUnitDescentArbitraryBaseChangeMap_tmul (g : CechUnitCocycle R S)
    (a : A) (m : cechUnitDescendedModule R S g) :
    (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S) (g.baseChange R S A)
      (cechUnitDescentArbitraryBaseChangeMap R S A g (a ⊗ₜ[R] m))).val =
        a ⊗ₜ[R] (cechUnitDescendedModuleMatchingLinearEquiv R S g m).val := by
  change ((cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S)
    (g.baseChange R S A))
    ((cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S)
      (g.baseChange R S A)).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]
  rfl

/-- After the base-changed faithfully flat cover, both maps are the same
explicit line trivialization. Faithful flatness then reflects bijectivity. -/
theorem cechUnitDescentArbitraryBaseChangeMap_bijective (g : CechUnitCocycle R S) :
    Function.Bijective (cechUnitDescentArbitraryBaseChangeMap R S A g) := by
  letI : Algebra S (A ⊗[R] S) := Algebra.TensorProduct.rightAlgebra
  letI : IsScalarTower R S (A ⊗[R] S) := Algebra.TensorProduct.right_isScalarTower
  apply faithfullyFlatLineMap_bijective R S A (A ⊗[R] S)
    (cechUnitDescendedModule R S g)
    (cechUnitDescendedModule A (A ⊗[R] S) (g.baseChange R S A))
    (cechUnitDescentLinearEquiv R S g)
    (cechUnitDescentLinearEquiv A (A ⊗[R] S) (g.baseChange R S A))
  intro m
  exact (cechUnitDescentLinearEquiv_one_tmul A (A ⊗[R] S)
    (g.baseChange R S A) _).trans
      ((cechUnitDescentArbitraryBaseChangeMap_tmul R S A g 1 m).trans
        (congrArg (fun s : S => (1 : A) ⊗ₜ[R] s)
          (cechUnitDescentLinearEquiv_one_tmul R S g m).symm))

/-- Effective unit-cocycle descent commutes with arbitrary ring base
change. In particular, no `[Module.Flat R A]` is required. -/
def cechUnitDescentArbitraryBaseChangeEquiv (g : CechUnitCocycle R S) :
    A ⊗[R] cechUnitDescendedModule R S g ≃ₗ[A]
      cechUnitDescendedModule A (A ⊗[R] S) (g.baseChange R S A) :=
  LinearEquiv.ofBijective (cechUnitDescentArbitraryBaseChangeMap R S A g)
    (cechUnitDescentArbitraryBaseChangeMap_bijective R S A g)

theorem cechUnitDescentArbitraryBaseChangeEquiv_tmul (g : CechUnitCocycle R S)
    (a : A) (m : cechUnitDescendedModule R S g) :
    (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S) (g.baseChange R S A)
      (cechUnitDescentArbitraryBaseChangeEquiv R S A g (a ⊗ₜ[R] m))).val =
        a ⊗ₜ[R] (cechUnitDescendedModuleMatchingLinearEquiv R S g m).val :=
  cechUnitDescentArbitraryBaseChangeMap_tmul R S A g a m

/-- The arbitrary comparison is exactly the established flat comparison
whenever the extra flatness hypothesis happens to hold. -/
theorem cechUnitDescentArbitraryBaseChangeEquiv_eq [Module.Flat R A]
    (g : CechUnitCocycle R S) :
    cechUnitDescentArbitraryBaseChangeEquiv R S A g =
      cechUnitDescentBaseChangeEquiv R S A g := by
  apply LinearEquiv.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy =>
      simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a m =>
      apply (cechUnitDescendedModuleMatchingLinearEquiv A (A ⊗[R] S)
        (g.baseChange R S A)).injective
      apply Subtype.ext
      exact (cechUnitDescentArbitraryBaseChangeEquiv_tmul R S A g a m).trans
        (cechUnitDescentBaseChangeEquiv_tmul R S A g a m).symm

end Ladic
