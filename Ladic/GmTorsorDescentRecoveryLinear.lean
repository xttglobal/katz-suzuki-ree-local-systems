/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorDescentRecoveryAlgebra

/-! The effective descent comparison with matching scalars is R-linear. The
underlying equivalence is exactly the previously constructed comparison, and
its scalar projection is the categorical equalizer inclusion. -/

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Matching scalars form an R-submodule of S. Its carrier is the
matching equation used by effective cocycle descent. -/
def cechUnitMatchingSubmodule (g : CechUnitCocycle R S) : Submodule R S where
  carrier := {s | (s ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] s}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] x at hx
    change (y ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] y at hy
    change ((x + y) ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) =
      (1 : S) ⊗ₜ[R] (x + y)
    simpa only [TensorProduct.add_tmul, add_mul, TensorProduct.tmul_add] using
      congrArg₂ (· + ·) hx hy
  smul_mem' r x hx := by
    change (x ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] x at hx
    change ((r • x) ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) =
      (1 : S) ⊗ₜ[R] (r • x)
    rw [← cechUnitCoaction_apply] at hx ⊢
    change ((cechUnitCoaction R S g.unit).restrictScalars R) (r • x) =
      (Algebra.TensorProduct.includeRight : S →ₐ[R] S ⊗[R] S).toLinearMap (r • x)
    rw [map_smul, map_smul]
    exact congrArg (r • ·) hx

@[simp] theorem mem_cechUnitMatchingSubmodule (g : CechUnitCocycle R S) (s : S) :
    s ∈ cechUnitMatchingSubmodule R S g ↔
      (s ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] s := Iff.rfl

variable [Module.FaithfullyFlat R S]

/-- The linear inclusion of the Beck equalizer into its scalar module. The
target uses the restriction-of-scalars module structure. -/
def cechUnitEqualizerInclusion (g : CechUnitCocycle R S) :
    Comonad.ComonadicityInternal.comparisonRightAdjointObj
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
        (cechUnitCoalgebra R S g) ⟶
      (ModuleCat.restrictScalars (algebraMap R S)).obj (cechUnitCoalgebra R S g).A :=
  equalizer.ι _ _

/-- The original set comparison remembers exactly the equalizer inclusion;
this identity is what proves its linearity. -/
theorem cechUnitEqualizerMatchingEquiv_val (g : CechUnitCocycle R S)
    (x : ↥(Comonad.ComonadicityInternal.comparisonRightAdjointObj
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
      (cechUnitCoalgebra R S g) : ModuleCat.{u} R)) :
    (cechUnitEqualizerMatchingEquiv R S g x).val = cechUnitEqualizerInclusion R S g x := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)
  let A := cechUnitCoalgebra R S g
  let f := (ModuleCat.restrictScalars (algebraMap R S)).map A.a
  let h := adj.unit.app ((ModuleCat.restrictScalars (algebraMap R S)).obj A.A)
  let F := forget (ModuleCat.{u} R)
  have hw : (PreservesEqualizer.iso F f h).hom ≫
      (Types.equalizerIso (F.map f) (F.map h)).hom ≫ ↾Subtype.val =
        F.map (equalizer.ι f h) := by
    rw [Types.equalizerIso_hom_comp_subtype, PreservesEqualizer.iso_hom,
      equalizerComparison_comp_π]
  exact ConcreteCategory.congr_hom hw x

/-- The Beck-equalizer equivalence, now with proved addition and R-scalar
compatibility. No alternative set bijection is chosen. -/
def cechUnitEqualizerMatchingLinearEquiv (g : CechUnitCocycle R S) :
    (Comonad.ComonadicityInternal.comparisonRightAdjointObj
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
      (cechUnitCoalgebra R S g) : ModuleCat.{u} R) ≃ₗ[R]
        cechUnitMatchingSubmodule R S g where
  toEquiv := cechUnitEqualizerMatchingEquiv R S g
  map_add' x y := by
    apply Subtype.ext
    change (cechUnitEqualizerMatchingEquiv R S g (x + y)).val =
      (cechUnitEqualizerMatchingEquiv R S g x).val +
        (cechUnitEqualizerMatchingEquiv R S g y).val
    rw [cechUnitEqualizerMatchingEquiv_val, cechUnitEqualizerMatchingEquiv_val,
      cechUnitEqualizerMatchingEquiv_val]
    exact map_add (cechUnitEqualizerInclusion R S g).hom x y
  map_smul' r x := by
    apply Subtype.ext
    change (cechUnitEqualizerMatchingEquiv R S g (r • x)).val =
      r • (cechUnitEqualizerMatchingEquiv R S g x).val
    rw [cechUnitEqualizerMatchingEquiv_val, cechUnitEqualizerMatchingEquiv_val]
    let sx : S := cechUnitEqualizerInclusion R S g x
    let srx : S := cechUnitEqualizerInclusion R S g (r • x)
    have h : srx = algebraMap R S r * sx :=
      (cechUnitEqualizerInclusion R S g).hom.map_smul r x
    exact h.trans (Algebra.smul_def r sx).symm

/-- Effective unit-cocycle descent recovers precisely the R-module of
matching local scalars, through the original coalgebra comparison. -/
def cechUnitDescendedModuleMatchingLinearEquiv (g : CechUnitCocycle R S) :
    cechUnitDescendedModule R S g ≃ₗ[R] cechUnitMatchingSubmodule R S g :=
  (cechUnitDescentEqualizerIso R S g).toLinearEquiv.trans
    (cechUnitEqualizerMatchingLinearEquiv R S g)

/-- Forgetting linearity returns exactly the established set recovery map. -/
theorem cechUnitDescendedModuleMatchingLinearEquiv_toEquiv (g : CechUnitCocycle R S) :
    (cechUnitDescendedModuleMatchingLinearEquiv R S g).toEquiv =
      cechUnitDescendedModuleMatchingEquiv R S g := rfl

end Ladic
