/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitDescentMatchingTrivializationBasic
public import Ladic.GmTorsorDescentRecoveryLinear

/-! The effective descent trivialization and the Beck matching coordinate
agree. Thus recovery retains the chosen local frame, not only its
isomorphism class. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

/-- The categorical equalizer coordinate is the transpose of the
scalar-extension trivialization. -/
theorem cechUnitDescentEqualizerIso_comp_inclusion (g : CechUnitCocycle R S) :
    (cechUnitDescentEqualizerIso R S g).hom ≫ cechUnitEqualizerInclusion R S g =
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)).homEquiv _ _
        (cechUnitDescentIso R S g).hom := by
  exact comparisonUnit_map_comp_equalizer_ι
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
    (cechUnitDescendedModule R S g) (cechUnitCoalgebra R S g)
    (cechUnitDescentCoalgebraIso R S g).hom

/-- The chosen descent trivialization at 1⊗m is exactly the matching scalar
already used in the verified affine associated-section recovery. -/
theorem cechUnitDescentLinearEquiv_one_tmul (g : CechUnitCocycle R S)
    (m : cechUnitDescendedModule R S g) :
    cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m) =
      (cechUnitDescendedModuleMatchingLinearEquiv R S g m).val := by
  have h := ConcreteCategory.congr_hom
    (cechUnitDescentEqualizerIso_comp_inclusion R S g) m
  change cechUnitEqualizerInclusion R S g ((cechUnitDescentEqualizerIso R S g).hom m) =
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)).homEquiv _ _
      (cechUnitDescentIso R S g).hom m at h
  change cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m) =
    (cechUnitEqualizerMatchingEquiv R S g ((cechUnitDescentEqualizerIso R S g).hom m)).val
  rw [cechUnitEqualizerMatchingEquiv_val]
  exact h.symm

/-- All tensor generators carry their expected scalar coordinate. -/
theorem cechUnitDescentLinearEquiv_tmul (g : CechUnitCocycle R S)
    (s : S) (m : cechUnitDescendedModule R S g) :
    cechUnitDescentLinearEquiv R S g (s ⊗ₜ[R] m) =
      s * (cechUnitDescendedModuleMatchingLinearEquiv R S g m).val := by
  calc
    _ = cechUnitDescentLinearEquiv R S g (s • ((1 : S) ⊗ₜ[R] m)) := by
      congr 1
      simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    _ = s • cechUnitDescentLinearEquiv R S g ((1 : S) ⊗ₜ[R] m) := map_smul _ _ _
    _ = _ := by rw [cechUnitDescentLinearEquiv_one_tmul]; rfl

end Ladic
