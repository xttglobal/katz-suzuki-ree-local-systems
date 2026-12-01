/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CechUnitEffectiveDescent
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! The module constructed by effective unit-cocycle descent has precisely
the expected matching local scalars as its elements. The comparison uses
the coalgebra isomorphism retained by effective descent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

/-- Effective descent identifies the constructed module with the Beck
equalizer of its specified cocycle, not merely with some free local line. -/
def cechUnitDescentEqualizerIso (g : CechUnitCocycle R S) :
    cechUnitDescendedModule R S g ≅
      Comonad.ComonadicityInternal.comparisonRightAdjointObj
        (ModuleCat.extendRestrictScalarsAdj (algebraMap R S))
        (cechUnitCoalgebra R S g) := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)
  letI : (Comonad.comparison adj).IsEquivalence := cechScalarComparison_isEquivalence R S
  exact asIso ((Comonad.ComonadicityInternal.comparisonAdjunction adj).unit.app (cechUnitDescendedModule R S g)) ≪≫
    (Comonad.ComonadicityInternal.rightAdjointComparison adj).mapIso (cechUnitDescentCoalgebraIso R S g)

/-- The matching scalars for the coaction convention. -/
def CechUnitMatchingScalars (g : CechUnitCocycle R S) :=
  {s : S // (s ⊗ₜ[R] (1 : S)) * (g.unit : S ⊗[R] S) = (1 : S) ⊗ₜ[R] s}

/-- The abstract categorical equalizer has exactly the tensor matching
equation as its elements. -/
def cechUnitEqualizerMatchingEquiv (g : CechUnitCocycle R S) :
    ↥(Comonad.ComonadicityInternal.comparisonRightAdjointObj
        (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))
        (cechUnitCoalgebra R S g) : ModuleCat.{u} R) ≃ CechUnitMatchingScalars R S g := by
  let adj := ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)
  let A := cechUnitCoalgebra R S g
  let f := (ModuleCat.restrictScalars (algebraMap R S)).map A.a
  let h := adj.unit.app ((ModuleCat.restrictScalars (algebraMap R S)).obj A.A)
  let E := (PreservesEqualizer.iso (forget (ModuleCat.{u} R)) f h) ≪≫
    Types.equalizerIso ((forget (ModuleCat.{u} R)).map f)
      ((forget (ModuleCat.{u} R)).map h)
  refine E.toEquiv.trans ?_
  refine
    { toFun := fun x => ⟨x.val, ?_⟩
      invFun := fun x => ⟨x.val, ?_⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  · let s : S := x.val
    have hx : (nativeComonadTensorIso R S S).hom (cechUnitCoaction R S g.unit s) =
        (nativeComonadTensorIso R S S).hom ((1 : S) ⊗ₜ[R] s) := x.property
    exact (cechUnitCoaction_apply R S g.unit s).symm.trans
      ((nativeComonadTensorIso R S S).toLinearEquiv.injective hx)
  · let s : S := x.val
    have hx : cechUnitCoaction R S g.unit s = (1 : S) ⊗ₜ[R] s :=
      (cechUnitCoaction_apply R S g.unit s).trans x.property
    exact congrArg (nativeComonadTensorIso R S S).hom hx

/-- Elements of the descended module are equivalent to the local scalars
satisfying its original unit cocycle. -/
def cechUnitDescendedModuleMatchingEquiv (g : CechUnitCocycle R S) :
    cechUnitDescendedModule R S g ≃ CechUnitMatchingScalars R S g :=
  (cechUnitDescentEqualizerIso R S g).toLinearEquiv.toEquiv.trans
    (cechUnitEqualizerMatchingEquiv R S g)

end Ladic
