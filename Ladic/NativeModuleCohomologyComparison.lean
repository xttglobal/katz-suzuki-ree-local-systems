/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeModuleEnoughInjectives
public import Ladic.NativeModuleInjectiveFlasque
public import Ladic.SheafCohomologyRepresentableSections
public import Ladic.SheafCohomologyTerminalComparison
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map

/-! The exact forgetful functor and the tautological integer section
induce a comparison from represented Ext to underlying abelian
represented cohomology. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : TopCat.{u}) (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

def nativeRepresentableIntegerMap (U : Opens X) :
    (freeAbelianRepresentableFunctor (Opens.grothendieckTopology X)).obj U ⟶
      (SheafOfModules.toSheaf R).obj ((nativeFreeRepresentableFunctor X R).obj U) :=
  (freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) U _).symm
    (nativeFreeRepresentableHomEquiv X R U _ (𝟙 _))

def nativeRepresentableCohomologyComparison (U : Opens X)
    (M : SheafOfModules.{u} R) (i : ℕ) :
    Ext.{u} ((nativeFreeRepresentableFunctor X R).obj U) M i →+
      Sheaf.H'.{u} ((SheafOfModules.toSheaf R).obj M) i U :=
  (Ext.precomp (Ext.mk₀ (nativeRepresentableIntegerMap X R U)) _ (zero_add i)).comp
    ((SheafOfModules.toSheaf R).mapExtAddHom _ M i)

theorem nativeRepresentableCohomologyComparison_zero (U : Opens X)
    (M : SheafOfModules.{u} R)
    (f : (nativeFreeRepresentableFunctor X R).obj U ⟶ M) :
    sheafCohomologyRepresentableZeroEquiv (Opens.grothendieckTopology X) _ U
      (nativeRepresentableCohomologyComparison X R U M 0 (Ext.mk₀ f)) =
      nativeFreeRepresentableHomEquiv X R U M f := by
  change sheafCohomologyRepresentableZeroEquiv _ _ U
    ((Ext.mk₀ (nativeRepresentableIntegerMap X R U)).comp
      ((Ext.mk₀ f).mapExactFunctor (SheafOfModules.toSheaf R)) (zero_add 0)) = _
  rw [Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
  rw [sheafCohomologyRepresentableZeroEquiv_mk₀,
    freeAbelianRepresentableHomAddEquiv_naturality]
  rw [show freeAbelianRepresentableHomAddEquiv (Opens.grothendieckTopology X) U _
      (nativeRepresentableIntegerMap X R U) =
      nativeFreeRepresentableHomEquiv X R U _ (𝟙 _) from
    (freeAbelianRepresentableHomAddEquiv _ U _).apply_symm_apply _]
  change f.val.app (op U) (nativeFreeRepresentableHomEquiv X R U _ (𝟙 _)) = _
  simpa only [Category.id_comp] using
    (nativeFreeRepresentableHomEquiv_comp X R U (𝟙 _) f).symm

theorem nativeRepresentableCohomologyComparison_zero_bijective (U : Opens X)
    (M : SheafOfModules.{u} R) :
    Function.Bijective (nativeRepresentableCohomologyComparison X R U M 0) := by
  have h :
      (sheafCohomologyRepresentableZeroEquiv (Opens.grothendieckTopology X) _ U).toEquiv ∘
          nativeRepresentableCohomologyComparison X R U M 0 ∘ Ext.mk₀ =
        nativeFreeRepresentableHomEquiv X R U M := by
    funext f
    exact nativeRepresentableCohomologyComparison_zero X R U M f
  have hb : Function.Bijective
      ((sheafCohomologyRepresentableZeroEquiv (Opens.grothendieckTopology X) _ U).toEquiv ∘
        nativeRepresentableCohomologyComparison X R U M 0 ∘ Ext.mk₀) :=
    h ▸ (nativeFreeRepresentableHomEquiv X R U M).bijective
  have hb' : Function.Bijective
      (nativeRepresentableCohomologyComparison X R U M 0 ∘ Ext.mk₀) :=
    ((sheafCohomologyRepresentableZeroEquiv _ _ U).bijective.of_comp_iff' _).mp hb
  exact (Function.Bijective.of_comp_iff
    (nativeRepresentableCohomologyComparison X R U M 0) (Ext.mk₀_bijective _ _)).mp hb'

end Ladic
