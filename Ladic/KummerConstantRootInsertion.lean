/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RootPowerSectionsMap
public import Ladic.ConstantRootPresheafMap

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
attribute [local irreducible] ringRootsOfUnitySheaf ringRootsOfUnitySectionsIso

variable (K : Type w) [Field K]
  (c : (Functor.const Cᵒᵖ).obj (CommRingCat.of K) ⟶ R.obj)

theorem constantRootPresheafMap_inclusion_app (n : ℕ) (U : Cᵒᵖ)
    (a : Additive (rootsOfUnity n K)) :
    ((ringRootsOfUnityInclusion R n).hom.app U
      ((constantRootPresheafMap K R n c).app U a)).toMul =
        Units.map (c.app U).hom.toMonoidHom a.toMul.val :=
  rootSections_inclusion_inverse (R.obj.obj U) n ((ringRootsOfUnitySheaf R n).obj.obj U)
    (ringRootsOfUnitySectionsIso R n U) ((ringRootsOfUnityInclusion R n).hom.app U)
    (ringRootsOfUnitySectionsIso_hom_val R n U)
    (Additive.ofMul (rootsOfUnityRingMap (c.app U).hom n a.toMul))



end Ladic
