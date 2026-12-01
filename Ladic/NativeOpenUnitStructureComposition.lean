/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenUnitStructureCoordinate

/-! Open-restriction unit coefficients commute with composition and
equality of scheme morphisms. These are ordinary module maps, not a
supplied transition compatibility. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
universe u
variable {X Y Z : Scheme.{u}}

 def nativeOpenUnitStructureMap (f : X ⟶ Y) [IsOpenImmersion f] :
    (SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf : X.Modules) :=
  ((Scheme.Modules.restrictAdjunction f).homEquiv _ _)
    (Scheme.Modules.restrictUnitIso f).hom

 theorem nativeOpenUnitStructureMap_coefficient (f : X ⟶ Y) [IsOpenImmersion f]
    (U : Y.Opens) (x : Γ(Y, U)) :
    Scheme.Modules.Hom.app (nativeOpenUnitStructureMap f) U x = f.app U x :=
  nativeRestrictedUnitAdjointCoefficient f U x

 theorem nativeOpenUnitStructureMap_comp (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] :
    nativeOpenUnitStructureMap g ≫
      (Scheme.Modules.pushforward g).map (nativeOpenUnitStructureMap f) ≫
      (Scheme.Modules.pushforwardComp f g).hom.app (SheafOfModules.unit X.ringCatSheaf) =
    nativeOpenUnitStructureMap (f ≫ g) := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  change Scheme.Modules.Hom.app (nativeOpenUnitStructureMap f) (g ⁻¹ᵁ U)
    (Scheme.Modules.Hom.app (nativeOpenUnitStructureMap g) U x) =
      Scheme.Modules.Hom.app (nativeOpenUnitStructureMap (f ≫ g)) U x
  rw [nativeOpenUnitStructureMap_coefficient, nativeOpenUnitStructureMap_coefficient,
    nativeOpenUnitStructureMap_coefficient]
  rfl

 theorem nativeOpenUnitPushforwardCongrRefl (f : X ⟶ Y) (M : X.Modules) :
    (Scheme.Modules.pushforwardCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  exact (Scheme.Modules.pushforwardCongr_hom_app_app (M := M) (rfl : f = f) U).trans
    (M.presheaf.map_id _)

 theorem nativeOpenUnitStructureMap_congr {f g : X ⟶ Y}
    [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g) :
    nativeOpenUnitStructureMap f ≫
      (Scheme.Modules.pushforwardCongr h).hom.app (SheafOfModules.unit X.ringCatSheaf) =
    nativeOpenUnitStructureMap g := by
  subst g
  have hc := nativeOpenUnitPushforwardCongrRefl f
    (SheafOfModules.unit X.ringCatSheaf : X.Modules)
  have ht := congrArg (fun t => nativeOpenUnitStructureMap f ≫ t) hc
  have hi : nativeOpenUnitStructureMap f ≫
      𝟙 ((Scheme.Modules.pushforward f).obj (SheafOfModules.unit X.ringCatSheaf)) =
      nativeOpenUnitStructureMap f :=
    @Category.comp_id Y.Modules (inferInstance : Category Y.Modules) _ _
      (nativeOpenUnitStructureMap f)
  exact ht.trans hi

end Ladic
