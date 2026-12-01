/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenInverseImageRestrictionSections
import Ladic.NativeProetaleBinaryOpenMayerVietoris

/-! The base-change terminal object identifies the original adjunction
section map with evaluation at the original open chart. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

def nativeOpenBaseChangeIdentityIso :
    (proetaleBaseChange j).obj (ProEt.mk (𝟙 X)) ≅ ProEt.mk (𝟙 Y) :=
  (proetaleBaseChangeIdentityIsTerminal j).uniqueUpToIso (proetaleIdentityIsTerminal Y)

def nativeOpenComposedIdentityIso :
    (proetaleCompose j).obj (ProEt.mk (𝟙 Y)) ≅ ProEt.mk j :=
  MorphismProperty.Over.isoMk (Iso.refl Y) (by simp [proetaleCompose, proetaleSliceInverse])

def nativeOpenComposedBaseChangeTerminalIso :
    (proetaleCompose j).obj ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X))) ≅
      ProEt.mk j :=
  (proetaleCompose j).mapIso (nativeOpenBaseChangeIdentityIso j) ≪≫
    nativeOpenComposedIdentityIso j

def nativeOpenRestrictionBaseChangeChartSectionsIso :
    nativeProetaleAbelianRestrictionFunctor (ProEt.mk j) ⋙
      (sheafSections (ProEt.topology Y) Ab.{u+1}).obj
        (op ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X)))) ≅
    (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j)) :=
  NatIso.ofComponents
    (fun F => F.obj.mapIso (nativeOpenComposedBaseChangeTerminalIso j).op.symm)
    (by intro F G a; exact (a.hom.naturality _).symm)

 theorem nativeOpenRestrictionTerminalSections_square :
    nativeOpenRestrictionBaseChangeTerminalSectionsMap j ≫
      (nativeOpenRestrictionBaseChangeChartSectionsIso j).hom =
    (sheafSections (ProEt.topology X) Ab.{u+1}).map
      (nativeProetaleObjectTerminalHom (ProEt.mk j)).op := by
  apply NatTrans.ext
  funext F
  change F.obj.map
      ((nativeProetaleComposeBaseChangeAdjunction j).counit.app (ProEt.mk (𝟙 X))).op ≫
    F.obj.map (nativeOpenComposedBaseChangeTerminalIso j).inv.op =
      F.obj.map (nativeProetaleObjectTerminalHom (ProEt.mk j)).op
  rw [← Functor.map_comp, ← op_comp]
  congr 1
  exact congrArg Quiver.Hom.op
    ((proetaleIdentityIsTerminal X).hom_ext _ _)

end Ladic
