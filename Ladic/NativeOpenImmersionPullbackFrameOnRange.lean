/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeRestrictionFrameFromPullback
import Ladic.SchemeRankOneLocalTrivializations
import Ladic.ModuleFrameTrivializations
import Ladic.NativeGeometricLinePullback

/-! A unit trivialization after an original open immersion supplies a
frame on its ambient image. Scheme-module pullback composition, the
original image isomorphism, restriction and slice equivalences give the
frame section. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y : Scheme.{u}} (i : Y ⟶ X) [IsOpenImmersion i]
  (M : X.Modules)
  (e : (Scheme.Modules.pullback i).obj M ≅ SheafOfModules.unit Y.ringCatSheaf)

def nativeModuleOverRangeUnitIsoOfPullback :
    M.over i.opensRange ≅ SheafOfModules.unit (X.ringCatSheaf.over i.opensRange) := by
  let j := i.isoOpensRange.inv
  have hj : j ≫ i = i.opensRange.ι := i.isoOpensRange_inv_comp
  let e' : (Scheme.Modules.pullback i.opensRange.ι).obj M ≅
      SheafOfModules.unit i.opensRange.toScheme.ringCatSheaf :=
    eqToIso (congrArg (fun f : i.opensRange.toScheme ⟶ X =>
      (Scheme.Modules.pullback f).obj M) hj.symm) ≪≫
      ((Scheme.Modules.pullbackComp j i).app M).symm ≪≫
      (Scheme.Modules.pullback j).mapIso e ≪≫ nativeModulePullbackUnitIso j
  exact schemeModuleOverUnitIso M i.opensRange
    (nativeRestrictionFrameFromPullback i.opensRange.ι M _ e')

def nativeModuleFrameOnRangeOfPullback :
    (moduleLineFrameSheaf X.sheaf M).obj.obj (op i.opensRange) :=
  moduleFrameOfTrivialization X.sheaf M i.opensRange
    (nativeModuleOverRangeUnitIsoOfPullback i M e).symm

end Ladic
