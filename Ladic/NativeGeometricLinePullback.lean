/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeRankOneTrivializations
public import Ladic.TensorPullbackLocal
public import Ladic.LocalLineRefinement
public import Ladic.ModuleLocalIso
public import Ladic.PresheafUniverse
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Limits.Final

/-! Inverse image preserves geometric lines and their tensor product. The
local comparisons come from the ringed-site pullback adjunction, not from the
classification by cohomology. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

local instance nativeOpensPullback_preservesFiniteLimits :
    PreservesFiniteLimits (Opens.map f.base) :=
  preservesFiniteLimits_of_flat _

local instance nativeModulePullback_pushforwardRightAdjoint :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint := by
  change (Scheme.Modules.pushforward f).IsRightAdjoint
  infer_instance

local instance nativeModulePullback_sliceRightAdjoint (U : Y.Opens) :
    (SheafOfModules.pushforward.{u}
      (coefficientOver f.toRingCatSheafHom U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u}
      (coefficientOver f.toRingCatSheafHom U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{u,u,u,u,u} _
  infer_instance

/-- A local basis on U pulls back to the inverse-image open f⁻¹U. -/
def nativeModulePullbackLocalLineIso (M : Y.Modules) (U : Y.Opens)
    (e : M.over U ≅ SheafOfModules.unit (Y.ringCatSheaf.over U)) :
    ((Scheme.Modules.pullback f).obj M).over (f ⁻¹ᵁ U) ≅
      SheafOfModules.unit (X.ringCatSheaf.over (f ⁻¹ᵁ U)) :=
  pullbackLocalLineIso f.toRingCatSheafHom U M e

/-- The inverse images of a trivializing cover still cover X. -/
def nativeModulePullbackLineTrivializations (M : Y.Modules)
    (q : ModuleLineTrivializationData Y.sheaf M) :
    ModuleLineTrivializationData X.sheaf ((Scheme.Modules.pullback f).obj M) where
  I := q.I
  X i := f ⁻¹ᵁ q.X i
  coversTop := coversTop_baseChange (Opens.map f.base) q.coversTop
  trivialization i :=
    (nativeModulePullbackLocalLineIso f M (q.X i) (q.trivialization i).symm).symm

theorem nativeModulePullback_exists_rankOneLocalGenerators (M : Y.Modules)
    (q : M.LocalGeneratorsData.{u}) [q.IsLocallyFreeData]
    (hI : ∀ i, (q.generators i).I = PUnit.{u+1}) :
    ∃ p : ((Scheme.Modules.pullback f).obj M).LocalGeneratorsData.{u},
      p.IsLocallyFreeData ∧ ∀ i, (p.generators i).I = PUnit.{u+1} :=
  nativeLine_exists_rankOneLocalGenerators X _
    (nativeModulePullbackLineTrivializations f M
      (nativeRankOneModuleTrivializations Y M q hI))

/-- The tensor pullback comparison is invertible for geometric lines, as
checked on the common inverse-image cover by local frames. -/
theorem nativeModuleTensorPullbackComparison_isIso (M N : Y.Modules)
    (qM : ModuleLineTrivializationData Y.sheaf M)
    (qN : ModuleLineTrivializationData Y.sheaf N) :
    IsIso (moduleTensorPullbackComparison
      (S := Y.sheaf.obj) (R := X.sheaf.obj)
      f.toRingCatSheafHom M N) := by
  apply module_isIso_of_coversTop
    (coversTop_baseChange (Opens.map f.base)
      (coversTop_product qM.coversTop qN.coversTop))
  rintro ⟨i, j⟩
  exact moduleTensorPullbackComparison_over_isIso
    (S := Y.sheaf.obj) (R := X.sheaf.obj)
    f.toRingCatSheafHom (qM.X i ⨯ qN.X j) M N
    (localLineRefinementIso M prod.fst (qM.trivialization i).symm)
    (localLineRefinementIso N prod.snd (qN.trivialization j).symm)

def nativeModulePullbackTensorIso (M N : Y.Modules)
    (qM : ModuleLineTrivializationData Y.sheaf M)
    (qN : ModuleLineTrivializationData Y.sheaf N) :
    (Scheme.Modules.pullback f).obj (moduleTensor (R := Y.sheaf.obj) M N) ≅
      moduleTensor (R := X.sheaf.obj)
        ((Scheme.Modules.pullback f).obj M) ((Scheme.Modules.pullback f).obj N) := by
  letI := nativeModuleTensorPullbackComparison_isIso f M N qM qN
  exact asIso (moduleTensorPullbackComparison
    (S := Y.sheaf.obj) (R := X.sheaf.obj) f.toRingCatSheafHom M N)

/-- Pullback of the structural unit, via its adjunction comparison. -/
def nativeModulePullbackUnitIso :
    (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit X.ringCatSheaf := by
  letI : (Opens.map f.base).Final := inferInstance
  letI : IsIso (SheafOfModules.pullbackObjUnitToUnit
      (F := Opens.map f.base) (S := Y.ringCatSheaf) (R := X.ringCatSheaf)
      f.toRingCatSheafHom) := inferInstance
  exact asIso (SheafOfModules.pullbackObjUnitToUnit
    (F := Opens.map f.base) (S := Y.ringCatSheaf) (R := X.ringCatSheaf)
    f.toRingCatSheafHom)

end Ladic
