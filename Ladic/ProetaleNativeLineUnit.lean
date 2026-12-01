/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleNativeLineSource
public import Ladic.ProetaleZariskiModuleCounit
public import Ladic.SchemeModuleProetaleRealization

/-! The adjunction unit is invertible on every geometric rank-one line.
The proof uses the given singleton local bases and the verified
slice-unit comparison, with no supplied comparison isomorphism. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

section Adjunction
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  {F : C ⥤ D} {G : D ⥤ C} {H : D ⥤ E} {K : E ⥤ D}

theorem realizationAdjunction_compUnit_isIso (a : F ⊣ G) (b : H ⊣ K) (M : C)
    [IsIso (a.unit.app M)] [IsIso (b.unit.app (F.obj M))] :
    IsIso ((a.comp b).unit.app M) := by
  rw [Adjunction.comp_unit_app]
  infer_instance
end Adjunction

variable (X : Scheme.{u}) (M : X.Modules) (q : M.LocalGeneratorsData.{u})
  (hq : q.IsLocallyFreeData) (hI : ∀ i, (q.generators i).I = PUnit.{u+1})

local instance : IsIso (proetaleZariskiRingMap X) :=
  inferInstanceAs (IsIso (𝟙 _))

include q hq hI

/-- The ringed-site unit is an isomorphism on the lifted line, as
checked on its singleton-basis covering family. -/
theorem proetaleZariskiUnit_nativeLine_isIso :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction
      (F := opensToProetale X) (proetaleZariskiRingMap X)).unit.app
        ((proetaleZariskiCoefficientEquivalence X).functor.obj
          (moduleSheafULift.{u,u,u+1} M))) := by
  let A := (proetaleZariskiCoefficientEquivalence X).functor.obj
    (moduleSheafULift.{u,u,u+1} M)
  apply module_isIso_of_coversTop q.coversTop
  intro i
  let φ := coefficientOver (proetaleZariskiRingMap X) (q.X i)
  let B := SheafOfModules.pullbackPushforwardAdjunction φ
  let e := proetaleNativeLineSourceIso X M q hq hI i
  haveI := moduleAdjunctionUnit_line_isIso φ
  haveI : IsIso (B.unit.app (A.over (q.X i))) :=
    IsIso.of_isIso_fac_right (B.unit.naturality e.hom).symm
  exact moduleAdjunctionUnit_over_isIso (proetaleZariskiRingMap X) (q.X i) A

/-- The native-coefficient adjunction unit is invertible on every line
carrying singleton local generators. -/
theorem proetaleNativeLineUnit_isIso :
    IsIso ((proetaleNativeModuleAdjunction X).unit.app
      (moduleSheafULift.{u,u,u+1} M)) := by
  let e := proetaleZariskiCoefficientEquivalence X
  let A := moduleSheafULift.{u,u,u+1} M
  let B := SheafOfModules.pullbackPushforwardAdjunction
    (F := opensToProetale X) (proetaleZariskiRingMap X)
  letI : IsIso (e.toAdjunction.unit.app A) := by
    change IsIso (e.unitIso.hom.app A)
    infer_instance
  letI : IsIso (B.unit.app (e.functor.obj A)) :=
    proetaleZariskiUnit_nativeLine_isIso X M q hq hI
  exact realizationAdjunction_compUnit_isIso e.toAdjunction B A

/-- Restriction of pro-etale realization recovers the original line,
with only the harmless section-universe lift retained. -/
def proetaleNativeLineUnitIso :
    moduleSheafULift.{u,u,u+1} M ≅
      (proetaleZariskiNativeModuleRestriction X).obj
        ((schemeModuleProetaleRealization X).obj M) :=
  letI := proetaleNativeLineUnit_isIso X M q hq hI
  asIso ((proetaleNativeModuleAdjunction X).unit.app (moduleSheafULift.{u,u,u+1} M))

end Ladic
