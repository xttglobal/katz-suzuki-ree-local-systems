/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleAdjunctionCounitLine
public import Ladic.ProetaleNativeModulePullback
public import Ladic.ProetaleZariskiModuleLimits
public import Ladic.GmTorsorZariskiLocalNonempty

/-! The Zariski/pro-etale ringed-site counit recovers the associated
structural line of every multiplicative torsor. Zariski local points and
their slice frames supply the local structural-unit calculation. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

local instance : IsIso (proetaleZariskiRingMap X) :=
  inferInstanceAs (IsIso (𝟙 _))

/-- The slice inverse image exists at the same universe as the structural
sheaves; this is the already proved presheaf-adjoint construction. -/
instance proetaleZariskiSliceModulePushforward_isRightAdjoint (U : X.Opens) :
    (SheafOfModules.pushforward.{u+1}
      (coefficientOver (proetaleZariskiRingMap X) U)).IsRightAdjoint := by
  haveI : (PresheafOfModules.pushforward.{u+1}
      (coefficientOver (proetaleZariskiRingMap X) U).hom).IsRightAdjoint :=
    modulePresheafPushforward_isRightAdjoint.{0,u,u,u+1,u} _
  infer_instance

/-- At a Zariski torsor point, the slice counit is the structural line
counit under its torsor-frame trivialization. -/
theorem proetaleZariskiCounit_associatedLine_over_isIso
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))
    (U : X.Opens) (p : P.carrier.obj.obj (op (ProEt.mk U.ι))) :
    IsIso (((SheafOfModules.pullbackPushforwardAdjunction
      (proetaleZariskiRingMap X)).counit.app
        (proetaleTorsorAssociatedLine X P)).over ((opensToProetale X).obj U)) := by
  let O := largeProetaleStructureRing X
  let Q := proetaleStructureUnitsTorsor X P
  let M := proetaleTorsorAssociatedLine X P
  let e : M.over ((opensToProetale X).obj U) ≅
      SheafOfModules.unit ((frameCoefficientRing O).over ((opensToProetale X).obj U)) :=
    (moduleFrameTrivialization O M ((opensToProetale X).obj U)
      (torsorAssociatedLineFrame.{u+1,u} O Q p)).symm
  haveI := moduleAdjunctionCounit_isIso_of_iso_line
    (coefficientOver (proetaleZariskiRingMap X) U) (M.over ((opensToProetale X).obj U)) e
  exact moduleAdjunctionCounit_over_isIso (proetaleZariskiRingMap X) U M

/-- Every structural Gm torsor is recovered by the Zariski/pro-etale module
counit, with no supplied cover, point, or local-triviality hypothesis. -/
theorem proetaleZariskiCounit_associatedLine_isIso
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    IsIso ((SheafOfModules.pullbackPushforwardAdjunction
      (proetaleZariskiRingMap X)).counit.app (proetaleTorsorAssociatedLine X P)) := by
  classical
  obtain ⟨I, U, hU, hp⟩ := gmTorsor_exists_zariski_open_sections X P
  apply module_isIso_of_coversTop (opensToProetale_coversTop X U hU)
  intro i
  exact proetaleZariskiCounit_associatedLine_over_isIso X P (U i) (hp i).some

end Ladic
