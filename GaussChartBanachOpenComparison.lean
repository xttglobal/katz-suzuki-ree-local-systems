/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSiteCohomology
import Ladic.OpenExtension

/-! Under a fully faithful inclusion of sites which is both continuous
and cocontinuous, restriction carries extension by zero of a constant
sheaf on a subterminal object to the analogous extension on the
smaller site. This statement does not identify the two topoi. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable (F : C ⥤ D) (J : GrothendieckTopology C) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K]
  [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]

def siteRestrictionConstant (Λ : Ab.{max u v}) :
    (F.sheafPushforwardContinuous Ab.{max u v} J K).obj ((constantSheaf K _).obj Λ) ≅
      (constantSheaf J _).obj Λ :=
  (F.pushforwardContinuousSheafificationCompatibility Ab.{max u v} J K).symm.app ((Functor.const Dᵒᵖ).obj Λ)

variable [F.Full] [F.Faithful]
theorem restrictionCocontinuous_counitIso :
    IsIso (F.sheafAdjunctionCocontinuous Ab.{max u v} J K).counit := by
  haveI (Y : Sheaf J Ab.{max u v}) : IsIso ((F.sheafAdjunctionCocontinuous Ab.{max u v} J K).counit.app Y) := by
    haveI : IsIso ((sheafToPresheaf J _).map ((F.sheafAdjunctionCocontinuous Ab.{max u v} J K).counit.app Y)) := by
      change IsIso (((F.sheafAdjunctionCocontinuous Ab.{max u v} J K).counit.app Y).hom)
      rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
      change IsIso (F.op.ranCounit.app Y.obj)
      infer_instance
    exact isIso_of_reflects_iso _ (sheafToPresheaf J _)
  exact NatIso.isIso_of_isIso_app _

variable (U : C) (hu : IsSubterminal U) (hFU : IsSubterminal (F.obj U))
  [HasSheafify (J.over U) Ab.{max u v}] [HasSheafify (K.over (F.obj U)) Ab.{max u v}]

def supportedConstants (V : C) (h : IsSubterminal V) (J' : GrothendieckTopology C)
    [HasSheafify J' Ab.{max u v}] [HasSheafify (J'.over V) Ab.{max u v}] :
    Ab.{max u v} ⥤ Sheaf J' Ab.{max u v} :=
  constantSheaf (J'.over V) Ab.{max u v} ⋙ openExtensionSheafFunctor V h J'

def supportedConstantsAdj (V : C) (h : IsSubterminal V) (J' : GrothendieckTopology C)
    [HasSheafify J' Ab.{max u v}] [HasSheafify (J'.over V) Ab.{max u v}] :
    supportedConstants V h J' ⊣ (sheafSections J' Ab.{max u v}).obj (op V) :=
  (constantSheafAdj (J'.over V) Ab.{max u v} Over.mkIdTerminal).comp (openExtensionSheafAdjunction V h J')

def siteRestrictionSupportedConstant :
    supportedConstants (F.obj U) hFU K ⋙ F.sheafPushforwardContinuous Ab.{max u v} J K ≅
      supportedConstants U hu J := by
  let R := F.sheafPushforwardContinuous Ab.{max u v} J K
  let Q := F.sheafPushforwardCocontinuous Ab.{max u v} J K
  let Γ := (sheafSections J Ab.{max u v}).obj (op U)
  let Γ' := (sheafSections K Ab.{max u v}).obj (op (F.obj U))
  let adj := F.sheafAdjunctionCocontinuous Ab.{max u v} J K
  letI := restrictionCocontinuous_counitIso F J K
  let v : Q ⋙ Γ' ≅ Γ := by
    change (Q ⋙ R) ⋙ Γ ≅ Γ
    exact Functor.isoWhiskerRight (asIso adj.counit) Γ ≪≫ Γ.leftUnitor
  exact (((supportedConstantsAdj (F.obj U) hFU K).comp adj).ofNatIsoRight v).leftAdjointUniq
    (supportedConstantsAdj U hu J)

end Katz.AnalyticSite
