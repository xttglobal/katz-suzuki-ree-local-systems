/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InverseImageConstantIntegerSections
public import Ladic.SheafCohomologyRightDerivedSections

/-! The integer direct-image source sends the constant section one to
one on every site object. It intertwines the constant-integer Hom
representation with terminal evaluation. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]
  (G : C ⥤ D) [G.IsContinuous J K]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem continuousIntegerDirectImageSections_naturality
    {U V : Cᵒᵖ} (f : U ⟶ V) :
    ((G.sheafPushforwardContinuous Ab.{max u v} J K).obj
      (constantIntegerSheaf (J := K))).obj.map f
        (constantIntegerSheafOne (op (G.obj U.unop))) =
      constantIntegerSheafOne (op (G.obj V.unop)) := by
  change (constantIntegerSheaf (J := K)).obj.map (G.map f.unop).op
    (constantIntegerSheafOne (op (G.obj U.unop))) =
      constantIntegerSheafOne (op (G.obj V.unop))
  exact constantIntegerSheafOne_naturality (G.map f.unop).op

def continuousIntegerDirectImageSource :
    constantIntegerSheaf (J := J) ⟶
      (G.sheafPushforwardContinuous Ab.{max u v} J K).obj
        (constantIntegerSheaf (J := K)) :=
  integerSheafHomOfSections _
    (fun U => constantIntegerSheafOne (op (G.obj U.unop)))
    (continuousIntegerDirectImageSections_naturality (J := J) (K := K) G)

theorem continuousIntegerDirectImageSource_one (U : Cᵒᵖ) :
    (continuousIntegerDirectImageSource (J := J) (K := K) G).hom.app U
        (constantIntegerSheafOne U) =
      constantIntegerSheafOne (op (G.obj U.unop)) :=
  integerSheafHomOfSections_apply _ _
    (continuousIntegerDirectImageSections_naturality (J := J) (K := K) G) U

private theorem constantIntCoyonedaSectionsIso_apply
    {T : C} (hT : IsTerminal T) (M : Sheaf J Ab.{max u v})
    (f : constantIntegerSheaf (J := J) ⟶ M) :
    (constantIntCoyonedaSectionsIso J hT).hom.app M f =
      f.hom.app (op T) (constantIntegerSheafOne (op T)) := by
  change ((constantSheafAdj J Ab.{max u v} hT).homEquiv _ M f)
    (ULift.up (1 : ℤ)) = _
  rw [Adjunction.homEquiv_unit, constantIntegerSheafAdj_unit hT]
  rfl

def continuousPushforwardTerminalSectionsIso
    {T : C} {T' : D} (hGT : IsTerminal (G.obj T)) (hT' : IsTerminal T') :
    G.sheafPushforwardContinuous Ab.{max u v} J K ⋙
        (sheafSections J Ab.{max u v}).obj (op T) ≅
      (sheafSections K Ab.{max u v}).obj (op T') :=
  (sheafSections K Ab.{max u v}).mapIso (hGT.uniqueUpToIso hT').op.symm

theorem continuousIntegerDirectImageSource_terminal_transport
    {T : C} {T' : D} (hT : IsTerminal T)
    (hGT : IsTerminal (G.obj T)) (hT' : IsTerminal T')
    (M : Sheaf K Ab.{max u v}) (f : constantIntegerSheaf (J := K) ⟶ M) :
    (constantIntCoyonedaSectionsIso J hT).hom.app
        ((G.sheafPushforwardContinuous Ab.{max u v} J K).obj M)
        (continuousIntegerDirectImageSource (J := J) (K := K) G ≫
          (G.sheafPushforwardContinuous Ab.{max u v} J K).map f) =
      (continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT').inv.app M
        ((constantIntCoyonedaSectionsIso K hT').hom.app M f) := by
  rw [constantIntCoyonedaSectionsIso_apply,
    constantIntCoyonedaSectionsIso_apply]
  change f.hom.app (op (G.obj T))
      ((continuousIntegerDirectImageSource (J := J) (K := K) G).hom.app (op T)
        (constantIntegerSheafOne (op T))) = _
  rw [continuousIntegerDirectImageSource_one]
  let e := hGT.uniqueUpToIso hT'
  change f.hom.app (op (G.obj T)) (constantIntegerSheafOne (op (G.obj T))) =
    M.obj.map e.hom.op (f.hom.app (op T') (constantIntegerSheafOne (op T')))
  have h := ConcreteCategory.congr_hom (f.hom.naturality e.hom.op)
    (constantIntegerSheafOne (op T'))
  change f.hom.app (op (G.obj T))
      ((constantIntegerSheaf (J := K)).obj.map e.hom.op
        (constantIntegerSheafOne (op T'))) =
    M.obj.map e.hom.op (f.hom.app (op T') (constantIntegerSheafOne (op T'))) at h
  rw [constantIntegerSheafOne_naturality] at h
  exact h

end Ladic
