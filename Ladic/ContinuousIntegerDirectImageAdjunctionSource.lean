/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousSheafIntegerDirectImage

/-! The adjunction unit and canonical integer comparison give the
integer direct-image source on every object. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]
  (G : C ⥤ D) [G.IsContinuous J K]
  {T : C} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))
  {L : Sheaf J Ab.{max u v} ⥤ Sheaf K Ab.{max u v}}
  (adj : L ⊣ G.sheafPushforwardContinuous Ab.{max u v} J K)

theorem continuousIntegerDirectImageSource_adjunction :
    adj.unit.app (constantIntegerSheaf (J := J)) ≫
        (G.sheafPushforwardContinuous Ab.{max u v} J K).map
          (inverseImageConstantIntegerIso G hT hGT adj).hom =
      continuousIntegerDirectImageSource (J := J) (K := K) G := by
  apply integerSheafHom_ext
  intro U
  change (inverseImageConstantIntegerIso G hT hGT adj).hom.hom.app
      (op (G.obj U.unop))
      ((adj.unit.app (constantIntegerSheaf (J := J))).hom.app U
        (constantIntegerSheafOne U)) =
    (continuousIntegerDirectImageSource (J := J) (K := K) G).hom.app U
      (constantIntegerSheafOne U)
  exact (inverseImageConstantInteger_unit_one G hT hGT adj U.unop).trans
    (continuousIntegerDirectImageSource_one (J := J) (K := K) G U).symm

end Ladic
