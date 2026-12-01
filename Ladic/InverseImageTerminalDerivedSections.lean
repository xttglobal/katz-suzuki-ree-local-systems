/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RepresentedRightDerivedExactFunctorTransport
import Ladic.InverseImageConstantIntegerSections
import Ladic.SheafCohomologyRightDerivedSections

/-! The inverse-image integer comparison yields the all-degree derived
section pullback; its ordinary square is proved on 1. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian Opposite
universe u v
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [HasSheafify J Ab.{max u v}] [HasSheafify K Ab.{max u v}]
  (G : C ⥤ D) [G.IsContinuous J K]
  {T : C} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))
  {L : Sheaf J Ab.{max u v} ⥤ Sheaf K Ab.{max u v}}
  (adj : L ⊣ G.sheafPushforwardContinuous Ab.{max u v} J K)

def inverseImageTerminalSectionsMap :
    (sheafSections J Ab.{max u v}).obj (op T) ⟶
      L ⋙ (sheafSections K Ab.{max u v}).obj (op (G.obj T)) where
  app F := (adj.unit.app F).hom.app (op T)
  naturality {F H} a := by
    exact congrArg (fun q => q.hom.app (op T)) (adj.unit.naturality a)

 theorem constantIntCoyonedaSectionsIso_apply
    (F : Sheaf J Ab.{max u v}) (a : constantIntegerSheaf (J := J) ⟶ F) :
    (constantIntCoyonedaSectionsIso J hT).hom.app F a =
      a.hom.app (op T) (constantIntegerSheafOne (op T)) := by
  change ((constantSheafAdj J Ab.{max u v} hT).homEquiv _ F a)
    (ULift.up (1 : ℤ)) = _
  rw [Adjunction.homEquiv_unit, constantIntegerSheafAdj_unit hT]
  rfl

 theorem inverseImageConstantInteger_inv_one :
    (inverseImageConstantIntegerIso G hT hGT adj).inv.hom.app (op (G.obj T))
      (constantIntegerSheafOne (op (G.obj T))) =
    (adj.unit.app (constantIntegerSheaf (J := J))).hom.app (op T)
      (constantIntegerSheafOne (op T)) := by
  let e := inverseImageConstantIntegerIso G hT hGT adj
  let a := (adj.unit.app (constantIntegerSheaf (J := J))).hom.app (op T)
    (constantIntegerSheafOne (op T))
  have hi : e.inv.hom.app (op (G.obj T)) (e.hom.hom.app (op (G.obj T)) a) = a :=
    congrArg (fun q => q.hom.app (op (G.obj T)) a) e.hom_inv_id
  exact (congrArg (e.inv.hom.app (op (G.obj T)))
    (inverseImageConstantInteger_unit_one G hT hGT adj T)).symm.trans hi

variable [L.Additive]
 theorem inverseImageTerminalSections_represented_square :
    (constantIntCoyonedaSectionsIso J hT).hom ≫
      inverseImageTerminalSectionsMap G adj =
    exactFunctorCoyonedaTransport L
        (inverseImageConstantIntegerIso G hT hGT adj).inv ≫
      Functor.whiskerLeft L (constantIntCoyonedaSectionsIso K hGT).hom := by
  ext F a
  change (inverseImageTerminalSectionsMap G adj).app F
      ((constantIntCoyonedaSectionsIso J hT).hom.app F a) =
    (constantIntCoyonedaSectionsIso K hGT).hom.app (L.obj F)
      ((inverseImageConstantIntegerIso G hT hGT adj).inv ≫ L.map a)
  rw [constantIntCoyonedaSectionsIso_apply, constantIntCoyonedaSectionsIso_apply]
  change (adj.unit.app F).hom.app (op T)
      (a.hom.app (op T) (constantIntegerSheafOne (op T))) =
    (L.map a).hom.app (op (G.obj T))
      ((inverseImageConstantIntegerIso G hT hGT adj).inv.hom.app (op (G.obj T))
        (constantIntegerSheafOne (op (G.obj T))))
  rw [inverseImageConstantInteger_inv_one]
  exact ConcreteCategory.congr_hom
    (congrArg (fun q => q.hom.app (op T)) (adj.unit.naturality a))
    (constantIntegerSheafOne (op T))

variable [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasInjectiveResolutions (Sheaf K Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf K Ab.{max u v})]
  [L.PreservesHomology] [L.PreservesInjectiveObjects]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]

 theorem inverseImageTerminalDerivedSections_pullback
    (F : Sheaf J Ab.{max u v}) (n : ℕ) (x : F.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv K hGT (L.obj F) n
      (exactFunctorSourceExtTransport L
        (inverseImageConstantIntegerIso G hT hGT adj).inv F n x) =
    (((inverseImageTerminalSectionsMap G adj).rightDerived n).app F ≫
      (exactPrecompRightDerivedIso L
        ((sheafSections K Ab.{max u v}).obj (op (G.obj T))) n).inv.app F)
      (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) :=
  representedExtRightDerived_sourceExactFunctor L
    (inverseImageConstantIntegerIso G hT hGT adj).inv
    ((sheafSections J Ab.{max u v}).obj (op T))
    ((sheafSections K Ab.{max u v}).obj (op (G.obj T)))
    (constantIntCoyonedaSectionsIso J hT) (constantIntCoyonedaSectionsIso K hGT)
    (inverseImageTerminalSectionsMap G adj)
    (inverseImageTerminalSections_represented_square G hT hGT adj) n F x

end Ladic
