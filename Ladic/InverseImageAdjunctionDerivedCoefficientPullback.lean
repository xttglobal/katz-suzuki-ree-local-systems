/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.DerivedAdjunctionSectionsUnitCoherence
import Ladic.ContinuousIntegerDirectImageAdjunctionSource
import Ladic.InverseImageTerminalDerivedSections
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! Geometric abelian-sheaf pullback compared with derived direct image
by the adjunction unit and its terminal-section comparison. This uses the
integer comparison already proved for the geometric inverse image; no
module-unit Ext transport is constructed. -/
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
  {T : C} {T' : D} (hT : IsTerminal T) (hGT : IsTerminal (G.obj T))
  (hT' : IsTerminal T')
  {L : Sheaf J Ab.{max u v} ⥤ Sheaf K Ab.{max u v}}
  (adj : L ⊣ G.sheafPushforwardContinuous Ab.{max u v} J K)
  [L.Additive]

private theorem inverseImageAdjunctionTerminal_represented :
    (constantIntCoyonedaSectionsIso J hT).hom ≫
        adjunctionUnitSectionsMap L
          (G.sheafPushforwardContinuous Ab.{max u v} J K) adj
          ((sheafSections J Ab.{max u v}).obj (op T))
          ((sheafSections K Ab.{max u v}).obj (op T'))
          (continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT') =
      exactFunctorCoyonedaTransport L
          (inverseImageConstantIntegerIso G hT hGT adj).inv ≫
        Functor.whiskerLeft L (constantIntCoyonedaSectionsIso K hT').hom := by
  ext F a
  let P := G.sheafPushforwardContinuous Ab.{max u v} J K
  let i := inverseImageConstantIntegerIso G hT hGT adj
  let ζ := continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT'
  have hi : adj.unit.app (constantIntegerSheaf (J := J)) ≫ P.map i.hom =
      continuousIntegerDirectImageSource G :=
    continuousIntegerDirectImageSource_adjunction G hT hGT adj
  have hs : continuousIntegerDirectImageSource G ≫
      P.map (i.inv ≫ L.map a) = a ≫ adj.unit.app F := by
    rw [← hi, P.map_comp]
    simp only [Category.assoc, ← P.map_comp, i.hom_inv_id_assoc]
    exact (adj.unit.naturality a).symm
  have ht := continuousIntegerDirectImageSource_terminal_transport (J := J) (K := K) G hT hGT hT'
    (L.obj F) (i.inv ≫ L.map a)
  rw [hs] at ht
  have hh := congrArg (ζ.hom.app (L.obj F)) ht
  change ζ.hom.app (L.obj F)
      ((constantIntCoyonedaSectionsIso J hT).hom.app (P.obj (L.obj F))
        (a ≫ adj.unit.app F)) =
    ζ.hom.app (L.obj F) (ζ.inv.app (L.obj F)
      ((constantIntCoyonedaSectionsIso K hT').hom.app (L.obj F)
        (i.inv ≫ L.map a))) at hh
  rw [constantIntCoyonedaSectionsIso_apply, constantIntCoyonedaSectionsIso_apply] at hh
  have hc := ConcreteCategory.congr_hom (ζ.inv_hom_id_app (L.obj F))
    ((i.inv ≫ L.map a).hom.app (op T') (constantIntegerSheafOne (op T')))
  exact hh.trans hc

variable [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasInjectiveResolutions (Sheaf K Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf K Ab.{max u v})]
  [L.PreservesHomology] [L.PreservesInjectiveObjects]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [(G.sheafPushforwardContinuous Ab.{max u v} J K).Additive]
  [(G.sheafPushforwardContinuous Ab.{max u v} J K).PreservesHomology]
  [(G.sheafPushforwardContinuous Ab.{max u v} J K).PreservesInjectiveObjects]

/-- The inverse-image Ext pullback has the derived adjunction-unit
coordinate, with the same independently chosen target terminal object. -/
theorem inverseImageAdjunctionDerivedPullback
    (F : Sheaf J Ab.{max u v}) (n : ℕ) (x : F.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv K hT' (L.obj F) n
        (exactFunctorSourceExtTransport L
          (inverseImageConstantIntegerIso G hT hGT adj).inv F n x) =
      ((((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map
          (adj.unit.app F) ≫
        (exactPrecompRightDerivedIso
          (G.sheafPushforwardContinuous Ab.{max u v} J K)
          ((sheafSections J Ab.{max u v}).obj (op T)) n).hom.app (L.obj F) ≫
        ((continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT').hom.rightDerived n).app
          (L.obj F))
        (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) := by
  let P := G.sheafPushforwardContinuous Ab.{max u v} J K
  let S := (sheafSections J Ab.{max u v}).obj (op T)
  let R := (sheafSections K Ab.{max u v}).obj (op T')
  let ζ : P ⋙ S ≅ R :=
    continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT'
  let μ := adjunctionUnitSectionsMap L P adj S R ζ
  have hp := representedExtRightDerived_sourceExactFunctor L
    (inverseImageConstantIntegerIso G hT hGT adj).inv S R
    (constantIntCoyonedaSectionsIso J hT)
    (constantIntCoyonedaSectionsIso K hT') μ
    (inverseImageAdjunctionTerminal_represented G hT hGT hT' adj) n F x
  have hu := adjunctionUnitSectionsMap_derived L P adj S R ζ n F
  exact hp.trans (ConcreteCategory.congr_hom hu _)

/-- After the coefficient map, the same pullback is the derived map of
its adjunction mate. This is a geometric comparison. -/
theorem inverseImageAdjunctionDerivedCoefficientPullback
    (F : Sheaf J Ab.{max u v}) (A : Sheaf K Ab.{max u v})
    (c : L.obj F ⟶ A) (n : ℕ) (x : F.H n) :
    sheafCohomologyRightDerivedSectionsAddEquiv K hT' A n
      (Sheaf.H.map c n (exactFunctorSourceExtTransport L
        (inverseImageConstantIntegerIso G hT hGT adj).inv F n x)) =
      ((((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map
          (adj.unit.app F ≫
            (G.sheafPushforwardContinuous Ab.{max u v} J K).map c) ≫
        (exactPrecompRightDerivedIso
          (G.sheafPushforwardContinuous Ab.{max u v} J K)
          ((sheafSections J Ab.{max u v}).obj (op T)) n).hom.app A ≫
        ((continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT').hom.rightDerived n).app A)
        (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) := by
  let P := G.sheafPushforwardContinuous Ab.{max u v} J K
  let S := (sheafSections J Ab.{max u v}).obj (op T)
  let R := (sheafSections K Ab.{max u v}).obj (op T')
  let ζ : P ⋙ S ≅ R :=
    continuousPushforwardTerminalSectionsIso (J := J) (K := K) G hGT hT'
  rw [sheafCohomologyRightDerivedSectionsAddEquiv_naturality,
    inverseImageAdjunctionDerivedPullback G hT hGT hT' adj]
  have hz : ((P ⋙ S).rightDerived n).map c ≫
      (ζ.hom.rightDerived n).app A =
      (ζ.hom.rightDerived n).app (L.obj F) ≫ (R.rightDerived n).map c :=
    (ζ.hom.rightDerived n).naturality c
  have hp : (S.rightDerived n).map (P.map c) ≫
      (exactPrecompRightDerivedIso P S n).hom.app A =
      (exactPrecompRightDerivedIso P S n).hom.app (L.obj F) ≫
        ((P ⋙ S).rightDerived n).map c :=
    (exactPrecompRightDerivedIso P S n).hom.naturality c
  have h : (S.rightDerived n).map (adj.unit.app F) ≫
      (exactPrecompRightDerivedIso P S n).hom.app (L.obj F) ≫
      (ζ.hom.rightDerived n).app (L.obj F) ≫ (R.rightDerived n).map c =
    (S.rightDerived n).map (adj.unit.app F ≫ P.map c) ≫
      (exactPrecompRightDerivedIso P S n).hom.app A ≫
      (ζ.hom.rightDerived n).app A := by
    calc
      _ = (S.rightDerived n).map (adj.unit.app F) ≫
          (exactPrecompRightDerivedIso P S n).hom.app (L.obj F) ≫
          (((P ⋙ S).rightDerived n).map c ≫ (ζ.hom.rightDerived n).app A) := by
        simpa only [Category.assoc] using congrArg
          (fun z => (S.rightDerived n).map (adj.unit.app F) ≫
            (exactPrecompRightDerivedIso P S n).hom.app (L.obj F) ≫ z) hz.symm
      _ = (S.rightDerived n).map (adj.unit.app F) ≫
          ((S.rightDerived n).map (P.map c) ≫
            (exactPrecompRightDerivedIso P S n).hom.app A) ≫
          (ζ.hom.rightDerived n).app A := by
        simpa only [Category.assoc] using congrArg
          (fun z => (S.rightDerived n).map (adj.unit.app F) ≫ z ≫
            (ζ.hom.rightDerived n).app A) hp.symm
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun z => z ≫ (exactPrecompRightDerivedIso P S n).hom.app A ≫
            (ζ.hom.rightDerived n).app A)
          ((S.rightDerived n).map_comp (adj.unit.app F) (P.map c)).symm
  exact ConcreteCategory.congr_hom h _

end Ladic
