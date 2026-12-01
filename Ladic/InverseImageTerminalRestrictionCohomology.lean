/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.InverseImageTerminalDerivedSections
import Ladic.DerivedSectionsExactFunctorRestrictionSquare
import Ladic.SheafCohomologyRightDerivedSectionsNaturality

/-! Ext inverse image followed by the coefficient comparison is the higher
derived section restriction. The ordinary restriction square is the only
input. -/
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
  {L R : Sheaf J Ab.{max u v} ⥤ Sheaf K Ab.{max u v}}
  (adj : L ⊣ G.sheafPushforwardContinuous Ab.{max u v} J K)
  [L.Additive] [R.Additive] [L.PreservesHomology] [R.PreservesHomology]
  [L.PreservesInjectiveObjects] [R.PreservesInjectiveObjects]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [HasInjectiveResolutions (Sheaf J Ab.{max u v})]
  [HasInjectiveResolutions (Sheaf K Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf K Ab.{max u v})]
  (Q : Sheaf J Ab.{max u v} ⥤ Ab.{max u v}) [Q.Additive]
  (θ : L ≅ R)
  (κ : R ⋙ (sheafSections K Ab.{max u v}).obj (op (G.obj T)) ≅ Q)
  (ρ : (sheafSections J Ab.{max u v}).obj (op T) ⟶ Q)

def inverseImageTerminalRestrictionCohomologyAddEquiv
    (F : Sheaf J Ab.{max u v}) (n : ℕ) :
    (R.obj F).H n ≃+ ((Q.rightDerived n).obj F) :=
  (sheafCohomologyRightDerivedSectionsAddEquiv K hGT (R.obj F) n).trans
    (((exactPrecompRightDerivedIso R
      ((sheafSections K Ab.{max u v}).obj (op (G.obj T))) n).app F).addCommGroupIsoToAddEquiv.trans
        (((rightDerivedNatIso _ κ n).app F).addCommGroupIsoToAddEquiv))

 theorem inverseImageTerminalRestrictionCohomology_square
    (hOrd : inverseImageTerminalSectionsMap G adj ≫
      Functor.whiskerRight θ.hom ((sheafSections K Ab.{max u v}).obj
        (op (G.obj T))) ≫ κ.hom = ρ)
    (F : Sheaf J Ab.{max u v}) (n : ℕ) (x : F.H n) :
    inverseImageTerminalRestrictionCohomologyAddEquiv G hGT Q κ F n
      (Sheaf.H.map (θ.hom.app F) n
        (exactFunctorSourceExtTransport L
          (inverseImageConstantIntegerIso G hT hGT adj).inv F n x)) =
    (ρ.rightDerived n).app F
      (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x) := by
  have h := derivedSectionsExactFunctor_restriction_square L R
    ((sheafSections J Ab.{max u v}).obj (op T))
    ((sheafSections K Ab.{max u v}).obj (op (G.obj T))) Q
    (inverseImageTerminalSectionsMap G adj) θ.hom κ ρ hOrd n F
  unfold inverseImageTerminalRestrictionCohomologyAddEquiv
  change ((κ.hom.rightDerived n).app F)
    ((exactPrecompRightDerivedIso R
      ((sheafSections K Ab.{max u v}).obj (op (G.obj T))) n).hom.app F
        (sheafCohomologyRightDerivedSectionsAddEquiv K hGT (R.obj F) n
          (Sheaf.H.map (θ.hom.app F) n
            (exactFunctorSourceExtTransport L
              (inverseImageConstantIntegerIso G hT hGT adj).inv F n x)))) = _
  rw [sheafCohomologyRightDerivedSectionsAddEquiv_naturality,
    inverseImageTerminalDerivedSections_pullback G hT hGT adj]
  exact ConcreteCategory.congr_hom h
    (sheafCohomologyRightDerivedSectionsAddEquiv J hT F n x)

end Ladic
