/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachSiteCohomology
import GaussChartBanachOpenComparison
import Ladic.ExtInjectiveResolutionNaturality

/-! Naturality of the site comparison in all coefficient maps; this also
compares finite coefficient reduction maps and scalar multiplication. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
universe u v
variable {C D : Type u} [Category.{v} C] [Category.{v} D]
variable (J : GrothendieckTopology C) [HasSheafify J Ab.{max u v}]
  [HasInjectiveResolutions (Sheaf J Ab.{max u v})] [HasExt.{max u v} (Sheaf J Ab.{max u v})]

def sheafCohomologySectionsIso {T : C} (hT : IsTerminal T) (n : ℕ) :
    Sheaf.functorH.{max u v,max u v} J n ≅ ((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n :=
  NatIso.ofComponents (fun M => sheafCohomologyRightDerivedSectionsObjIso J hT M n) (fun {M N} f => by
    ext x
    let X := (constantSheaf J Ab.{max u v}).obj (AddCommGrpCat.of (ULift ℤ))
    let τ := rightDerivedNatIso _ (constantIntCoyonedaSectionsIso J hT) n
    change τ.hom.app N (extRightDerivedCoyonedaAddEquiv X N n (x.comp (Ext.mk₀ f) (add_zero n))) =
      (((sheafSections J Ab.{max u v}).obj (op T)).rightDerived n).map f
        (τ.hom.app M (extRightDerivedCoyonedaAddEquiv X M n x))
    rw [extRightDerivedCoyonedaAddEquiv_naturality]
    exact ConcreteCategory.congr_hom (τ.hom.naturality f) _)

variable (F : C ⥤ D) (K : GrothendieckTopology D)
  [F.IsContinuous J K] [F.IsCocontinuous J K] [RepresentablyFlat F]
  [HasSheafify K Ab.{max u v}] [HasInjectiveResolutions (Sheaf K Ab.{max u v})]
  [HasExt.{max u v} (Sheaf K Ab.{max u v})]

def siteRestrictionCohomologyIso {T : C} (hT : IsTerminal T) (hF : IsTerminal (F.obj T)) (n : ℕ) :
    F.sheafPushforwardContinuous Ab.{max u v} J K ⋙ Sheaf.functorH.{max u v,max u v} J n ≅
      Sheaf.functorH.{max u v,max u v} K n := by
  let R := F.sheafPushforwardContinuous Ab.{max u v} J K
  let Γ := (sheafSections J Ab.{max u v}).obj (op T)
  let Γ' := (sheafSections K Ab.{max u v}).obj (op (F.obj T))
  letI : R.Additive := {map_add := by intros; rfl}
  letI : R.IsLeftAdjoint := (F.sheafAdjunctionCocontinuous Ab.{max u v} J K).isLeftAdjoint
  letI : R.IsRightAdjoint := (F.sheafAdjunctionContinuous Ab.{max u v} J K).isRightAdjoint
  letI := flatSiteLan_exact F
  letI : R.PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (F.sheafAdjunctionContinuous Ab.{max u v} J K)
  let evaluation : R ⋙ Γ ≅ Γ' := NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)
  exact Functor.isoWhiskerLeft R (sheafCohomologySectionsIso J hT n) ≪≫
    exactPrecompRightDerivedIso R Γ n ≪≫ rightDerivedNatIso _ evaluation n ≪≫ (sheafCohomologySectionsIso K hF n).symm

def siteRestrictionConstantIso :
    constantSheaf K Ab.{max u v} ⋙ F.sheafPushforwardContinuous _ J K ≅ constantSheaf J Ab.{max u v} :=
  Functor.isoWhiskerLeft ((Functor.const Dᵒᵖ) : Ab.{max u v} ⥤ Dᵒᵖ ⥤ Ab.{max u v})
    (F.pushforwardContinuousSheafificationCompatibility Ab.{max u v} J K).symm

def siteConstantCohomologyIso {T : C} (hT : IsTerminal T) (hF : IsTerminal (F.obj T)) (n : ℕ) :
    constantSheaf J Ab.{max u v} ⋙ Sheaf.functorH.{max u v,max u v} J n ≅
      constantSheaf K Ab.{max u v} ⋙ Sheaf.functorH.{max u v,max u v} K n :=
  Functor.isoWhiskerRight (siteRestrictionConstantIso J F K).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (siteRestrictionCohomologyIso J F K hT hF n)

end Katz.AnalyticSite
