/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactSectionSquare
import FiniteCompactDerivedSquare
import Ladic.CoefficientOpenInjectives
import Ladic.CoefficientSchemeIsoGlobalCohomology

/-! Derived open restriction is functorial under scheme automorphisms,
including ones that permute the chosen opens. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 150000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {X V : Scheme}
local notation "G" => largeCoefficientGlobalCohomology E
local notation "S" => largeCoefficientGlobalSections E
local notation "R" => largeCoefficientOpenRestriction E
local notation "df" => largeCoefficientPushforward E

local instance openRestrictionInjectives (j : V ⟶ X) [IsOpenImmersion j] :
    (R j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (largeCoefficientOpenExtensionAdjunction E j)

def openCohomologyPullback (j : V ⟶ X) [IsOpenImmersion j] (n : ℕ) :
    G X n ⟶ R j ⋙ G V n := (openSectionPullback E j).rightDerived n ≫
      (exactPrecompRightDerivedIso (R j) (S V) n).inv

variable (a : X ≅ X) (b : V ≅ V) (i j : V ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j]
  (h : IsPullback b.hom i j a.hom)
local notation "δ" => largeCoefficientOpenRestrictionPushforwardIso E b.hom i j a.hom h

theorem openCohomology_cartesian (n : ℕ) (M : SheafOfModules.{1} (largeCoefficientRing X E)) :
    (largeCoefficientSchemeIsoGlobalCohomologyIso E a n).hom.app M ≫ (openCohomologyPullback E i n).app M =
    (openCohomologyPullback E j n).app ((df a.hom).obj M) ≫
      (G V n).map ((δ).hom.app M) ≫ (largeCoefficientSchemeIsoGlobalCohomologyIso E b n).hom.app ((R i).obj M) := by
  simp only [largeCoefficientSchemeIsoGlobalCohomologyIso,coefficientPushforwardGlobalCohomologyIso,
    openCohomologyPullback,Iso.trans_hom,NatTrans.comp_app,Category.assoc,rightDerivedNatIso,largeCoefficientGlobalCohomology]
  apply derivedRestrictionSquare (df a.hom) (df b.hom) (R i) (R j) (S X) (S V)
      (largeCoefficientPushforwardGlobalSectionsIso E a.hom) (largeCoefficientPushforwardGlobalSectionsIso E b.hom)
      (openSectionPullback E i) (openSectionPullback E j) (δ).hom
  exact openSections_cartesian E _ _ _ _ h

section Coproduct
variable {I : Type} [Fintype I] (P : I → Scheme)
local notation "sect" => fun i => largeCoefficientSections E (ProEt.mk (Sigma.ι P i))
local notation "MSh" => SheafOfModules.{1} (largeCoefficientRing (∐ P) E)

def openCoordinates (n : ℕ) (M : MSh) :
    (G (∐ P) n).obj M ≃ₗ[E] (∀ i, (G (P i) n).obj ((R (Sigma.ι P i)).obj M)) :=
  ((rightDerivedNatIso _ (globalSectionsDisjointIso E P) n).app M).toLinearEquiv.trans
    ((derivedProduct sect n M).trans (LinearEquiv.piCongrRight (fun i =>
      (((rightDerivedNatIso _ (componentSectionsIso E (Sigma.ι P i)).symm n) ≪≫
        (exactPrecompRightDerivedIso (R (Sigma.ι P i)) (S (P i)) n).symm).app M).toLinearEquiv)))

theorem openCoordinates_apply (n : ℕ) (M : MSh) (x) (i : I) :
    openCoordinates E P n M x i = (openCohomologyPullback E (Sigma.ι P i) n).app M x := by
  let j := Sigma.ι P i
  have first : (globalSectionsDisjointIso E P).hom ≫ projection sect i =
      largeCoefficientSectionsMap E (componentArrow P i) := rfl
  have proj : (globalSectionsDisjointIso E P).hom ≫ projection sect i ≫ (componentSectionsIso E j).inv =
      openSectionPullback E j := by
    rw [← Category.assoc,first]
    exact openSectionPullback_factor E j
  have h := congrArg (fun η => (η.rightDerived n).app M) proj
  simp only [NatTrans.rightDerived_comp,NatTrans.comp_app] at h
  exact ConcreteCategory.congr_hom (congrArg (fun g => g ≫ (exactPrecompRightDerivedIso (R j) (S (P i)) n).inv.app M) h) x

end Coproduct
end Katz.FiniteCompact
