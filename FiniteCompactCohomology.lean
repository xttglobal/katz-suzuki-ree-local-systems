/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactSections
import Ladic.CoefficientOpenInjectives
import Ladic.InjectiveResolutionMap

/-! The decomposition of right-derived global sections on a finite
coproduct. Evaluation of a cohomology class at a component uses precisely
the geometric pullback to that component. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {I : Type} [Fintype I] (P : I → Scheme)

def componentDerivedIso {X Y : Scheme} (j : X ⟶ Y) [IsOpenImmersion j] (n : ℕ) :
    (largeCoefficientSections E (ProEt.mk j)).rightDerived n ≅
      largeCoefficientPullback E j ⋙ largeCoefficientGlobalCohomology E X n := by
  let sc := (componentSectionsIso E j).symm ≪≫ Functor.isoWhiskerRight
    (largeCoefficientOpenRestrictionIsoPullback E j) (largeCoefficientGlobalSections E X)
  exact rightDerivedNatIso _ sc n ≪≫ (exactPrecompRightDerivedIso _ _ n).symm

local notation "sect" => fun i => largeCoefficientSections E (ProEt.mk (Sigma.ι P i))
local notation "res" => fun i => largeCoefficientPullback E (Sigma.ι P i)
local notation "MSh" => SheafOfModules.{1} (largeCoefficientRing (∐ P) E)
local notation "G" => largeCoefficientGlobalCohomology E

def componentCohomologyMap (n : ℕ) (i : I) : G (∐ P) n ⟶ res i ⋙ G (P i) n :=
  (rightDerivedNatIso _ (globalSectionsDisjointIso E P) n).hom ≫
    (projection sect i).rightDerived n ≫ (componentDerivedIso E (Sigma.ι P i) n).hom

def cohomologyCoordinates (n : ℕ) (M : MSh) :
    (G (∐ P) n).obj M ≃ₗ[E] (∀ i, (G (P i) n).obj ((res i).obj M)) :=
  ((rightDerivedNatIso _ (globalSectionsDisjointIso E P) n).app M).toLinearEquiv.trans
    ((derivedProduct sect n M).trans (LinearEquiv.piCongrRight (fun i =>
      ((componentDerivedIso E (Sigma.ι P i) n).app M).toLinearEquiv)))

theorem cohomologyCoordinates_apply (n : ℕ) (M : MSh) (x) (i : I) :
    cohomologyCoordinates E P n M x i = (componentCohomologyMap E P n i).app M x := rfl

theorem cohomologyCoordinates_naturality (n : ℕ) {M N : MSh} (f : M ⟶ N) (x) (i : I) :
    cohomologyCoordinates E P n N ((G (∐ P) n).map f x) i =
      (G (P i) n).map ((res i).map f) (cohomologyCoordinates E P n M x i) :=
  ConcreteCategory.congr_hom ((componentCohomologyMap E P n i).naturality f) x

end Katz.FiniteCompact
