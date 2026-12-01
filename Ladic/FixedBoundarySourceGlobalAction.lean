/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FixedBoundaryFunctorSectionsAction
public import Ladic.ExactClosedForwardGlobalAction
public import Ladic.CoefficientFixedBoundaryForwardTransport
public import Ladic.CoefficientSchemeIsoGlobalCohomology

/-! The same fixed-boundary canonical unit forward transport has identity
ambient derived-global action. Scheme-isomorphism exactness and the proved
ordinary source square supply the derived coherence inputs. Original
proper boundary exactness/injectivity are specialized separately. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Z : Scheme.{u}} (i : Z ⟶ X) (a : X ≅ X) (h : i ≫ a.hom = i)
  [(largeCoefficientPushforward L i).PreservesHomology]
  [(largeCoefficientPushforward L i).PreservesInjectiveObjects]

theorem fixedBoundaryCoefficientFunctorTransportIso_app_unit :
    (fixedBoundaryCoefficientFunctorTransportIso L i a.hom h).app
        (SheafOfModules.unit (largeCoefficientRing Z L)) =
      fixedBoundaryCoefficientPushforwardTransportIso L i a.hom h := rfl

theorem fixedBoundaryCoefficientUnit_global_action_eq_id (degree : ℕ) :
    (largeCoefficientGlobalCohomology L X degree).map
        (fixedBoundaryCoefficientPushforwardTransportIso L i a.hom h).inv ≫
      (largeCoefficientSchemeIsoGlobalCohomologyIso L a degree).hom.app
        ((largeCoefficientPushforward L i).obj
          (SheafOfModules.unit (largeCoefficientRing Z L))) = 𝟙 _ := by
  have hv := exactClosedForwardGlobalAction_eq_id
    (largeCoefficientPushforward L i) (largeCoefficientPushforward L a.hom)
    (largeCoefficientGlobalSections L X)
    (fixedBoundaryCoefficientFunctorTransportIso L i a.hom h).inv
    (largeCoefficientPushforwardGlobalSectionsIso L a.hom)
    (fixedBoundaryCoefficientFunctorTransportIso_inv_sections_action L i a.hom h)
    (SheafOfModules.unit (largeCoefficientRing Z L)) degree
  have hu : (fixedBoundaryCoefficientFunctorTransportIso L i a.hom h).inv.app
      (SheafOfModules.unit (largeCoefficientRing Z L)) =
        (fixedBoundaryCoefficientPushforwardTransportIso L i a.hom h).inv :=
    congrArg Iso.inv (fixedBoundaryCoefficientFunctorTransportIso_app_unit L i a h)
  rw [hu] at hv
  exact hv

end Ladic
