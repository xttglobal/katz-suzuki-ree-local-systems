/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleUnderlyingSet
public import Ladic.ProetaleDiscreteSet

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- The underlying set of continuous ring coefficients is the continuous set sheaf. -/
noncomputable def coefficientUnderlyingSetIso :
    (sheafCompose (ProEt.topology X) (forget RingCat.{u + 1})).obj
      (coefficientRing X K) ≅ proetaleContinuousSet X K := Iso.refl _

/-- Discrete finite free coefficient modules have constant underlying set sheaves. -/
noncomputable def discreteFiniteFreeUnderlyingConstantIso [DiscreteTopology K] (r : ℕ) :
    (moduleUnderlyingSet.{u + 1, u} (coefficientRing X K)).obj (finiteFree (coefficientRing X K) r) ≅
      (constantSheaf (ProEt.topology X) (Type (u + 1))).obj (∏ᶜ fun _ : Fin r => K) := by
  haveI : PreservesFiniteLimits (constantSheaf (ProEt.topology X) (Type (u + 1))) :=
    inferInstanceAs (PreservesFiniteLimits (Functor.const X.ProEtᵒᵖ ⋙
      presheafToSheaf (ProEt.topology X) (Type (u + 1))))
  exact finiteFreeUnderlyingSetIso.{u + 1, u} (coefficientRing X K) r ≪≫
    Pi.mapIso (fun _ => coefficientUnderlyingSetIso X K ≪≫
      (proetaleDiscreteSetConstantIso X K).symm) ≪≫
    (PreservesProduct.iso (constantSheaf (ProEt.topology X) (Type (u + 1)))
      (fun _ : Fin r => K)).symm

theorem discreteFiniteFreeUnderlying_isConstant [DiscreteTopology K] (r : ℕ) :
    Sheaf.IsConstant (ProEt.topology X)
      ((moduleUnderlyingSet.{u + 1, u} (coefficientRing X K)).obj (finiteFree (coefficientRing X K) r)) :=
  Sheaf.isConstant_of_iso _ (discreteFiniteFreeUnderlyingConstantIso X K r)

end Ladic
