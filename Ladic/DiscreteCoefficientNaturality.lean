/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DiscreteCoefficientConstant
public import Ladic.PadicCoefficientSystem

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) {K L : Type (u + 1)} [CommRing K] [CommRing L]
  [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalRing K] [IsTopologicalRing L]
  [DiscreteTopology K] [DiscreteTopology L]

/-- The canonical comparison commutes with all discrete coefficient maps. -/
theorem discreteCoefficientConstantIso_naturality (φ : K →+* L) :
    (constantSheaf (ProEt.topology X) RingCat.{u + 1}).map (RingCat.ofHom φ) ≫
        (discreteCoefficientConstantIso X L).hom =
      (discreteCoefficientConstantIso X K).hom ≫
        coefficientRingHom X φ continuous_of_discreteTopology := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (ProEt.topology X) _ _ (coefficientRing X L).property
  change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const X.ProEtᵒᵖ).map (RingCat.ofHom φ)) ≫
    (discreteCoefficientConstantIso X L).hom.hom =
      toSheafify _ _ ≫ (discreteCoefficientConstantIso X K).hom.hom ≫
        (coefficientRingHom X φ continuous_of_discreteTopology).hom
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
    discreteCoefficientConstantIso_unit, ← Category.assoc,
    discreteCoefficientConstantIso_unit]
  ext U k
  rfl

end Ladic
