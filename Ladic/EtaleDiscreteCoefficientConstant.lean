/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleDiscreteCoefficientLocal

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- On the classical étale site, constant rings identify with restricted
continuous discrete coefficient rings, by their constant-section map. -/
noncomputable def etaleDiscreteConstantIso :
    etaleCoefficientRing X K ≅ (etaleRingPushforward X).obj (coefficientRing X K) := by
  haveI := etaleConstantSectionMap_locallySurjective X K
  haveI := etaleConstantSectionMap_locallyInjective X K
  haveI : IsIso ((presheafToSheaf (smallEtaleTopology X) RingCat.{u + 1}).map
      (etaleConstantSectionMap X K)) :=
    ((smallEtaleTopology X).W_iff _).mp ((smallEtaleTopology X).W_of_isLocallyBijective _)
  exact asIso ((presheafToSheaf (smallEtaleTopology X) RingCat.{u + 1}).map
    (etaleConstantSectionMap X K)) ≪≫
      (sheafificationIso ((etaleRingPushforward X).obj (coefficientRing X K))).symm

theorem etaleDiscreteConstantIso_unit :
    toSheafify (smallEtaleTopology X) ((Functor.const X.Etaleᵒᵖ).obj (RingCat.of K)) ≫
      (etaleDiscreteConstantIso X K).hom.hom = etaleConstantSectionMap X K := by
  change toSheafify _ _ ≫ sheafifyMap _ (etaleConstantSectionMap X K) ≫
    (isoSheafify _ ((etaleRingPushforward X).obj (coefficientRing X K)).property).inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
  rw [← isoSheafify_hom (smallEtaleTopology X)
    ((etaleRingPushforward X).obj (coefficientRing X K)).property,
    Iso.hom_inv_id, Category.comp_id]

end Ladic
