/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DiscreteCoefficientLocal
public import Ladic.CoefficientPullback
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Topology.Instances.ZMod

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K]

/-- Continuous discrete coefficients give the sheafification of the constant
presheaf on the pro-étale site. Bhatt–Scholze, Lemma 4.2.12. -/
noncomputable def discreteCoefficientConstantIso :
    (constantSheaf (ProEt.topology X) RingCat.{u + 1}).obj (RingCat.of K) ≅
      coefficientRing X K := by
  haveI := constantCoefficientMap_locallySurjective X K
  haveI := constantCoefficientMap_locallyInjective X K
  haveI : IsIso ((presheafToSheaf (ProEt.topology X) RingCat.{u + 1}).map
      (constantCoefficientMap X K)) :=
    ((ProEt.topology X).W_iff _).mp ((ProEt.topology X).W_of_isLocallyBijective _)
  exact asIso ((presheafToSheaf (ProEt.topology X) RingCat.{u + 1}).map
    (constantCoefficientMap X K)) ≪≫ (sheafificationIso (coefficientRing X K)).symm

/-- The comparison extends the specified map sending a coefficient to the
corresponding constant continuous section. -/
theorem discreteCoefficientConstantIso_unit :
    toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj (RingCat.of K)) ≫
      (discreteCoefficientConstantIso X K).hom.hom = constantCoefficientMap X K := by
  change toSheafify _ _ ≫ sheafifyMap _ (constantCoefficientMap X K) ≫
    (isoSheafify _ (coefficientRing X K).property).inv = _
  rw [← Category.assoc, ← toSheafify_naturality, Category.assoc]
  rw [← isoSheafify_hom (ProEt.topology X) (coefficientRing X K).property,
    Iso.hom_inv_id, Category.comp_id]

/-- Discrete coefficient rings in the universe used for derived modules are
constant ring sheaves. -/
theorem discreteCoefficient_isConstant :
    Sheaf.IsConstant (ProEt.topology X) (coefficientRing X K) :=
  Sheaf.isConstant_of_iso (ProEt.topology X) (discreteCoefficientConstantIso X K).symm

variable (R : Type u) [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] [DiscreteTopology R]

/-- Specialization to the universe-lifted coefficient interface. -/
noncomputable def largeDiscreteCoefficientConstantIso :
    (constantSheaf (ProEt.topology X) RingCat.{u + 1}).obj (RingCat.of (ULift.{u + 1} R)) ≅
      largeCoefficientRing X R :=
  discreteCoefficientConstantIso X (ULift.{u + 1} R)

/-- Finite coefficients, with the universe lift required by sheafification. -/
noncomputable def finiteCoefficientConstantIso (m : ℕ) :
    (constantSheaf (ProEt.topology X) RingCat.{u + 1}).obj (RingCat.of (ULift.{u + 1} (ZMod m))) ≅
      coefficientRing X (ULift.{u + 1} (ZMod m)) :=
  discreteCoefficientConstantIso X (ULift.{u + 1} (ZMod m))

end Ladic
