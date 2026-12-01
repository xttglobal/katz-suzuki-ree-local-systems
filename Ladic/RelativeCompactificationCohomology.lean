/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientHigherDirectImageCore
public import Ladic.CoefficientOpenExtension
public import Ladic.ProperCompactification

@[expose] public section

/-! Relative coefficient cohomology for a specified proper compactification.

This constructs j! followed by R^n p* in the category of continuous coefficient
module sheaves.
-/
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
variable {X S : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ S)
  (c : ProetaleCompactification f)

noncomputable def relativeCompactificationCohomologyFunctor (n : ℕ) :
    SheafOfModules.{u+1} (largeCoefficientRing X K) ⥤
      SheafOfModules.{u+1} (largeCoefficientRing S K) :=
  largeCoefficientOpenExtension K c.inclusion ⋙
    largeCoefficientHigherDirectImage K c.structureMap n

instance relativeCompactificationCohomologyFunctor_additive (n : ℕ) :
    (relativeCompactificationCohomologyFunctor K f c n).Additive := by
  unfold relativeCompactificationCohomologyFunctor
  infer_instance

noncomputable def relativeCompactificationCohomologyZeroIso :
    relativeCompactificationCohomologyFunctor K f c 0 ≅
      largeCoefficientOpenExtension K c.inclusion ⋙ largeCoefficientPushforward K c.structureMap :=
  Functor.isoWhiskerLeft _ (largeCoefficientHigherDirectImageZeroIso K c.structureMap)

noncomputable def relativeCompactificationCohomologyResolutionIso
    (M : SheafOfModules.{u+1} (largeCoefficientRing X K))
    (I : InjectiveResolution ((largeCoefficientOpenExtension K c.inclusion).obj M)) (n : ℕ) :
    (relativeCompactificationCohomologyFunctor K f c n).obj M ≅
      (HomologicalComplex.homologyFunctor _ (ComplexShape.up ℕ) n).obj
        (((largeCoefficientPushforward K c.structureMap).mapHomologicalComplex _).obj I.cocomplex) :=
  largeCoefficientHigherDirectImageResolutionIso K c.structureMap I n

end Ladic
