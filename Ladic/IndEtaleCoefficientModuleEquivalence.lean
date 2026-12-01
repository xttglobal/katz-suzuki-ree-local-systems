/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DenseModuleEquivalence
public import Ladic.IndEtaleJacobsonModuleUnit

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Coefficient-module sheaves are equivalent to their restrictions to the
dense ind-etale affine site. Both the scalar action and morphism linearity
descend, rather than being assumed in a comparison hypothesis. -/
noncomputable def indEtaleCoefficientModuleEquivalence (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K) ≌
      SheafOfModules.{u + 1} (indEtaleCoefficientRing R K) := by
  haveI : (indEtaleAlgebraSpec R).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  haveI : (indEtaleAlgebraSpec R).IsDenseSubsite
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  exact denseModuleEquivalence (indEtaleAlgebraSpec R) (indEtaleAlgebraTopology R)
    (ProEt.topology (Spec (.of R))) (coefficientRing (Spec (.of R)) K)

/-- The equivalence functor is the geometric restriction used in the
canonical affine inverse-image unit calculation. -/
noncomputable def indEtaleCoefficientModuleEquivalenceFunctorIso (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    (indEtaleCoefficientModuleEquivalence R K).functor ≅
      indEtaleCoefficientModuleRestriction R K := Iso.refl _

end Ladic
