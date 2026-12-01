/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossTotalCoordinates

/-! The original integration coordinate and both relative torsor roots
on the compactification's common affine open. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s : Kˣ)
private abbrev R := LaurentPolynomial K

theorem localQuadraticTotalRingMap_projection :
    QuadProjection (localIntegrationMap (F := F) n s) (quadraticParameter (F := F) n)
      (localQ s) (localR (K := K) n) (localIntegration_quadratic (F := F) n s).symm :=
  quadGaugeFibreIso_projection (localIntegrationMap (F := F) n s) (quadraticParameter (F := F) n)
    (localQ s) (localR (K := K) n) (localIntegration_quadratic (F := F) n s).symm

theorem localCubicTotalRingMap_projection :
    (localCubicFibreIso (F := F) n s).hom.left ≫
      pullback.fst (totalY F n).hom (integrationMorphism (F := F) n s) =
      Spec.map (CommRingCat.ofHom (localCubicTotalRingMap (F := F) n s)) := by
  unfold localCubicFibreIso localCubicTotalRingMap totalY integrationMorphism
  exact cubicGaugeFibreIso_projection (localIntegrationMap (F := F) n s)
    (cubicParameter (F := F) n) (localAS n s)
    (localIntegration_cubic (F := F) n s).symm

end Ree.FourierGrossStalk
