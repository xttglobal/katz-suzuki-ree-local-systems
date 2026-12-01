/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneWildStabilizerSource
import SuzukiGrossPlaneTameComponentSource
import SuzukiGrossPlaneTameOrbitSource

/-! Gross's cover interface on the explicit torus quotient of the plane.
The global inputs are a faithful action over the displayed quotient
and its Borel marking at the ordinary pole. The common geometric input
compares local inertia orbits with components of the completed fiber. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry GrossMonodromy Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
local notation "w" => wildInverseCoordinate («k» := k)
variable (n : ℕ) (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (v : Valuation Ω NNReal)
local notation "K" => FieldModel n
local notation "Q" => quotientField n
local notation "Y₀" => planeTorusCover n
local instance : Algebra F (TameCompletedField n) := tameLaurentAlgebra n

theorem markedTameOrder (a : G n →* (K ≃ₐ[Q] K)) (faithful : Function.Injective a)
    (orbits : CompleteFibreInertiaOrbits («k» := k) w⁻¹ v)
    (path : torusFiber (tamePoint («k» := k) (Ω := Ω)) ≅ torusFiber (wildPoint («k» := k) (Ω := Ω))) :
    Nat.card ((nativeGrossQuotient n w Y₀ ((planeFieldDeck n).comp a) (planeWildPoint n)
      (planeTorusRegular n hn a faithful _)).comp (torusBranchMap w⁻¹ v path)).range = e n := by
  let i : TameCompletedField n →ₐ[F] Ω := IsAlgClosed.lift
  exact (geometricComponentOrder w⁻¹ w v n Y₀ ((planeFieldDeck n).comp a) (planeWildPoint n)
    (planeTorusRegular n hn a faithful _) path (tamePointOfEmbedding n i) orbits).trans (tameComponent_card n i)

def publishedSuzukiCoverOfPlane (a : G n →* (K ≃ₐ[Q] K)) (faithful : Function.Injective a)
    (pole : PoleStabilizer n a) (orbits : CompleteFibreInertiaOrbits («k» := k) w⁻¹ v) :
    PublishedSuzukiCover n v where
  Y := planeTorusCover n
  action := (planeFieldDeck n).comp a
  p := planeWildPoint n
  regular := planeTorusRegular n hn a faithful _
  plane := planeTorusBranch n
  wild := markedWildStabilizer n hn a faithful pole (IsAlgClosed.lift : CompletedField n →ₐ[F] Ω)
  tame := markedTameOrder n hn v a faithful orbits

end Suzuki.GrossPlane
