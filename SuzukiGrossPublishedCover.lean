/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneFactor
import SuzukiGrossValuedClosure
import SuzukiGrossMonodromyTame
import SuzukiGrossMonodromyRamification

/-! The published Suzuki curve, marked torsor and valuations used by
the application. The two derived coordinates of the local comparison
are obtained from the plane equation and the decomposition group. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1200000
local notation "kbar" => GeometricConstants
local notation "F" => LaurentSeries kbar

/-- The global plane model, its marked point, and the usual complete
DVR factor of its function field. Here `pole` is Matthews's divisor
of the coordinate, and `ramification` is Gross's wild index. -/
structure PublishedPlaneBranch (n : ℕ) (L : Type) [Field L] [Algebra F L] where
  K₀ : Type
  K : Type
  [baseField : Field K₀]
  [planeField : Field K]
  [globalAlgebra : Algebra K₀ K]
  [quotientCompletion : Algebra K₀ F]
  [localAlgebra : Algebra K₀ L]
  [tower : IsScalarTower K₀ F L]
  [galois : IsGalois F L]
  constants : SuzukiField n →+* K
  factor : F ⊗[K₀] K →ₐ[F] L
  onto : Function.Surjective factor
  r : K
  z : K
  equation : z ^ q n + z = r ^ h n * (r ^ q n + r)
  generates : IntermediateField.adjoin K₀ ({r, z} : Set K) = ⊤
  affine (σ : L ≃ₐ[F] L) : ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n),
    σ (factorMap factor r) = factorMap factor (constants η * r + constants a)
  valuation : Valuation L (WithZero (Multiplicative ℤ))
  pole : valuation (factorMap factor r) = WithZero.exp (q n : ℤ)
  ramification (x : F) :
    valuation (algebraMap F L x) = Valued.v x ^ (q n ^ 2 * (q n - 1))

attribute [instance] PublishedPlaneBranch.baseField PublishedPlaneBranch.planeField
  PublishedPlaneBranch.globalAlgebra PublishedPlaneBranch.quotientCompletion
  PublishedPlaneBranch.localAlgebra PublishedPlaneBranch.tower

def PublishedPlaneBranch.coordinates {n : ℕ} {L : Type} [Field L] [Algebra F L]
    [FiniteDimensional F L] (P : PublishedPlaneBranch n L) : GrossPlaneCoordinates (k := kbar) (L := L) n := by
  letI := P.galois
  letI : CharP L 2 := charP_of_injective_ringHom (algebraMap F L).injective 2
  exact grossPlaneCoordinatesOfMarkedAction n P.constants P.factor P.onto P.r P.z P.equation
    P.generates P.affine P.valuation P.pole P.ramification

/-- Gross's marked tame and wild ramification on the regular fibre. The
tame order is conjugacy invariant, so it holds for any fibre path. -/
structure PublishedSuzukiCover (n : ℕ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra F Ω]
    (v : Valuation Ω NNReal) where
  Y : FiniteEtaleOver (multiplicativeLine kbar)
  action : G n →* Aut Y
  p : (torusFiber (wildPoint (k := kbar) (Ω := Ω))).obj Y
  regular : torsorRegular (wildPoint (k := kbar) (Ω := Ω)) Y action p
  [connected : ConnectedSpace Y.left]
  [noetherian : IsNoetherian Y.left]
  plane : PublishedPlaneBranch n (completedCoverFieldFactor (wildInverseCoordinate (k := kbar)) Y p).L
  wild : GrossWildPointStabilizer (wildInverseCoordinate (k := kbar)) n Y action p
  tame (path : torusFiber (tamePoint (k := kbar) (Ω := Ω)) ≅
      torusFiber (wildPoint (k := kbar) (Ω := Ω))) :
    Nat.card ((nativeGrossQuotient n (wildInverseCoordinate (k := kbar)) Y action p regular).comp
      (torusBranchMap (wildInverseCoordinate (k := kbar))⁻¹ v path)).range = e n

attribute [instance] PublishedSuzukiCover.connected PublishedSuzukiCover.noetherian

end Suzuki.GrossMonodromy
