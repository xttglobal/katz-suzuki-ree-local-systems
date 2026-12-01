/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedArithmeticGross
import ReeArithmeticFourierContinuity
import ReeGeometricExactSequence

/-! Defining-field comparison for the normalized Fourier stalk. The finite
Gross representation, its geometric restriction and its action at the
rational Frobenius are constructed simultaneously. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : LaurentTower.Constants n)]
variable (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
variable (lisse : IsLisseOfRank (reeKatzAffineSheaf (n := n) ℓ) (D n))
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "W" => Fin (D n) → Ebar
local notation "x₀" => reeOriginalKummerPoint hn
local notation "xA" => reeOriginalFourierPoint x₀
local notation "proj" => reeAffineDefiningFieldProjection n
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap proj xA
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ proj)
local notation "degMap" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineStructureMap n) (xA ≫ proj)
local notation "Gq" => FiniteEtaleFundamentalGroup ((xA ≫ proj) ≫ reeAffineStructureMap n)
local notation "rep" => matrixRepresentation (matrixDegreeDRep (E := Ebar) n)
local notation "Route" => finiteEtaleGeometricFiber (markedPointOne n) ≅ finiteEtaleGeometricFiber x₀
local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _
local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _
local instance : TopologicalSpace Γq := fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber (xA ≫ proj))
local instance : TopologicalSpace Gq :=
  fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber ((xA ≫ proj) ≫ reeAffineStructureMap n))
local instance : TopologicalSpace (ReeMatrixGroup n) := ⊥
local instance : DiscreteTopology (ReeMatrixGroup n) := ⟨rfl⟩

theorem katzReeMarkedArithmetic (hℓ : ℓ ≠ 3) (valued : LaurentCompletionTheory)
    (cohom : ReeLocalComparisonAt hn valued ℓ) (tame : FiniteTamePowerFilling)
    (subgroup : PointedPowerCoverSubgroup) (frobInv : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity)
    (rigid : reeKatzAffineOnePunctureRigidity hn ℓ std lisse)
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
    (base : (largeCoefficientPullback T proj).obj (reeDefiningFieldFourierSheaf ℓ) ≅ reeKatzAffineSheaf ℓ)
    (χ : Γq →* Tˣ) (χcont : Continuous fun g => (χ g : T)) (χgeom : ∀ g, χ (ιG g) = 1)
    (r : Route) [IsTopologicalGroup Γq] (exactness : (ιG).range = (degMap).ker)
    (closed : IsClosedMap degMap)
    (procyclic : Dense (Subgroup.zpowers (degMap (markedArithmeticFrobenius hn r)) : Set Gq))
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (frob : FieldOf n → Γq)
    (rational : ∀ t, degMap (frob t) = degMap (markedArithmeticFrobenius hn r))
    (fourier : ∀ t (z : ℤ), normalizedTrace n φ t = (z : ℂ) →
      LinearMap.trace Ebar W (normalizedDefiningFieldAction hn ℓ std ell lisseQ χ (frob t)) = (z : Ebar))
    (ward : ∀ g : ReeMatrixGroup n, ∃ z ∈ wardValues n, LinearMap.trace Ebar W (rep g) = (z : Ebar)) :
    ∃ B : Γq →* ReeMatrixGroup n, Continuous B ∧ Function.Surjective B ∧
      (B.comp ιG).comp (reeOriginalFourierFundamentalMap x₀) =
        (reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x₀ (reeMarkedKummer_point_exists hn).choose_spec) ∧
      B (markedArithmeticFrobenius hn r) = markedArithmeticDeck hn r ∧
      Nonempty (Representation.Equiv (normalizedDefiningFieldAction hn ℓ std ell lisseQ χ) ((rep).comp B)) := by
  classical
  obtain ⟨top, haus, ringTop, embeds⟩ := coefficientClosureTopology ℓ T
  letI : TopologicalSpace Ebar := top
  letI : T2Space Ebar := haus
  letI : IsTopologicalRing Ebar := ringTop
  let A := normalizedDefiningFieldAction hn ℓ std ell lisseQ χ
  have cont := normalizedDefiningField_entries hn ℓ std ell lisseQ χ χcont embeds
  have geom := definingFieldFourier_geometricPullback hn ℓ lisse std ell lisseQ base
    (extendedWeilCharacter hn ℓ χ) (fun g => by
      change Units.map _ (χ (ιG g)) = 1
      rw [χgeom, map_one])
  let F := markedArithmeticFrobenius hn r
  have dense := definingField_frobenius_dense hn exactness F closed procyclic
  obtain ⟨normal, coset⟩ := definingField_frobenius_coset hn exactness F frob rational
  letI := normal
  obtain ⟨B, cB, surj, baseB, atF⟩ := markedArithmeticGross hn ℓ std lisse hℓ valued cohom tame
    subgroup frobInv openSurj rigid A r geom cont dense
  refine ⟨B, cB, surj, baseB, atF, ?_⟩
  apply katzReeArithmeticAffineEquivalence hn ℓ std lisse hℓ valued cohom tame subgroup frobInv
    openSurj rigid A B geom baseB φ hp F frob coset fourier ward dense
  intro u
  refine closed_finite_matrix_equalizer (K := Ebar) id Function.injective_id A B
    (fun h => u.conj (rep h)) (fun g i c => LinearMap.toMatrixAlgEquiv' (A g) i c) ?_ cont ?_
  · intro g i c
    rw [LinearMap.toMatrixAlgEquiv'_apply, Pi.basisFun_apply]
    rfl
  · intro h
    have eq : {g : Γq | B g = h} = B ⁻¹' {h} := by ext; simp
    rw [eq]
    exact isClosed_singleton.preimage cB

end Ree.RationalEquationField
