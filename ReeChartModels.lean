/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import ReeCriticalDiscPullback
import ReeOriginProductPullback

/-! The original Ree product cover is the same affine polynomial cover for
both chart types. The supplied residue algebras are over the exact chart
coordinate required by the smooth-chart specialization interface. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

abbrev CriticalResidue (k : Type) [Field k] :=
  PrimeASAlgebra 3 (X^2 : k[X]) × PrimeASAlgebra 3 (X^2 : k[X])

abbrev OriginResidue (k : Type) [Field k] :=
  PrimeASAlgebra 3 (X : k[X]) ⊗[k[X]] QuadraticKummerAlgebra (X : k[X])

variable {L k : Type} [Field L] [CharP L 3] [Field k]
variable (v : Valuation L NNReal) (constants : k →+* L)
local notation "G" => unitGaussCompletion v
local notation "φ" => polynomialUnitGaussEmbedding v

private def residue_cubic (p : k[X]) :
    constantPullback v constants (PrimeASAlgebra 3 p) ≃ₐ[G] PrimeASAlgebra 3 (φ (p.map constants)) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  exact primeASBaseChangeEquiv 3 p

private def residue_quadratic (p : k[X]) :
    constantPullback v constants (QuadraticKummerAlgebra p) ≃ₐ[G]
      QuadraticKummerAlgebra (φ (p.map constants)) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  exact quadraticKummerBaseChangeEquiv p

private def critical_constantModel :
    constantPullback v constants (CriticalResidue k) ≃ₐ[G]
      PrimeASAlgebra 3 (φ (X^2)) × PrimeASAlgebra 3 (φ (X^2)) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  have hp : φ ((X^2 : k[X]).map constants) = φ (X^2) := by
    rw [Polynomial.map_pow, Polynomial.map_X]
  let cubicType (p : G) := constantPullback v constants (PrimeASAlgebra 3 (X^2 : k[X])) ≃ₐ[G]
    PrimeASAlgebra 3 p
  let cubic := Eq.mp (congrArg cubicType hp) (residue_cubic v constants (X^2))
  exact (Algebra.TensorProduct.prodRight k[X] G _ _ _).trans (cubic.prodCongr cubic)

private def origin_constantModel :
    constantPullback v constants (OriginResidue k) ≃ₐ[G]
      PrimeASAlgebra 3 (φ X) ⊗[G] QuadraticKummerAlgebra (φ X) := by
  letI : Algebra k[X] G := ((φ).comp (Polynomial.mapRingHom constants)).toAlgebra
  let A := PrimeASAlgebra 3 (X : k[X])
  let B := QuadraticKummerAlgebra (X : k[X])
  have hp : φ ((X : k[X]).map constants) = φ X := by rw [Polynomial.map_X]
  let cubicType (p : G) := constantPullback v constants A ≃ₐ[G] PrimeASAlgebra 3 p
  let quadType (p : G) := constantPullback v constants B ≃ₐ[G] QuadraticKummerAlgebra p
  let cubic := Eq.mp (congrArg cubicType hp) (residue_cubic v constants X)
  let quad := Eq.mp (congrArg quadType hp) (residue_quadratic v constants X)
  let changeBase := (Algebra.TensorProduct.assoc k[X] k[X] G G A B).symm.trans
    (Algebra.TensorProduct.cancelBaseChange k[X] G G (G ⊗[k[X]] A) B).symm
  exact changeBase.trans (Algebra.TensorProduct.congr cubic quad)

/-- Every original exact critical label has the constant model used by
specialization after embedding the original common Laurent tower. -/
theorem originalCritical_hasConstantModel [IsAlgClosed L]
    {n : ℕ} (hn : 1 ≤ n) (η : (FiniteConstants n)ˣ) (i : FiniteConstants n)
    (tower : Extension n →+* L)
    (hs : 1 < v (tower (originalClusterS n)))
    (hc : v (tower (originalExactCriticalCenter hn η i : Extension n)) = 1) :
    let s := tower (originalClusterS n)
    let c := tower (originalExactCriticalCenter hn η i : Extension n)
    ∃ b : Lˣ, s ^ (3 * h n + 2) * c ^ (m n - 2) * (b : L)^2 = -1 ∧
      HasConstantModel v constants c b (OriginalLocalFourierProductAlgebra n s) (CriticalResidue k) := by
  obtain ⟨b, hb, ⟨e⟩⟩ := originalCommonCriticalPureGaussianPullback v hn η i tower hs hc
  exact ⟨b, hb, ⟨e.trans (critical_constantModel v constants).symm⟩⟩

/-- The origin uses the same polynomial input line as the critical pairs and
has the constant residue model with Z²=W and Y³−Y=W. -/
theorem originalOrigin_hasConstantModel (n : ℕ) (s : L) (hs : s ≠ 0) (hv : 1 < v s) :
    HasConstantModel v constants 0 (Units.mk0 ((s ^ a n)⁻¹) (inv_ne_zero (pow_ne_zero _ hs)))
      (OriginalLocalFourierProductAlgebra n s) (OriginResidue k) := by
  have hcoord : coordinate v 0 (Units.mk0 ((s ^ a n)⁻¹) (inv_ne_zero (pow_ne_zero _ hs))) =
      originProductDiscMap v n s := by
    apply RingHom.ext
    intro f
    change φ (f.comp (C 0 + C ((s ^ a n)⁻¹) * X)) = φ (f.comp (C ((s ^ a n)⁻¹) * X))
    rw [map_zero, zero_add]
  let compares (map : L[X] →+* G) : Prop :=
    letI : Algebra L[X] G := map.toAlgebra
    Nonempty (G ⊗[L[X]] OriginalLocalFourierProductAlgebra n s ≃ₐ[G]
      constantPullback v constants (OriginResidue k))
  have hcompare : compares (originProductDiscMap v n s) :=
    ⟨(originalOriginProductDiscEquiv v n s hs hv).trans (origin_constantModel v constants).symm⟩
  exact Eq.mp (congrArg compares hcoord.symm) hcompare

end Ree.LaurentTower
