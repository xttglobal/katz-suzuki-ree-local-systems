/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.NormalizationExtendSuzuki
import Suzuki.QuadraticWittDomain
import Suzuki.ASOddPolynomial

/-! # The outer geometric Suzuki algebra is a domain

`OuterGeometricAlgebra n Ω = Ω[X] ⊗[M[X]] WittAlgebra f` with
`f = actualDescendedParameterPhase n t = Q n (t⁻¹ X^{e n}) + (0, X)`. By Witt base change it is
`WittAlgebra (f.map (M[X] → Ω[X]))`, which embeds into the generic Witt algebra over `Ω(X)`.
The first Artin–Schreier level `Y² + Y = t⁻¹ X^{e n}` is irreducible over `Ω(X)` (odd degree,
`rational_odd_degree_AS_irreducible`), so the generic length-two Witt algebra is a field
(`wittAlgebra_isDomain`). The same argument is used in `Suzuki/QuadraticWittDomain.lean` and
`Ladic/OriginalSuzukiAiryIntrinsicNormalization.lean`.

Holds for every field `Ω` with an `OuterChartField n`-algebra structure (no algebraic closure needed).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Suzuki Ladic Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000

/-- **General form.** For any characteristic-two field map `φ : K → L`, `n` and `t : Kˣ`, the
scalar extension `L[X] ⊗[K[X]] WittAlgebra (actualDescendedParameterPhase n t)` is a domain. -/
theorem descendedPhase_scalar_isDomain {K L : Type} [Field K] [CharP K 2] [Field L] [CharP L 2]
    (φ : K →+* L) (n : ℕ) (t : Kˣ) :
    letI : Algebra K[X] L[X] := (Polynomial.mapRingHom φ).toAlgebra
    IsDomain (L[X] ⊗[K[X]] WittAlgebra (actualDescendedParameterPhase n t)) := by
  letI : Algebra K[X] L[X] := (Polynomial.mapRingHom φ).toAlgebra
  let f := actualDescendedParameterPhase n t
  have hne : φ (↑t⁻¹ : K) ≠ 0 := (map_ne_zero φ).mpr (Units.ne_zero _)
  have hodd : Odd ((C (φ (↑t⁻¹ : K)) * X ^ e n : L[X]).natDegree) := by
    rw [natDegree_C_mul_X_pow _ _ hne]
    exact e_odd n
  have hcoeff : (W₂.map (algebraMap L[X] (RatFunc L)) (W₂.map (algebraMap K[X] L[X]) f)).coeff 0 =
      algebraMap L[X] (RatFunc L) (C (φ (↑t⁻¹ : K)) * X ^ e n) := by
    simp [f, actualDescendedParameterPhase, Q, W₂.map, W₂.add_coeff_zero,
      RingHom.algebraMap_toAlgebra]
  have hirr : Irreducible (asPolynomial
      ((W₂.map (algebraMap L[X] (RatFunc L)) (W₂.map (algebraMap K[X] L[X]) f)).coeff 0)) := by
    rw [hcoeff]
    exact rational_odd_degree_AS_irreducible _ hodd
  letI : IsDomain (WittAlgebra
      (W₂.map (algebraMap L[X] (RatFunc L)) (W₂.map (algebraMap K[X] L[X]) f))) :=
    wittAlgebra_isDomain _ hirr
  letI : IsDomain (WittAlgebra (W₂.map (algebraMap K[X] L[X]) f)) :=
    wittAlgebra_isDomain_of_baseChange (B := RatFunc L) _
      (IsFractionRing.injective L[X] (RatFunc L))
  exact (wittBaseChangeEquiv (B := L[X]) f).injective.isDomain
    (wittBaseChangeEquiv (B := L[X]) f).toRingHom

/-- **`X_Ω` is integral**: `OuterGeometricAlgebra n Ω` is a domain for every field `Ω` over the
common chart field. -/
instance outerGeometricAlgebra_isDomain (n : ℕ) {Ω : Type} [Field Ω]
    [Algebra (OuterChartField n) Ω] : IsDomain (OuterGeometricAlgebra n Ω) := by
  letI : CharP Ω 2 := charP_of_injective_algebraMap (algebraMap (OuterChartField n) Ω).injective 2
  exact descendedPhase_scalar_isDomain (algebraMap (OuterChartField n) Ω) n
    (secondParameterUnit n ^ D n)

end Katz.ComponentModel

#print axioms Katz.ComponentModel.outerGeometricAlgebra_isDomain
