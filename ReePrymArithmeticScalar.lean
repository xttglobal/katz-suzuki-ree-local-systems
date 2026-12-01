/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierExtensionFieldTrace
import ReePrymSingleTrace

/-! Over the degree-4M extension, a degree-m Frobenius on the untwisted
Fourier stalk acts as the explicit positive rational scalar q^(2mM).
Here M is the exponent of the finite Ree group. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "M" => Monoid.exponent (ReeMatrixGroup n)

theorem normalization_fourthMultiple (m : ℕ) :
    (((definingNormalizationUnit ℓ n : Tˣ) : T)^(m*(4*M)))⁻¹ = (q n : T)^(2*m*M) := by
  simp only [definingNormalizationUnit, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    Units.val_mk0,inv_pow,inv_inv, ← pow_mul]
  have eq : definingBeta ℓ ^ 4 = (3:T)^2 := by
    rw [show 4 = 2*2 by decide, pow_mul, definingBeta_sq]; ring
  rw [show (2*n+1)*(m*(4*M)) = 4*((2*n+1)*m*M) by ring,pow_mul,eq,← pow_mul]
  change (3:T)^(2*((2*n+1)*m*M)) = ((3^(2*n+1) : ℕ) : T)^(2*m*M)
  rw [Nat.cast_pow,Nat.cast_ofNat,← pow_mul]
  congr 1; ring

variable (hn : 1 ≤ n)
local notation "Ebar" => AlgebraicClosure T
local notation "W" => Fin (D n) → Ebar
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
local notation "Γ" => FiniteEtaleFundamentalGroup y
local notation "rep" => matrixRepresentation (matrixDegreeDRep (E := Ebar) n)
variable (ell : IsUnit (ℓ : Polynomial (FieldOf n))) (lisse : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))

theorem untwisted_closedFrobenius_scalar (std : PointedLisseFunctoriality ℓ T)
    (χ : Γ →* Tˣ) (B : Γ →* ReeMatrixGroup n)
    (matchRep : Representation.Equiv (normalizedDefiningFieldAction hn ℓ std ell lisse χ) ((rep).comp B))
    (g : Γ) (m : ℕ) (deg : χ g = definingNormalizationUnit ℓ n ^ m) :
    definingFieldFourierAction hn ℓ std ell lisse (g^(4*M)) = ((q n : Ebar)^(2*m*M)) • (1 : Module.End Ebar W) := by
  have killed : B (g^(4*M)) = 1 := by rw [map_pow,pow_mul,Monoid.pow_exponent_eq_one]
  have h := matchRep.symm.conj_apply_self (g^(4*M))
  change matchRep.symm.toLinearEquiv.conj (rep (B (g^(4*M)))) =
    algebraMap T Ebar (χ (g^(4*M)) : T) • definingFieldFourierAction hn ℓ std ell lisse (g^(4*M)) at h
  rw [killed,map_one] at h
  have ident : matchRep.symm.toLinearEquiv.conj (1 : Module.End Ebar W) = 1 :=
    matchRep.symm.toLinearEquiv.conjRingEquiv.map_one
  rw [ident] at h
  have norm : (algebraMap T Ebar (χ (g^(4*M)) : T))⁻¹ = (q n : Ebar)^(2*m*M) := by
    rw [map_pow,deg,← pow_mul,Units.val_pow_eq_pow_val,← map_inv₀,normalization_fourthMultiple,map_pow,map_natCast]
  rw [← norm]
  conv_rhs => arg 2; rw [h]
  rw [← smul_assoc,smul_eq_mul,inv_mul_cancel₀,one_smul]
  exact ((χ (g^(4*M))).isUnit.map (algebraMap T Ebar)).ne_zero

theorem untwisted_closedFrobenius_trace (std : PointedLisseFunctoriality ℓ T)
    (χ : Γ →* Tˣ) (B : Γ →* ReeMatrixGroup n)
    (matchRep : Representation.Equiv (normalizedDefiningFieldAction hn ℓ std ell lisse χ) ((rep).comp B))
    (g : Γ) (m : ℕ) (deg : χ g = definingNormalizationUnit ℓ n ^ m) :
    LinearMap.trace T _ ((definingFieldRealizedPointed hn ℓ std ell lisse).action (g^(4*M))) =
      (D n : T) * (q n : T)^(2*m*M) := by
  apply (algebraMap T Ebar).injective
  let a := definingFieldRealizedPointed hn ℓ std ell lisse
  rw [← scalarExtension_trace a.basis a.action]
  change LinearMap.trace Ebar W (definingFieldFourierAction hn ℓ std ell lisse (g^(4*M))) = _
  rw [untwisted_closedFrobenius_scalar ℓ hn ell lisse std χ B matchRep g m deg,map_smul,LinearMap.trace_one]
  simp [mul_comm]

end Ree.RationalEquationField
