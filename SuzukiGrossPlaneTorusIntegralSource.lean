/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusBranchSource
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Localization.Submodule

/-! The affine chart embeds in the plane field. Its spectrum is
connected and noetherian. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
variable (n : ℕ)
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "U₀" => EtaleMonicEquation.Ring (uStage n t₀)
local notation "R₀" => EtaleMonicEquation.Ring (rStage n t₀)
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
local instance : Algebra T Q := torusGenericAlgebra n
local instance : Algebra T K := torusPlaneAlgebra n

theorem torusGeneric_injective : Function.Injective (algebraMap T Q) := by
  have hx : Transcendental k (genericUnit n : Q) := by
    change ¬IsAlgebraic k (baseCoordinate n)⁻¹
    rw [IsAlgebraic.inv_iff]
    intro ha
    exact quotient_transcendental n ((baseCoordinate_val n) ▸ ha.algHom (quotientField n).val)
  apply (injective_iff_map_eq_zero _).mpr
  intro x
  induction x using LaurentPolynomial.induction_on_mul_T with
  | mul_T p m =>
    change (LaurentPolynomial.eval₂ (algebraMap k Q) (genericUnit n)) _ = 0 → _
    rw [map_mul,LaurentPolynomial.eval₂_toLaurent,LaurentPolynomial.eval₂_T]
    intro hz
    have he := (mul_eq_zero.mp hz).resolve_right ((genericUnit n ^ (-(m:ℤ))).ne_zero)
    have hp : p = 0 := by
      by_contra hn
      exact hx ⟨p,hn,he⟩
    simp [hp]

instance planeChartFree : Module.Free T S := by
  letI : Module.Free T R₀ := Module.Free.trans («S» := U₀)
  exact Module.Free.trans («S» := R₀)

theorem evalZStage_injective : Function.Injective (evalZStage n) := by
  let j := (Algebra.TensorProduct.includeRight : S →ₐ[T] Q ⊗[T] S)
  have h : Function.Injective j := Algebra.TensorProduct.includeRight_injective (torusGeneric_injective n)
  intro a b hab
  apply h
  apply (torusGenericEquiv n).injective
  exact ((torusGenericMap_right n a).trans hab).trans (torusGenericMap_right n b).symm

instance planeChartDomain : IsDomain S := (evalZStage_injective n).isDomain (evalZStage n).toRingHom

instance planeChartConnected : ConnectedSpace (planeTorusCover n).left := by
  change ConnectedSpace (PrimeSpectrum S)
  infer_instance

instance planeChartNoetherian : IsNoetherian (planeTorusCover n).left := by
  letI : IsNoetherianRing T := IsLocalization.isNoetherianRing (Submonoid.powers (X : k[X])) T inferInstance
  letI : Module.Finite T R₀ := Module.Finite.trans U₀ _
  letI : Module.Finite T S := Module.Finite.trans R₀ _
  letI : IsNoetherianRing S := IsNoetherianRing.of_finite T S
  change IsNoetherian (Spec (.of S))
  infer_instance

end Suzuki.GrossPlane
