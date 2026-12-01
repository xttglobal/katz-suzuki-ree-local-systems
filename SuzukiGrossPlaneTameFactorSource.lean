/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTamePowerSource
import SuzukiGrossPlaneTameSeriesSource
import SuzukiGrossPlaneTorusSolutionSource

/-! At the tame chart the full affine cover has the Kummer field k((λ)),
with t = λ^e, as a field quotient. The linear coefficient of B(U) proves
that the evaluation map is surjective. -/
noncomputable section
namespace Suzuki.GrossPlane
open GrossMonodromy Ree.RigidityLaurent
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
local notation "P" => PowerSeries k
local notation "T" => LaurentPolynomial k
local notation "t₀" => inverseTorusUnit k
local notation "w" => wildInverseCoordinate («k» := k)
variable (n : ℕ)
abbrev TameCompletedField := PowerExtension k (e n) (e_pos n)
local notation "L" => TameCompletedField n
local notation "S" => EtaleMonicEquation.Ring (zStage n t₀)
abbrev tameTorusAlgebra : Algebra T F :=
  (LaurentPolynomial.eval₂ (algebraMap k F) w⁻¹).toAlgebra
local instance : Algebra T F := tameTorusAlgebra
abbrev tameLaurentAlgebra : Algebra F L := powerBaseAlgebra k (e n) (e_pos n)
local instance : Algebra F L := tameLaurentAlgebra n
local instance : Algebra T L := ((algebraMap F L).comp (algebraMap T F)).toAlgebra
local instance : IsScalarTower T F L := IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance : NeZero (e n : k) := ⟨suzukiKummer_nonzero k n⟩

def tameSeriesInclusion : P →+* L :=
  (powerRaw k (e n) (e_pos n)).symm.toRingHom.comp (seriesInclusion k)

private theorem tame_base_parameter : algebraMap T F (t₀ : T) = localParameter k := by
  change (LaurentPolynomial.eval₂ (algebraMap k F) w⁻¹) (LaurentPolynomial.T (-1)) = _
  rw [LaurentPolynomial.eval₂_T,zpow_neg_one,inv_inv]
  rfl

theorem tame_scalar_coordinate : algebraMap T L (t₀ : T) = tameSeriesInclusion n PowerSeries.X ^ e n := by
  change algebraMap F L (algebraMap T F (t₀ : T)) = _
  rw [tame_base_parameter]
  apply (powerRaw k (e n) (e_pos n)).injective
  rw [map_pow]
  change powerChart k (e n) (e_pos n) (localParameter k) = (localParameter k) ^ e n
  rw [localParameter_eq_single]
  exact powerChart_parameter ..

structure TameSeriesMark where
  v : P
  r : P
  z : P
  unit_v : IsUnit v
  eq_v : dicksonNumerator n (v ^ e n) = PowerSeries.X * v ^ (q n ^ 2)
  eq_r : (r ^ q n + r) ^ (q n - 1) = v ^ e n
  eq_z : z ^ q n + z = r ^ h n * (r ^ q n + r)

def tameSeriesMark : TameSeriesMark n := Classical.choice (by
  obtain ⟨v,hv,he⟩ := tameUnitSeries («k» := k) n
  obtain ⟨r,hr⟩ := liftTameR n _ (hv.pow (e n))
  obtain ⟨z,hz⟩ := liftTameZ n (r ^ h n * (r ^ q n + r))
  exact ⟨⟨v,r,z,hv,he,hr,hz⟩⟩)

private theorem map_dickson (x : P) : dicksonNumerator n (tameSeriesInclusion n x) =
    tameSeriesInclusion n (dicksonNumerator n x) := by simp [dicksonNumerator]

def tameTorusSolution (s : TameSeriesMark n) : TorusSolution (E := L) n t₀ where
  u := tameSeriesInclusion n (s.v ^ e n)
  r := tameSeriesInclusion n s.r
  z := tameSeriesInclusion n s.z
  u_eq := by
    rw [map_dickson,s.eq_v,map_mul,mul_pow,tame_scalar_coordinate,map_pow,map_pow,pow_right_comm]
  r_eq := by simpa only [map_pow,map_add] using congrArg (tameSeriesInclusion n) s.eq_r
  z_eq := by simpa only [map_pow,map_add,map_mul] using congrArg (tameSeriesInclusion n) s.eq_z

def tameFactor : F ⊗[T] S →ₐ[F] L :=
  Algebra.TensorProduct.lift (Algebra.ofId F L) (tameTorusSolution n (tameSeriesMark n)).evalZ
    (fun _ _ => Commute.all ..)

theorem tameFactor_dickson : tameFactor n (1 ⊗ₜ[T] TorusSolution.dicksonElement n t₀) =
    tameSeriesInclusion n (PowerSeries.X * (tameSeriesMark n).v ^ (q n ^ 2)) := by
  rw [tameFactor,Algebra.TensorProduct.lift_tmul,map_one,one_mul,TorusSolution.evalZ_dickson]
  exact (map_dickson n _).trans (congrArg (tameSeriesInclusion n) (tameSeriesMark n).eq_v)

private theorem tame_linear_coeff (v : P) (hv : IsUnit v) :
    (powerRaw k (e n) (e_pos n) (tameSeriesInclusion n (PowerSeries.X * v ^ (q n ^ 2)))).coeff 1 ≠ 0 := by
  change ((PowerSeries.X * v ^ (q n ^ 2) : P) : F).coeff 1 ≠ 0
  rw [PowerSeries.coeff_coe,if_neg (by decide)]
  change PowerSeries.coeff (0 + 1) (PowerSeries.X * v ^ (q n ^ 2)) ≠ 0
  rw [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply,map_pow]
  exact pow_ne_zero _ (isUnit_iff_ne_zero.mp (PowerSeries.isUnit_iff_constantCoeff.mp hv))

theorem tameFactor_onto : Function.Surjective (tameFactor n) := by
  let C := (tameFactor n).range
  have hC : C.IsAlgebraic := fun x _ => Algebra.IsAlgebraic.isAlgebraic x
  let D := hC.toIntermediateField
  let b : D := ⟨_,⟨_,tameFactor_dickson n⟩⟩
  have full : D = ⊤ := generates_of_linear_coeff k (e n) (e_pos n) D b
    (tame_linear_coeff n _ (tameSeriesMark n).unit_v)
  intro y
  change y ∈ D
  rw [full]
  trivial

end Suzuki.GrossPlane
