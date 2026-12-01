/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeArithmeticCoefficientTopology
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import Mathlib.NumberTheory.Padics.ProperSpace

/-! Katz's normalizing scalar is an ℓ-adic unit. Its powers define a
continuous character of the procyclic Galois group of a finite field. -/
noncomputable section
namespace Ree.RationalEquationField
open Ladic CategoryTheory Metric
open scoped Padic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

abbrev unramifiedDegreeGroup := ProfiniteGrp.ProfiniteCompletion.completion (GrpCat.of (Multiplicative ℤ))
def degreeFrobenius : unramifiedDegreeGroup := ProfiniteGrp.ProfiniteCompletion.eta
  (GrpCat.of (Multiplicative ℤ)) (Multiplicative.ofAdd (1 : ℤ))

theorem degreeFrobenius_dense : Dense (Subgroup.zpowers degreeFrobenius : Set unramifiedDegreeGroup) := by
  apply (ProfiniteGrp.ProfiniteCompletion.denseRange (GrpCat.of (Multiplicative ℤ))).mono
  rintro _ ⟨j, rfl⟩
  apply Subgroup.mem_zpowers_iff.mpr
  let m : ℤ := @Multiplicative.toAdd ℤ j
  let a : Multiplicative ℤ := Multiplicative.ofAdd 1
  let f : Multiplicative ℤ →* unramifiedDegreeGroup :=
    (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (Multiplicative ℤ))).hom
  refine ⟨m, ?_⟩
  change (f a)^m = f j
  rw [← map_zpow]
  apply congrArg f
  exact Multiplicative.toAdd.injective (by simp [a, m])

theorem unramifiedDegree_comm (a b : unramifiedDegreeGroup) : a*b = b*a := by
  let G := GrpCat.of (Multiplicative ℤ)
  let f : Multiplicative ℤ →* unramifiedDegreeGroup := (ProfiniteGrp.ProfiniteCompletion.eta G).hom
  have dense : DenseRange f := ProfiniteGrp.ProfiniteCompletion.denseRange G
  apply dense.induction_on₂ (p := fun a b : unramifiedDegreeGroup => a*b = b*a) _ _ a b
  · exact isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
  · intro a b
    rw [← map_mul, ← map_mul, mul_comm a b]

theorem normOneWeilCharacter (K : Type) [NormedField K] [ProperSpace K] [IsUltrametricDist K]
    (u : Kˣ) (hu : ‖(u : K)‖ = 1) :
    ∃ χ : unramifiedDegreeGroup →* Kˣ, Continuous (fun g => (χ g : K)) ∧ χ degreeFrobenius = u := by
  let P := ProfiniteGrp.of (sphere (0 : K) 1)
  let a : sphere (0 : K) 1 := ⟨(u : K), by simpa [mem_sphere, dist_zero_right] using hu⟩
  let f : GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of P := GrpCat.ofHom (zpowersHom (sphere (0 : K) 1) a)
  let F := ProfiniteGrp.ProfiniteCompletion.lift f
  let χ := (unitSphereToUnits K).comp F.hom.toMonoidHom
  refine ⟨χ, (continuous_subtype_val.comp F.hom.continuous_toFun), ?_⟩
  have h := CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta f) (Multiplicative.ofAdd (1 : ℤ))
  change F degreeFrobenius = (a ^ (1 : ℤ)) at h
  rw [zpow_one] at h
  exact Units.ext (congrArg Subtype.val h)

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

/-- The geometric Frobenius trace on the character line uses the inverse
of the deck character. The coordinate equation is y³−y=a. -/
def definingCubicRoot : Tˣ := primeCoefficientCharacter 3 ℓ (Multiplicative.ofAdd (-1 : ZMod 3))

def definingBeta : T := (definingCubicRoot ℓ : T) - (definingCubicRoot ℓ : T)⁻¹

theorem definingBeta_sq : definingBeta ℓ ^ 2 = -3 := by
  let u := definingCubicRoot ℓ
  let z : T := u
  have cubeU : u^3 = 1 := by
    change (primeCoefficientCharacter 3 ℓ _)^3 = 1
    rw [← map_pow, show (Multiplicative.ofAdd (-1 : ZMod 3))^3 = 1 by decide, map_one]
  have cube : z^3 = 1 := congrArg Units.val cubeU
  have nz : z ≠ 0 := Units.ne_zero u
  have notOne : z ≠ 1 := fun e => primeCoefficientCharacter_ne_one 3 ℓ
    (g := Multiplicative.ofAdd (-1 : ZMod 3)) (by decide) (Units.ext e)
  have sum : z^2+z+1 = 0 := by
    apply (mul_eq_zero.mp (show (z-1)*(z^2+z+1) = 0 by linear_combination cube)).resolve_left (sub_ne_zero.mpr notOne)
  have inv : z⁻¹ = z^2 := by
    apply (mul_left_cancel₀ nz)
    rw [mul_inv_cancel₀ nz]
    linear_combination -cube
  change (z-z⁻¹)^2 = -3
  rw [inv]
  linear_combination (z-2)*cube + sum

theorem definingBeta_norm (hℓ : ℓ ≠ 3) : ‖definingBeta ℓ‖ = 1 := by
  have h := congrArg norm (definingBeta_sq ℓ)
  rw [norm_pow, norm_neg] at h
  have qnorm : ‖(3 : ℚ_[ℓ])‖ = 1 := by
    change ‖((3 : ℕ) : ℚ_[ℓ])‖ = 1
    exact Padic.norm_natCast_eq_one_iff.mpr ((Nat.coprime_primes Fact.out (by decide : Nat.Prime 3)).mpr hℓ)
  have tnorm : ‖(3 : T)‖ = 1 := by
    rw [← map_ofNat (algebraMap ℚ_[ℓ] T) 3, norm_algebraMap', qnorm]
  rw [tnorm] at h
  nlinarith [norm_nonneg (definingBeta ℓ)]

/-- The scalar on a degree-one geometric Frobenius over F_q. -/
def definingNormalizationUnit (n : ℕ) : Tˣ :=
  ((Units.mk0 (definingBeta ℓ) (by
    intro h
    have sq := definingBeta_sq ℓ
    rw [h] at sq
    norm_num at sq))^(2*n+1))⁻¹

theorem katz_normalizing_character (n : ℕ) (hℓ : ℓ ≠ 3) :
    ∃ χ : unramifiedDegreeGroup →* Tˣ, Continuous (fun g => (χ g : T)) ∧
      χ degreeFrobenius = definingNormalizationUnit ℓ n := by
  letI : ProperSpace T := FiniteDimensional.proper ℚ_[ℓ] T
  letI : IsUltrametricDist T := IsUltrametricDist.of_normedAlgebra ℚ_[ℓ]
  apply normOneWeilCharacter
  simp [definingNormalizationUnit, definingBeta_norm ℓ hℓ]

def definingWeilCharacter (n : ℕ) (hℓ : ℓ ≠ 3) : unramifiedDegreeGroup →* Tˣ :=
  (katz_normalizing_character ℓ n hℓ).choose

theorem definingWeilCharacter_continuous (n : ℕ) (hℓ : ℓ ≠ 3) :
    Continuous fun g => (definingWeilCharacter ℓ n hℓ g : T) :=
  (katz_normalizing_character ℓ n hℓ).choose_spec.1

theorem definingWeilCharacter_frobenius (n : ℕ) (hℓ : ℓ ≠ 3) :
    definingWeilCharacter ℓ n hℓ degreeFrobenius = definingNormalizationUnit ℓ n :=
  (katz_normalizing_character ℓ n hℓ).choose_spec.2

/-- Pullback along the defining-field degree map produces a continuous
normalizing character that is trivial on every geometric loop. -/
theorem katz_normalization_on_arithmetic_group {Γ Δ : Type*} [Group Γ] [Group Δ]
    [TopologicalSpace Γ] (n : ℕ) (hℓ : ℓ ≠ 3)
    (d : Γ →* unramifiedDegreeGroup) (cont : Continuous d) (j : Δ →* Γ)
    (kernel : ∀ g, d (j g) = 1) (F : Γ) (degree : d F = degreeFrobenius) :
    ∃ χ : Γ →* Tˣ, Continuous (fun g => (χ g : T)) ∧ (∀ g, χ (j g) = 1) ∧
      χ F = definingNormalizationUnit ℓ n := by
  obtain ⟨χ, hc, hF⟩ := katz_normalizing_character ℓ n hℓ
  exact ⟨χ.comp d, hc.comp cont, fun g => by change χ (d (j g)) = 1; rw [kernel, map_one],
    by change χ (d F) = _; rwa [degree]⟩

end Ree.RationalEquationField
