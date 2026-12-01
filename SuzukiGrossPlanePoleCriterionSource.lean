/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneTorusRegularSource

/-! The one-sided global source marking at the unique pole of R.
An affine transform of R has precisely the same pole. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "k" => GeometricConstants
variable (n : ℕ)
local notation "K" => FieldModel n
local notation "Q" => quotientField n

theorem affine_pole (η : (SuzukiField n)ˣ) (a : SuzukiField n) :
    place n (finiteConstants n η * R n + finiteConstants n a) = exp (q n : ℤ) := by
  letI := trivialOnConstants (place n)
  have hη : place n (finiteConstants n η) = 1 :=
    Valuation.IsTrivialOn.eq_one (geometricFiniteEmbedding n η) ((map_ne_zero _).mpr η.ne_zero)
  have ha : place n (finiteConstants n a) ≤ 1 :=
    Valuation.IsTrivialOn.valuation_algebraMap_le_one (place n) (geometricFiniteEmbedding n a)
  have hr : 1 < exp (q n : ℤ) := by rw [←exp_zero,exp_lt_exp]; exact_mod_cast (Nat.zero_lt_one.trans (q_gt_one n))
  have hv : place n (finiteConstants n η * R n) = exp (q n : ℤ) := by rw [map_mul,hη,one_mul,place_R]
  rw [(place n).map_add_eq_of_lt_left (hv ▸ ha.trans_lt hr),hv]

/-- A global matrix carrying R to a function with a pole at the
marked point belongs to the standard Borel. Matthews §2 gives the
unique pole of R. Gross's corollary to Theorem 1 and the ovoid
coordinates identify the stabilizer of that point. -/
def PoleStabilizer (a : G n →* (K ≃ₐ[Q] K)) : Prop :=
  ∀ g, 1 < place n (a g (R n)) → g ∈ (borelToSuzuki n).range

end Suzuki.GrossPlane
