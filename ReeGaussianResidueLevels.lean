/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianResidueHOne
import Ladic.ExtExactFunctorIdentity
import ProperFiniteSpecialization

/-! The affine product factors, the integral limit, and the rational
proper-to-affine restriction on the Gaussian residue curve. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
variable {X Y : Scheme.{0}} (e : X ≅ Y) (ℓ : ℕ) [Fact ℓ.Prime] (r i : ℕ)
theorem finiteIso_pullback_zero_iff (x : ((ellAdicFiniteConstantSystem Y ℓ).obj (op r)).H i) :
    ellAdicFiniteCohomologyPullback e.hom ℓ r i x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hh := (finiteOpen_comp_zero_iff e.inv e.hom ℓ r i x).mpr (by rw [h,map_zero])
    rw [e.inv_hom_id,finiteOpen_exact_zero_iff] at hh
    let B := proetaleAbInverseImageIdIso Y
    have hB := ext_mapExactFunctor_higher_naturality (proetaleAbInverseImage (𝟙 Y)) (𝟭 _) B.hom i x
    rw [ext_mapExactFunctor_id,hh,Ext.zero_comp] at hB
    exact (preIso_ext_zero_iff _ _ _).mp hB.symm
  · intro h; rw [h,map_zero]

theorem finiteSpecProduct_joint_zero {I : Type} [Fintype I] (A : I → CommRingCat.{0}) (ℓ : ℕ) [Fact ℓ.Prime] (r d : ℕ)
    (x : ((ellAdicFiniteConstantSystem (Spec (.of (∀ i, A i))) ℓ).obj (op r)).H d)
    (h : ∀ i, ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun i => A i) i))) ℓ r d x = 0) : x = 0 := by
  let e := asIso (sigmaSpec A)
  apply (finiteIso_pullback_zero_iff e ℓ r d x).mp
  apply finiteCoproduct_joint_zero ℓ r (fun i => Spec (A i)) d
  intro i
  apply (finiteOpen_comp_zero_iff (Sigma.ι _ i) e.hom ℓ r d x).mp
  change ellAdicFiniteCohomologyPullback (Sigma.ι _ i ≫ sigmaSpec A) ℓ r d x = 0
  rw [ι_sigmaSpec]
  exact h i

end Katz.FiniteCoefficients
namespace Ree.LaurentTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Opposite Katz.FiniteCoefficients Module
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
variable (n : ℕ) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
local notation "j" => reeResidueOpen n k
local notation "P" => reeResidueProper n k

theorem reeResidueOpen_integral_injective : Function.Injective (ellAdicCohomologyPullbackLinearMap j ℓ 1) := by
  intro x y h
  apply (ellAdicHOneFiniteLimitEquiv P ℓ).injective
  apply Subtype.ext
  funext r
  rw [ellAdicHOneFiniteLimitEquiv_coordinate,ellAdicHOneFiniteLimitEquiv_coordinate]
  apply reeResidueOpen_finiteHOne_injective n k ℓ r
  rw [← ellAdicHOneReduction_pullback,← ellAdicHOneReduction_pullback]
  exact congrArg (ellAdicHOneReduction _ ℓ r) h

theorem reeResidueOpen_rational_injective :
    Function.Injective ((ellAdicCohomologyPullbackLinearMap j ℓ 1).baseChange ℚ_[ℓ]) := by
  letI : Module.Flat ℤ_[ℓ] ℚ_[ℓ] := IsLocalization.flat _ (nonZeroDivisors ℤ_[ℓ])
  exact Module.Flat.lTensor_preserves_injective_linearMap (M := ℚ_[ℓ]) _ (reeResidueOpen_integral_injective n k ℓ)

end Ree.LaurentTower
