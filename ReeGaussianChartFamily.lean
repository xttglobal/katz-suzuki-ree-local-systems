/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ProperChartFiniteRestriction
import ReeGaussianBigEtaleDetection

/-! Detection on an analytic chart family over algebraic open immersions.
The comparison to the pro-étale H¹ uses the same torsor on all small
étale tests. The individual specialization maps can be supplied by any
comparison theorem on those same charts. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Katz.Affinoid
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1150000
set_option maxRecDepth 5000
variable {I : Type} (V : I → TatePair.{0}) (P : Scheme.{0}) (U : I → Scheme.{0})
    (j : ∀ i, U i ⟶ P) [∀ i, IsOpenImmersion (j i)]
    (G : ∀ i, (TatePair.Neighborhood (V i))ᵒᵖ ⥤ Over (U i))
local notation "J(" i ")" => TatePair.etaleTopology (V i)
local notation "K(" W ")" => Scheme.etaleTopology.over W
variable (lift : ∀ i, (G i).IsCocontinuous (TatePair.etaleTopology (V i)) (Scheme.etaleTopology.over (U i)))
local notation "F" => fun i => G i ⋙ Over.map (j i)
include lift in
theorem chartOpenFactor_cocontinuous (i : I) : (G i ⋙ Over.map (j i)).IsCocontinuous J(i) K(P) := by
  letI := lift i
  exact isCocontinuous_comp (G i) (Over.map (j i)) J(i) K(U i)
variable (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
attribute [local irreducible] geometricCohomology nativeFiniteBigEtaleHOne

include lift in
theorem nativeChartFamily_injective
    (detect : ∀ x : ellAdicFiniteHOne P ℓ r, (∀ i, ellAdicFiniteCohomologyPullback (j i) ℓ r 1 x = 0) → x = 0)
    (special : ∀ i, letI := lift i; Function.Injective (geometricCohomology (G i) J(i) K(U i) Λ 1)) :
    Function.Injective (nativeChartLevel V ℓ P F (chartOpenFactor_cocontinuous V P U j G lift) r) := by
  let f := nativeChartLevel V ℓ P F (chartOpenFactor_cocontinuous V P U j G lift) r
  let e := nativeFiniteBigEtaleHOne P ℓ r
  intro a b eq
  apply sub_eq_zero.mp
  apply e.injective
  rw [map_zero]
  apply bigOpenFamily_joint_zero_of_native ℓ r U j detect
  intro i
  letI := lift i
  letI := chartOpenFactor_cocontinuous V P U j G lift i
  have h : f (a-b) i = 0 := congrFun ((map_sub f a b).trans (sub_eq_zero.mpr eq)) i
  change (geometricCohomologyNat (G i ⋙ Over.map (j i)) J(i) K(P) 1).app Λ (e (a-b)) = 0 at h
  rw [geometricCohomologyNat_apply] at h
  have h' := (geometricCohomology_comp_zero_iff (G i) (Over.map (j i)) J(i) K(U i) K(P) Λ 1 _).mp h
  exact special i (h'.trans (map_zero _).symm)

end Katz.AnalyticSite
