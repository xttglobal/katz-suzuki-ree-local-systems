/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneWildComponentSource
import SuzukiGrossPlanePoleCriterionSource

/-! Gross's standard Borel on the completed geometric fiber follows
from its global marking as the stabilizer of the pole of R. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero CategoryTheory AlgebraicGeometry GrossMonodromy Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries k
variable (n : ℕ) {Ω : Type} [Field Ω] [Algebra F Ω]
local notation "Q" => quotientField n
local notation "K" => FieldModel n
local notation "M" => CompletedField n
local notation "Y₀" => planeTorusCover n
local notation "u" => wildInverseCoordinate («k» := k)
local notation "ξ" => wildPoint («k» := k) (Ω := Ω)
local instance : Algebra Q F := quotientCompletionAlgebra n
local instance : Algebra Q M := quotientFactorAlgebra n
local instance : Algebra Q Ω := wildTargetAlgebra n
local instance : IsScalarTower Q F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl

def wildPlaneEmbedding (i : M →ₐ[F] Ω) : K →ₐ[Q] Ω := (i.restrictScalars Q).comp (planeToCompleted n)

theorem wildPlaneEmbedding_point (i : M →ₐ[F] Ω) :
    wildEmbeddingEquiv n (wildPlaneEmbedding n i) = wildPointOfEmbedding n i := by
  apply Subtype.ext
  exact (markedSchemePoint_lift n Y₀ (planeGenericPoint n) (planeGenericSquare n) i).symm

private theorem completedAffine (σ : M ≃ₐ[F] M) : ∃ (η : (SuzukiField n)ˣ) (a : SuzukiField n),
    σ (planeToCompleted n (R n)) = planeToCompleted n (finiteConstants n η * R n + finiteConstants n a) := by
  obtain ⟨η,b,h⟩ := (explicitPublishedBranch n).affine σ
  refine ⟨η,b,?_⟩
  change σ (factorMap (markedFactor n) (R n)) = factorMap (markedFactor n) (finiteConstants n η * R n + finiteConstants n b) at h
  change σ (towerEquiv n (toTower n (R n))) = towerEquiv n (toTower n (finiteConstants n η * R n + finiteConstants n b))
  simpa only [markedFactor_right] using h

private theorem pole_of_component (i j : M →ₐ[F] Ω) (σ : K ≃ₐ[Q] K)
    (hj : wildPlaneEmbedding n j = (wildPlaneEmbedding n i).comp σ.toAlgHom) :
    1 < place n (σ (R n)) := by
  letI : Algebra M Ω := i.toRingHom.toAlgebra
  letI : IsScalarTower F M Ω := IsScalarTower.of_algebraMap_eq fun a => (i.commutes a).symm
  obtain ⟨τ,hτ⟩ := (Normal.algHomEquivAut (E := M) F Ω).symm.surjective j
  obtain ⟨η,b,hb⟩ := completedAffine n τ
  have he := DFunLike.congr_fun hj (R n)
  change j (planeToCompleted n (R n)) = i (planeToCompleted n (σ (R n))) at he
  rw [←hτ] at he
  change i (τ (planeToCompleted n (R n))) = i (planeToCompleted n (σ (R n))) at he
  have eqn := (planeToCompleted n).injective ((i.injective he).symm.trans hb)
  rw [eqn,affine_pole,←exp_zero,exp_lt_exp]
  exact_mod_cast (Nat.zero_lt_one.trans (q_gt_one n))

theorem markedWildStabilizer (hn : 1 ≤ n) (a : G n →* (K ≃ₐ[Q] K)) (faithful : Function.Injective a)
    (pole : PoleStabilizer n a) (i : M →ₐ[F] Ω) :
    GrossWildPointStabilizer u n Y₀ ((planeFieldDeck n).comp a) (wildPointOfEmbedding n i) := by
  let p := wildPointOfEmbedding n i
  let act := (planeFieldDeck n).comp a
  let d := (Equiv.inv (G n)).trans (torsorFiberEquiv (torusFiber ξ) Y₀ act p (planeTorusRegular n hn a faithful p))
  let D : Set (G n) := {g | onWildComponent n i (d g)}
  have hcard : D.ncard = wildIndex n := by
    rw [←Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.subtypeEquivOfSubtype (p := onWildComponent n i) d)).trans (wildComponent_card n i)
  have inc : D ⊆ ((borelToSuzuki n).range : Set (G n)) := by
    intro g hg
    obtain ⟨j,hj⟩ := (wildComponentEmbeddings n i).surjective ⟨d g,hg⟩
    have hpt : wildPointOfEmbedding n j = d g := (wildComponentEmbeddings_val n i j).symm.trans (congrArg Subtype.val hj)
    apply pole g
    apply pole_of_component n i j (a g)
    apply (wildEmbeddingEquiv n).injective
    rw [wildPlaneEmbedding_point,hpt]
    change (torusFiber ξ).map (planeFieldDeck n (a g⁻¹)).hom p = _
    have hp : p = wildEmbeddingEquiv n (wildPlaneEmbedding n i) := (wildPlaneEmbedding_point n i).symm
    rw [map_inv,hp,wildEmbeddingEquiv_deck]
    rfl
  have bcard : ((borelToSuzuki n).range : Set (G n)).ncard = wildIndex n := by
    rw [←Nat.card_coe_set_eq]
    exact (Nat.card_congr (Equiv.ofInjective _ (borelToSuzuki_injective n)).symm).trans (borelGroup_card n)
  have eqn := Set.eq_of_subset_of_ncard_le inc (hcard ▸ bcard.le)
  intro g
  exact Set.ext_iff.mp eqn g

end Suzuki.GrossPlane
