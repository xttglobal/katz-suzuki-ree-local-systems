/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiConstantWittFamily
import Ladic.SuzukiActualAiryVariableChange
import Suzuki.FirstCenterSeparation
import Suzuki.WittDeckComparison

/-! One constant, deck-labelled affinoid model over the common splitting
field for each nonzero residue direction. Disjointness is proved after any
valued extension, including passage to geometric reduction. -/
noncomputable section
namespace Suzuki
open Polynomial
open scoped TensorProduct

abbrev selectedOuterCenter (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :=
  firstClusterCenter GeometricConstants n hn (geometricFiniteEmbedding n) z ⟨0,V_zero n⟩

/-- The affine map from the bounded coordinate to the descended integration
variable, including the tame and purely inseparable parameter changes. -/
def descendedChartMap {K : Type} [Field K] (n : ℕ) (s : Kˣ) (a : K) : K[X] →+* K[X] :=
  (aeval (C ((s : K)^(h n+1)) * (C a + C ((s : K)⁻¹) * X))).toRingHom

theorem descendedChart_phase {K : Type} [Field K] [CharP K 2]
    (n : ℕ) (s : Kˣ) (a : K) :
    W₂.map (descendedChartMap n s a) (actualDescendedParameterPhase n (s^(D n))) =
      wittChartPhase n (s : K) a := by
  have power : ((s : K)^(D n))⁻¹ * (((s : K)^(h n+1))^(e n)) = s := by
    rw [← pow_mul, Nat.mul_comm (h n+1), descent_exponent, pow_succ,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ s.ne_zero), one_mul]
  simp [descendedChartMap, actualDescendedParameterPhase, wittChartPhase, wittChartInput,
    map_Q]
  congr 1
  rw [mul_pow, ← mul_assoc]
  congr 1
  simpa only [map_mul, map_pow] using congrArg (C (R := K)) power

def secondParameterUnit (n : ℕ) : (SecondExtension GeometricConstants n)ˣ :=
  Units.mk0 (secondS GeometricConstants n) (by
    unfold secondS localS
    exact (_root_.map_ne_zero _).mpr (inv_ne_zero (localParameter_ne_zero _)))

/-- The affinoid over the common splitting field is a restriction of the
descended phase, with the original global Witt labels. -/
theorem selectedOuterDisc_phase (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    let s := secondParameterUnit n
    let a := algebraMap _ (SecondExtension GeometricConstants n) (selectedOuterCenter n hn z)
    W₂.map ((originalSuzukiBoundedChartEmbedding n).comp (descendedChartMap n s a))
        (actualDescendedParameterPhase n (s^(D n))) =
      originalSuzukiCompletedPhase n (selectedOuterCenter n hn z) := by
  dsimp only
  rw [← W₂.map_comp, descendedChart_phase]
  rfl

def selectedOuterDisc (n : ℕ) (hn : 1 ≤ n) {L Γ : Type*} [Field L]
    [Algebra (FirstExtension GeometricConstants n) L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) (z : (SuzukiField n)ˣ) : Set L :=
  {x | v (algebraMap (FirstExtension GeometricConstants n) L
      (algebraMap (LaurentSeries GeometricConstants) _ (localS GeometricConstants)) *
    (x - algebraMap _ L (selectedOuterCenter n hn z))) ≤ 1}

theorem selectedOuterDiscs_disjoint (n : ℕ) (hn : 1 ≤ n) {L Γ : Type*} [Field L]
    [Algebra (FirstExtension GeometricConstants n) L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) [(firstValuation GeometricConstants n).HasExtension v]
    {z w : (SuzukiField n)ˣ} (hne : z ≠ w) :
    Disjoint (selectedOuterDisc n hn v z) (selectedOuterDisc n hn v w) := by
  let F := FirstExtension GeometricConstants n
  let s := algebraMap (LaurentSeries GeometricConstants) (FirstExtension GeometricConstants n)
    (localS GeometricConstants)
  let f := algebraMap F L
  let vf := firstValuation GeometricConstants n
  have hs : 1 < v (f s) := by
    simpa only [map_one] using (Valuation.HasExtension.val_map_lt_iff vf v 1 s).mpr
      (by rw [map_one]; exact firstValuation_s_gt_one GeometricConstants n)
  have near (x : L) (j : (SuzukiField n)ˣ) (mem : x ∈ selectedOuterDisc n hn v j) :
      v (x - f (selectedOuterCenter n hn j)) < 1 := by
    change v (f s * (x - f (selectedOuterCenter n hn j))) ≤ 1 at mem
    rw [map_mul] at mem
    by_contra! ge
    exact (not_lt_of_ge mem) (hs.trans_le (le_mul_of_one_le_right zero_le ge))
  rw [Set.disjoint_left]
  intro x hz hw
  let a := selectedOuterCenter n hn z
  let b := selectedOuterCenter n hn w
  have both := v.map_sub_lt (near x w hw) (near x z hz)
  have small : v (f (a-b)) < 1 := by
    rw [map_sub]
    convert both using 2
    dsimp [a,b]
    abel
  have distinct := (firstResidueProjection_eq_iff GeometricConstants n
    (firstClusterCenterIntegral GeometricConstants n hn (geometricFiniteEmbedding n) z ⟨0,V_zero n⟩)
    (firstClusterCenterIntegral GeometricConstants n hn (geometricFiniteEmbedding n) w ⟨0,V_zero n⟩)).mpr
      ((Valuation.HasExtension.val_map_lt_iff vf v (a-b) 1).mp (by simpa [f] using small))
  rw [firstClusterCenter_residue, firstClusterCenter_residue] at distinct
  exact hne (Units.ext ((geometricFiniteEmbedding n).injective distinct))

/-- The original chart over the second field differs from the base-changed
constant phase by a single Witt coboundary, for the same residue label. -/
theorem selectedOuterChart_equivariant (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    ∃ f : WittAlgebra (originalSuzukiCompletedPhase n (selectedOuterCenter n hn z))
        ≃ₐ[originalSuzukiBoundedChartRing n] WittAlgebra (originalSuzukiCompletedQuadraticPhase n z),
      ∀ d : W₂ (ZMod 2), f.toAlgHom.comp (wittDeckMap _ d) =
        (wittDeckMap _ d).comp f.toAlgHom := by
  obtain ⟨b,hb⟩ := originalSuzukiClusterCompletedChart_coboundary n hn z ⟨0,V_zero n⟩
  exact ⟨wittCoboundaryEquiv _ _ b hb, fun d => wittCoboundaryForward_deck _ _ b hb d⟩

/-- The full finite algebra pulled back from the descended Airy cover along
the labelled disc is a base change of the constant smooth outer cover. -/
theorem selectedOuterDisc_constantPullback (n : ℕ) (hn : 1 ≤ n) (z : (SuzukiField n)ˣ) :
    let M := SecondExtension GeometricConstants n
    let R := originalSuzukiBoundedChartRing n
    let s := secondParameterUnit n
    let a := algebraMap _ M (selectedOuterCenter n hn z)
    let ι := (originalSuzukiBoundedChartEmbedding n).comp (descendedChartMap n s a)
    letI : Algebra M[X] R := ι.toAlgebra
    Nonempty ((R ⊗[M[X]] WittAlgebra (actualDescendedParameterPhase n (s^(D n)))) ≃ₐ[R]
      R ⊗[GeometricConstants[X]] WittAlgebra (originalSuzukiConstantQuadraticPhase n z)) := by
  let M := SecondExtension GeometricConstants n
  let R := originalSuzukiBoundedChartRing n
  let s := secondParameterUnit n
  let a := algebraMap _ M (selectedOuterCenter n hn z)
  let ι := (originalSuzukiBoundedChartEmbedding n).comp (descendedChartMap n s a)
  letI : Algebra M[X] R := ι.toAlgebra
  let phase := actualDescendedParameterPhase n (s^(D n))
  have e := wittBaseChangeEquiv (B := R) phase
  change (R ⊗[M[X]] WittAlgebra phase ≃ₐ[R] WittAlgebra (W₂.map ι phase)) at e
  have hp : W₂.map ι phase = originalSuzukiCompletedPhase n (selectedOuterCenter n hn z) :=
    selectedOuterDisc_phase n hn z
  rw [hp] at e
  obtain ⟨c⟩ := originalSuzukiClusterCompletedChart_constantFamily n hn z ⟨0,V_zero n⟩
  exact ⟨e.trans c⟩

end Suzuki
