/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlanePublishedSource
import Suzuki.SuzukiSimple

/-! In the four ovoid coordinates (1,R,A,B), the leading pole of B
distinguishes the two Bruhat cells. A global pullback action satisfying
the ordinary projective formula for R is automatically faithful and has
the required marked Borel. -/
noncomputable section
namespace Suzuki.GrossPlane
open WithZero Matrix GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable (n : ℕ)
local notation "k" => GeometricConstants
local notation "K" => FieldModel n
local notation "Q" => quotientField n
local notation "κ" => SuzukiField n

def planeRow (m : Fin 4 → κ) : K :=
  finiteConstants n (m 0) + finiteConstants n (m 1) * R n +
    finiteConstants n (m 2) * auxiliaryA n + finiteConstants n (m 3) * auxiliaryB n

private theorem constant_le (a : κ) : place n (finiteConstants n a) ≤ 1 := by
  letI := trivialOnConstants (place n)
  exact Valuation.IsTrivialOn.valuation_algebraMap_le_one (place n) (geometricFiniteEmbedding n a)

private theorem constant_one {a : κ} (ha : a ≠ 0) : place n (finiteConstants n a) = 1 := by
  letI := trivialOnConstants (place n)
  exact Valuation.IsTrivialOn.eq_one (geometricFiniteEmbedding n a) ((map_ne_zero _).mpr ha)

private theorem weighted_le (c : κ) (x : K) :
    place n (finiteConstants n c * x) ≤ place n x := by
  rw [map_mul]
  exact mul_le_of_le_one_left' (constant_le n c)

private theorem row_prefix_lt (m : Fin 4 → κ) :
    place n (finiteConstants n (m 0) + finiteConstants n (m 1) * R n +
      finiteConstants n (m 2) * auxiliaryA n) < place n (auxiliaryB n) := by
  have hq := q_gt_one n
  have h₀ : 1 < place n (auxiliaryB n) := by rw [place_B,←exp_zero,exp_lt_exp]; positivity
  have h₁ : place n (R n) < place n (auxiliaryB n) := by rw [place_R,place_B,exp_lt_exp]; exact_mod_cast (by omega : q n < q n + 2*h n + 1)
  have h₂ : place n (auxiliaryA n) < place n (auxiliaryB n) := by rw [place_A,place_B,exp_lt_exp]; exact_mod_cast Nat.lt_succ_self _
  exact ((place n).map_add_le_max' ..).trans_lt (max_lt
    (((place n).map_add_le_max' ..).trans_lt (max_lt ((constant_le n _).trans_lt h₀)
      ((weighted_le n _ _).trans_lt h₁))) ((weighted_le n _ _).trans_lt h₂))

theorem row_bound (m : Fin 4 → κ) : place n (planeRow n m) ≤ place n (auxiliaryB n) :=
  ((place n).map_add_le_max' ..).trans (max_le (row_prefix_lt n m).le (weighted_le n _ _))

theorem row_leading (m : Fin 4 → κ) (hm : m 3 ≠ 0) :
    place n (planeRow n m) = place n (auxiliaryB n) := by
  have last : place n (finiteConstants n (m 3) * auxiliaryB n) = place n (auxiliaryB n) := by
    rw [map_mul,constant_one n hm,one_mul]
  rw [planeRow,(place n).map_add_eq_of_lt_right ((row_prefix_lt n m).trans_eq last.symm),last]

def matrixCoordinate (g : G n) : K :=
  let M := g.val.val
  planeRow n (M 1) / planeRow n (M 0)

theorem bigCell_coordinate_integral (g : G n) (hg : g.val ∈ bigCell n) :
    place n (matrixCoordinate n g) ≤ 1 := by
  rw [matrixCoordinate,map_div₀,row_leading n _ (bigCell_entry hg)]
  exact div_le_one₀ (by rw [place_B]; exact exp_pos) |>.mpr (row_bound n _)

private theorem range_borel_cell : ((borelToGL n).range : Set _) = borelCell n := by
  have inc : ((borelToGL n).range : Set _) ⊆ borelCell n := by
    rintro _ ⟨b,rfl⟩
    have hb := (SemidirectProduct.inl_left_mul_inr_right b).symm
    rw [hb,map_mul,borelToGL_inl,borelToGL_inr,suzukiTameHom_apply]
    exact ⟨_,_,_,rfl⟩
  apply Set.eq_of_subset_of_ncard_le inc
  rw [←Nat.card_coe_set_eq,←Nat.card_coe_set_eq,borelCell_card]
  exact (borelToGL_range_card n).symm.le

theorem in_borel_of_small_cell (g : G n) (hg : g.val ∈ borelCell n) : g ∈ (borelToSuzuki n).range := by
  rw [←range_borel_cell] at hg
  obtain ⟨b,hb⟩ := hg
  exact ⟨b,Subtype.ext hb⟩

/-- Pullback of the ordinary R coordinate under the inverse matrix. -/
def MatrixCoordinateAction (a : G n →* (K ≃ₐ[Q] K)) : Prop :=
  ∀ g, a g (R n) = matrixCoordinate n g⁻¹

theorem matrixAction_pole (hn : 1 ≤ n) (a : G n →* (K ≃ₐ[Q] K)) (act : MatrixCoordinateAction n a) :
    PoleStabilizer n a := by
  intro g hg
  have cells : (g⁻¹ : G n).val ∈ (SuzukiSimpleGroup n : Set _) := (g⁻¹ : G n).property
  rw [(suzukiSimpleGroup_bruhat hn).1] at cells
  rcases cells with hb | hb
  · exact ((borelToSuzuki n).range.inv_mem_iff).mp (in_borel_of_small_cell n g⁻¹ hb)
  · rw [act] at hg
    exact False.elim ((not_lt_of_ge (bigCell_coordinate_integral n g⁻¹ hb)) hg)

private theorem weyl_outside : (⟨suzukiWeyl n,suzukiWeyl_mem⟩ : G n) ∉ (borelToSuzuki n).range := by
  rintro ⟨b,hb⟩
  apply weyl_not_mem_borelCell (n := n)
  rw [←range_borel_cell]
  exact ⟨b,congrArg Subtype.val hb⟩

theorem matrixAction_faithful (hn : 1 ≤ n) (a : G n →* (K ≃ₐ[Q] K)) (pole : PoleStabilizer n a) :
    Function.Injective a := by
  letI := suzukiSimpleGroup_isSimple hn
  rcases (inferInstance : IsSimpleGroup (G n)).eq_bot_or_eq_top_of_normal a.ker inferInstance with h | h
  · exact (MonoidHom.ker_eq_bot_iff a).mp h
  · let w : G n := ⟨suzukiWeyl n,suzukiWeyl_mem⟩
    have hw : w ∈ a.ker := h ▸ Subgroup.mem_top w
    apply False.elim
    apply weyl_outside n
    apply pole w
    rw [MonoidHom.mem_ker.mp hw,AlgEquiv.one_apply,place_R,←exp_zero,exp_lt_exp]
    exact_mod_cast (Nat.zero_lt_one.trans (q_gt_one n))

/-- The two group assumptions in the plane construction follow from
the inverse-matrix coordinate formula for a quotient field action. -/
def publishedSuzukiCoverOfMatrix (hn : 1 ≤ n) {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra (LaurentSeries k) Ω] (v : Valuation Ω NNReal)
    (a : G n →* (K ≃ₐ[Q] K)) (act : MatrixCoordinateAction n a)
    (orbits : CompleteFibreInertiaOrbits («k» := k) (wildInverseCoordinate («k» := k))⁻¹ v) :
    PublishedSuzukiCover n v :=
  let pole := matrixAction_pole n hn a act
  publishedSuzukiCoverOfPlane n hn v a (matrixAction_faithful n hn a pole) pole orbits

end Suzuki.GrossPlane
