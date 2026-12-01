/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentFullDegreeLowerBound
public import Ree.LaurentFirstDegree

@[expose] public section

/-! The exact degree of the constructed Laurent equation field. The upper
bound counts possible images of the three generators under automorphisms;
the lower bound uses the auxiliary pole values. -/

namespace Ree.LaurentTower

open Polynomial

theorem firstPolynomial_natDegree (n : ℕ) :
    (firstPolynomial n).natDegree = q n * (q n - 1) := by
  calc
    _ = (minpoly (Base n) (coordinates n).R⁻¹).natDegree :=
      (congrArg Polynomial.natDegree (inverse_R_minpoly n)).symm
    _ = Module.finrank (Base n)
        (IntermediateField.adjoin (Base n) {(coordinates n).R⁻¹}) :=
      (IntermediateField.adjoin.finrank
        (Algebra.IsIntegral.isIntegral (R := Base n) (coordinates n).R⁻¹)).symm
    _ = Module.finrank (Base n) (firstField n) :=
      congrArg (fun L : IntermediateField (Base n) (Extension n) =>
        Module.finrank (Base n) L) (Ladic.adjoin_inverse (coordinates n).R)
    _ = _ := firstField_finrank n

private noncomputable def langPolynomial (n : ℕ) (b : Extension n) : (Extension n)[X] :=
  X ^ q n - X - C b

private theorem langPolynomial_degree (n : ℕ) (b : Extension n) :
    (langPolynomial n b).natDegree = q n := by
  have hd : (X : (Extension n)[X]).natDegree < (X ^ q n : (Extension n)[X]).natDegree := by
    simpa only [natDegree_X, natDegree_X_pow] using q_gt_one n
  rw [langPolynomial, natDegree_sub_C,
    natDegree_sub_eq_left_of_natDegree_lt hd, natDegree_X_pow]

private theorem langPolynomial_ne_zero (n : ℕ) (b : Extension n) :
    langPolynomial n b ≠ 0 := by
  intro he
  have hd := langPolynomial_degree n b
  rw [he, natDegree_zero] at hd
  exact (q_pos n).ne' hd.symm

private noncomputable def rootRightSide (n k : ℕ) (r : Extension n) : Extension n :=
  r⁻¹ ^ k * (r⁻¹ ^ q n - r⁻¹)

private def RootData (n : ℕ) :=
  Σ r : (firstPolynomial n).rootSet (Extension n),
    (langPolynomial n (rootRightSide n (h n) r)).rootSet (Extension n) ×
    (langPolynomial n (rootRightSide n (2 * h n) r)).rootSet (Extension n)

private noncomputable instance rootDataFintype (n : ℕ) : Fintype (RootData n) := by
  unfold RootData
  infer_instance

private theorem rootData_card (n : ℕ) :
    Fintype.card (RootData n) ≤ q n ^ 3 * (q n - 1) := by
  classical
  have hc (b : Extension n) :
      Fintype.card ((langPolynomial n b).rootSet (Extension n)) ≤ q n := by
    rw [Set.fintypeCard_eq_ncard, ← langPolynomial_degree n b]
    exact ncard_rootSet_le _ _
  have hf : Fintype.card ((firstPolynomial n).rootSet (Extension n)) ≤
      q n * (q n - 1) := by
    rw [Set.fintypeCard_eq_ncard, ← firstPolynomial_natDegree n]
    exact ncard_rootSet_le _ _
  calc
    _ = ∑ r : (firstPolynomial n).rootSet (Extension n),
        Fintype.card ((langPolynomial n (rootRightSide n (h n) r)).rootSet (Extension n)) *
        Fintype.card ((langPolynomial n (rootRightSide n (2 * h n) r)).rootSet
          (Extension n)) :=
      Fintype.card_sigma.trans (Finset.sum_congr rfl fun r _ => Fintype.card_prod _ _)
    _ ≤ ∑ _r : (firstPolynomial n).rootSet (Extension n), q n * q n :=
      Finset.sum_le_sum fun r _ => Nat.mul_le_mul (hc _) (hc _)
    _ = Fintype.card ((firstPolynomial n).rootSet (Extension n)) * (q n * q n) := by
      simp
    _ ≤ (q n * (q n - 1)) * (q n * q n) := Nat.mul_le_mul_right _ hf
    _ = _ := by ring

private theorem automorphism_ext (n : ℕ) (σ τ : Extension n ≃ₐ[Base n] Extension n)
    (hR : σ (coordinates n).R = τ (coordinates n).R)
    (hU : σ (coordinates n).U = τ (coordinates n).U)
    (hV : σ (coordinates n).V = τ (coordinates n).V) : σ = τ := by
  apply AlgEquiv.ext
  intro z
  have hz : z ∈ IntermediateField.adjoin (Base n)
      ({(coordinates n).R, (coordinates n).U, (coordinates n).V} : Set (Extension n)) := by
    rw [generators]
    trivial
  refine IntermediateField.adjoin_induction (Base n) (p := fun z _ => σ z = τ z)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hR
    · exact hU
    · exact hV
  · intro b
    rw [σ.commutes, τ.commutes]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro x _ hx
    simp only [map_inv₀, hx]
  · intro x y _ _ hx hy
    simp only [map_mul, hx, hy]

private noncomputable def automorphismRoots (n : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) : RootData n := by
  have hr : (coordinates n).R⁻¹ ∈ (firstPolynomial n).rootSet (Extension n) :=
    (mem_rootSet_of_ne (firstPolynomial_irreducible n).ne_zero).mpr (firstPolynomial_root n)
  refine ⟨⟨σ (coordinates n).R⁻¹, rootSet_mapsTo σ.toAlgHom hr⟩,
    ⟨σ (coordinates n).U, ?_⟩, ⟨σ (coordinates n).V, ?_⟩⟩
  · rw [mem_rootSet_of_ne (langPolynomial_ne_zero _ _)]
    simp only [langPolynomial, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, rootRightSide, map_inv₀, inv_inv]
    apply sub_eq_zero.mpr
    have he := congrArg σ (equations n).2.1
    have hS := congrArg σ (equations n).1
    simp only [CoordinateChange.lang, map_sub, map_pow, map_mul] at he hS
    rw [he, hS]
  · rw [mem_rootSet_of_ne (langPolynomial_ne_zero _ _)]
    simp only [langPolynomial, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_self, RingHom.id_apply, rootRightSide, map_inv₀, inv_inv]
    apply sub_eq_zero.mpr
    have he := congrArg σ (equations n).2.2
    have hS := congrArg σ (equations n).1
    simp only [CoordinateChange.lang, map_sub, map_pow, map_mul] at he hS
    rw [he, hS]

private theorem automorphismRoots_injective (n : ℕ) :
    Function.Injective (automorphismRoots n) := by
  intro σ τ he
  have ht := congrArg (fun d : RootData n =>
    (((d.1 : Extension n)⁻¹), (d.2.1 : Extension n), (d.2.2 : Extension n))) he
  simp only [automorphismRoots, map_inv₀, inv_inv, Prod.mk.injEq] at ht
  exact automorphism_ext n σ τ ht.1 ht.2.1 ht.2.2

theorem full_degree_upper_bound (n : ℕ) :
    Module.finrank (Base n) (Extension n) ≤ q n ^ 3 * (q n - 1) := by
  calc
    _ = Nat.card (Extension n ≃ₐ[Base n] Extension n) :=
      (IsGalois.card_aut_eq_finrank (Base n) (Extension n)).symm
    _ ≤ Nat.card (RootData n) := Nat.card_le_card_of_injective _ (automorphismRoots_injective n)
    _ = Fintype.card (RootData n) := Nat.card_eq_fintype_card
    _ ≤ _ := rootData_card n

/-- Exact degree for every parameter, with no degree, ramification, or
geometric-cover hypothesis supplied by the caller. -/
theorem full_degree (n : ℕ) :
    Module.finrank (Base n) (Extension n) = q n ^ 3 * (q n - 1) :=
  le_antisymm (full_degree_upper_bound n) (full_degree_lower_bound n)

end Ree.LaurentTower
