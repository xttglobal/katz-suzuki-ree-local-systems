/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.TowerCoordinateTransport

/-! Transfer a generated Ree equation field across a specified base-field
isomorphism. The target scalar structure is constructed inside the proof,
while the public result retains the original two base maps. -/
noncomputable section
namespace Ree.CoordinateChange
set_option autoImplicit false
universe u v w z

theorem generating_towers_base_equiv_isomorphic
    (B : Type u) [Field B] (C : Type v) [Field C] (φ : B ≃+* C)
    {K : Type w} [Field K] [Algebra B K] {M : Type z} [Field M] [Algebra C M]
    [CharP M 3] (n : ℕ) (t : B) (S : K) (T : M)
    (x : Coordinates K) (y : Coordinates M)
    (hx : IsSolution n S x) (hy : IsSolution n T y)
    (hS : S ^ (q n - 1) = algebraMap B K t)
    (hT : T ^ (q n - 1) = algebraMap C M (φ t))
    (hgenx : IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) = ⊤)
    (hgeny : IntermediateField.adjoin C ({y.R, y.U, y.V} : Set M) = ⊤)
    (k : Type*) [Field k] [Fintype k] (c : k →+* B) (hcard : Fintype.card k = q n) :
    ∃ e : K ≃+* M, ∀ b : B, e (algebraMap B K b) = algebraMap C M (φ b) := by
  letI : Algebra B M := ((algebraMap C M).comp φ.toRingHom).toAlgebra
  have hgenB : IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M) = ⊤ := by
    apply top_unique
    intro a _
    have ha : a ∈ IntermediateField.adjoin C ({y.R, y.U, y.V} : Set M) := by
      rw [hgeny]
      trivial
    refine IntermediateField.adjoin_induction C
      (p := fun a _ => a ∈ IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M))
      ?_ ?_ ?_ ?_ ?_ ha
    · intro a ha
      exact IntermediateField.subset_adjoin B _ ha
    · intro a
      have h := (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M)).algebraMap_mem (φ.symm a)
      change algebraMap C M (φ (φ.symm a)) ∈ _ at h
      rwa [φ.apply_symm_apply] at h
    · intro a b _ _ ha hb
      exact (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M)).add_mem ha hb
    · intro a _ ha
      exact (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M)).inv_mem ha
    · intro a b _ _ ha hb
      exact (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set M)).mul_mem ha hb
  obtain ⟨e⟩ := generating_towers_isomorphic B n t S T x y hx hy hS hT hgenx hgenB k c hcard
  exact ⟨e.toRingEquiv, e.commutes⟩

theorem base_equiv_coordinates_unique
    (B : Type u) [Field B] (C : Type v) [Field C] (φ : B ≃+* C)
    {K : Type w} [Field K] [Algebra B K] {M : Type z} [Field M] [Algebra C M]
    (x : Coordinates K)
    (hgen : IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) = ⊤)
    (e f : K ≃+* M)
    (he : ∀ b, e (algebraMap B K b) = algebraMap C M (φ b))
    (hf : ∀ b, f (algebraMap B K b) = algebraMap C M (φ b))
    (hcoord : mapCoordinates e.toRingHom x = mapCoordinates f.toRingHom x) : e = f := by
  apply RingEquiv.ext
  intro a
  have ha : a ∈ IntermediateField.adjoin B ({x.R, x.U, x.V} : Set K) := by
    rw [hgen]
    trivial
  refine IntermediateField.adjoin_induction B (p := fun a _ => e a = f a)
    ?_ ?_ ?_ ?_ ?_ ha
  · intro a ha
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl | rfl
    · exact congrArg Coordinates.R hcoord
    · exact congrArg Coordinates.U hcoord
    · exact congrArg Coordinates.V hcoord
  · intro b
    exact (he b).trans (hf b).symm
  · intro a b _ _ ha hb
    simp only [map_add, ha, hb]
  · intro a _ ha
    simp only [map_inv₀, ha]
  · intro a b _ _ ha hb
    simp only [map_mul, ha, hb]

end Ree.CoordinateChange
