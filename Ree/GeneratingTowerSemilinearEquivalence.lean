/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.TowerFieldComparison
import Mathlib.Algebra.Field.ULift

/-! A coefficient automorphism fixing the tame quotient extends to a
generating Ree equation field. The auxiliary lifted carrier has the
twisted scalar structure. -/
noncomputable section
universe u v
namespace Ree.CoordinateChange
open scoped Classical
set_option autoImplicit false

theorem generatingTower_semilinear_equiv_exists
    (B : Type u) [Field B] (E : Type v) [Field E] [CharP E 3] [Algebra B E]
    (n : ℕ) (t : B) (S : E) (x : Coordinates E)
    (hx : IsSolution n S x) (hS : S ^ (q n - 1) = algebraMap B E t)
    (hgen : IntermediateField.adjoin B ({x.R, x.U, x.V} : Set E) = ⊤)
    (k : Type*) [Field k] [Fintype k] (c : k →+* B) (hc : Fintype.card k = q n)
    (a : B ≃+* B) (ht : a t = t) :
    ∃ e : E ≃+* E, ∀ b : B, e (algebraMap B E b) = algebraMap B E (a b) := by
  let j : E ≃+* ULift.{0} E := ULift.ringEquiv.symm
  letI : CharP (ULift.{0} E) 3 := ULift.charP E 3
  letI : Algebra B (ULift.{0} E) :=
    (j.toRingHom.comp ((algebraMap B E).comp a.toRingHom)).toAlgebra
  let y := mapCoordinates j.toRingHom x
  have hy : IsSolution n (j S) y := mapCoordinates_solution n S x j.toRingHom hx
  have hT : (j S) ^ (q n - 1) = algebraMap B (ULift.{0} E) t := by
    change (j S) ^ (q n - 1) = j (algebraMap B E (a t))
    rw [← map_pow, hS, ht]
  have hgeny : IntermediateField.adjoin B ({y.R, y.U, y.V} : Set (ULift.{0} E)) = ⊤ := by
    apply top_unique
    intro z _
    have hz : j.symm z ∈ IntermediateField.adjoin B ({x.R, x.U, x.V} : Set E) := by
      rw [hgen]
      trivial
    have hp : j (j.symm z) ∈
        IntermediateField.adjoin B ({y.R, y.U, y.V} : Set (ULift.{0} E)) := by
      refine IntermediateField.adjoin_induction B
        (p := fun w _ => j w ∈ IntermediateField.adjoin B
          ({y.R, y.U, y.V} : Set (ULift.{0} E))) ?_ ?_ ?_ ?_ ?_ hz
      · intro w hw
        apply IntermediateField.subset_adjoin
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hw ⊢
        rcases hw with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      · intro b
        have hb := (IntermediateField.adjoin B
          ({y.R, y.U, y.V} : Set (ULift.{0} E))).algebraMap_mem (a.symm b)
        change j (algebraMap B E (a (a.symm b))) ∈ _ at hb
        rwa [a.apply_symm_apply] at hb
      · intro w z _ _ hw hz
        simpa only [map_add] using
          (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set (ULift.{0} E))).add_mem hw hz
      · intro w _ hw
        simpa only [map_inv₀] using
          (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set (ULift.{0} E))).inv_mem hw
      · intro w z _ _ hw hz
        simpa only [map_mul] using
          (IntermediateField.adjoin B ({y.R, y.U, y.V} : Set (ULift.{0} E))).mul_mem hw hz
    simpa only [j.apply_symm_apply] using hp
  obtain ⟨e⟩ := generating_towers_isomorphic B n t S (j S) x y hx hy hS hT hgen hgeny k c hc
  refine ⟨e.toRingEquiv.trans j.symm, ?_⟩
  intro b
  have he := e.commutes b
  change e (algebraMap B E b) = j (algebraMap B E (a b)) at he
  change j.symm (e (algebraMap B E b)) = algebraMap B E (a b)
  rw [he, j.symm_apply_apply]

end Ree.CoordinateChange
