/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ProjectiveQuadricCount

@[expose] public noncomputable section

/-! # Counting homogeneous slices in projective quadrics

The scalar-orbit bijection restricts to any condition invariant under
nonzero scalar multiplication. This will be applied to perpendicularity.
-/

namespace Ree

open scoped Classical

variable (F : Type*) [Field F]

noncomputable def quadricSliceUnitsEquiv (R : (Fin 7 → F) → Prop)
    (hR : ∀ (a : Fˣ) x, R ((a : F) • x) ↔ R x) :
    ({p : QuadricProjective F // R p.1.rep} × Fˣ) ≃
      {v : QuadricNonzeroVectors F // R v.1} := by
  let ea : ({p : QuadricProjective F // R p.1.rep} × Fˣ) ≃
      {p : QuadricProjective F × Fˣ // R p.1.1.rep} :=
    { toFun := fun p => ⟨(p.1.1,p.2),p.1.property⟩
      invFun := fun p => (⟨p.1.1,p.property⟩,p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ea.trans ((quadricProjectiveUnitsEquiv F).subtypeEquiv ?_)
  intro p
  change R p.1.1.rep ↔ R ((p.2 : F) • p.1.1.rep)
  exact (hR p.2 p.1.1.rep).symm

theorem quadricSlice_nonzero_card [Finite F] (R : (Fin 7 → F) → Prop)
    (hR : ∀ (a : Fˣ) x, R ((a : F) • x) ↔ R x) :
    Nat.card {v : QuadricNonzeroVectors F // R v.1} =
      Nat.card {p : QuadricProjective F // R p.1.rep}*(Nat.card F-1) := by
  letI := Fintype.ofFinite F
  rw [← Nat.card_congr (quadricSliceUnitsEquiv F R hR), Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_units, Nat.card_eq_fintype_card]

theorem quadricSlice_remove_zero [Finite F] (R : (Fin 7 → F) → Prop) (hR : R 0) :
    Nat.card {v : QuadricNonzeroVectors F // R v.1} =
      Nat.card {x : Fin 7 → F // reeQuadric x = 0 ∧ R x}-1 := by
  letI := Fintype.ofFinite F
  let Z := {x : Fin 7 → F // reeQuadric x = 0 ∧ R x}
  let z : Z := ⟨0,by simp [reeQuadric],hR⟩
  let e : {v : Z // v ≠ z} ≃ {v : QuadricNonzeroVectors F // R v.1} :=
    { toFun := fun v => ⟨⟨v.1.1,v.1.property.1,
          fun hh => v.property (Subtype.ext hh)⟩,v.1.property.2⟩
      invFun := fun v => ⟨⟨v.1.1,v.1.property.1,v.property⟩,
        fun hh => v.1.property.2 (congrArg Subtype.val hh)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl (fun v : Z => v = z), Fintype.card_subtype_eq,
    ← Nat.card_eq_fintype_card]

theorem quadricSlice_projective_card_mul [Finite F] (R : (Fin 7 → F) → Prop)
    (hR : ∀ (a : Fˣ) x, R ((a : F) • x) ↔ R x) (h0 : R 0) :
    Nat.card {p : QuadricProjective F // R p.1.rep}*(Nat.card F-1) =
      Nat.card {x : Fin 7 → F // reeQuadric x = 0 ∧ R x}-1 := by
  rw [← quadricSlice_nonzero_card F R hR, quadricSlice_remove_zero F R h0]

end Ree
