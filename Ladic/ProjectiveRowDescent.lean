/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProjectiveRowCompatibility

@[expose] public noncomputable section

namespace Ladic

variable {k F J G : Type*} [Field k] [Field F] [Algebra k F]
  [Fintype J] [DecidableEq J] [Group G]
  (ρ : G →* Matrix J J F) (v : J → F)
  (hf : ∀ (e : F ≃ₐ[k] F) (g : G) i j, e (ρ g i j) = ρ g i j)
  (hr : ∀ (e : F ≃ₐ[k] F) (a : F), (∀ i, e (v i) = a * v i) → e = 1)

include hf hr

theorem rowCompatible_unique {g : G} {e f : F ≃ₐ[k] F}
    (he : RowCompatible ρ v g e) (hh : RowCompatible ρ v g f) : e = f := by
  have h := rowCompatible_mul ρ v hf (rowCompatible_inv ρ v hf he) hh
  rw [inv_mul_cancel] at h
  obtain ⟨a, _, ha⟩ := h
  have hef : e⁻¹ * f = 1 := hr _ a (by simpa only [map_one, Matrix.vecMul_one] using ha)
  exact inv_mul_eq_one.mp hef

/-- Uniqueness forces all matrix relations, without choosing a presentation. -/
def rowAction (H : Subgroup G) (hH : H ≤ compatibleMatrices ρ v hf) : H →* (F ≃ₐ[k] F) where
  toFun g := (hH g.property).choose
  map_one' := rowCompatible_unique ρ v hf hr
    (hH (1 : H).property).choose_spec (rowCompatible_one ρ v)
  map_mul' g h := rowCompatible_unique ρ v hf hr (hH (g * h).property).choose_spec
    (rowCompatible_mul ρ v hf (hH g.property).choose_spec (hH h.property).choose_spec)

theorem rowAction_compatible (H : Subgroup G) (hH : H ≤ compatibleMatrices ρ v hf) (g : H) :
    RowCompatible ρ v g.val (rowAction ρ v hf hr H hH g) :=
  (hH g.property).choose_spec

theorem rowAction_eq (H : Subgroup G) (hH : H ≤ compatibleMatrices ρ v hf) (g : H)
    (e : F ≃ₐ[k] F) (he : RowCompatible ρ v g.val e) :
    rowAction ρ v hf hr H hH g = e :=
  rowCompatible_unique ρ v hf hr (rowAction_compatible ρ v hf hr H hH g) he

end Ladic
