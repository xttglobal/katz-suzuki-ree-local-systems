/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Finiteness.Projective
import Mathlib.Algebra.Module.FinitePresentation

/-! Every finite projective chart module has a finite split coordinate
presentation. Its elements are precisely the fixed points of the
resulting finite idempotent, without a free-module assumption. -/
noncomputable section
namespace Ladic
set_option autoImplicit false
variable (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M]

structure FiniteProjectiveSplitCoordinates where
  size : ℕ
  project : (Fin size → R) →ₗ[R] M
  embed : M →ₗ[R] (Fin size → R)
  project_embed : project.comp embed = LinearMap.id

theorem finiteProjectiveSplitCoordinates_nonempty [Module.Finite R M] [Module.Projective R M] :
    Nonempty (FiniteProjectiveSplitCoordinates R M) := by
  obtain ⟨n, p, i, hp, hi, hpi⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact ⟨⟨n, p, i, hpi⟩⟩

def finiteProjectiveSplitCoordinates [Module.Finite R M] [Module.Projective R M] :
    FiniteProjectiveSplitCoordinates R M :=
  Classical.choice (finiteProjectiveSplitCoordinates_nonempty R M)

variable {R M}

def FiniteProjectiveSplitCoordinates.idempotent (D : FiniteProjectiveSplitCoordinates R M) :
    Module.End R (Fin D.size → R) := D.embed.comp D.project

theorem FiniteProjectiveSplitCoordinates.idempotent_comp
    (D : FiniteProjectiveSplitCoordinates R M) :
    D.idempotent.comp D.idempotent = D.idempotent := by
  apply LinearMap.ext
  intro x
  change D.embed (D.project (D.embed (D.project x))) = D.embed (D.project x)
  exact congrArg D.embed (LinearMap.congr_fun D.project_embed (D.project x))

def FiniteProjectiveSplitCoordinates.fixedSubmodule
    (D : FiniteProjectiveSplitCoordinates R M) : Submodule R (Fin D.size → R) :=
  LinearMap.ker (D.idempotent - LinearMap.id)

theorem FiniteProjectiveSplitCoordinates.mem_fixedSubmodule
    (D : FiniteProjectiveSplitCoordinates R M) (x : Fin D.size → R) :
    x ∈ D.fixedSubmodule ↔ D.embed (D.project x) = x := by
  change D.embed (D.project x) - x = 0 ↔ _
  exact sub_eq_zero

def FiniteProjectiveSplitCoordinates.linearEquiv
    (D : FiniteProjectiveSplitCoordinates R M) : M ≃ₗ[R] D.fixedSubmodule where
  toFun x := ⟨D.embed x, (D.mem_fixedSubmodule _).mpr
    (congrArg D.embed (LinearMap.congr_fun D.project_embed x))⟩
  invFun x := D.project x.val
  left_inv x := LinearMap.congr_fun D.project_embed x
  right_inv x := Subtype.ext ((D.mem_fixedSubmodule x.val).mp x.property)
  map_add' x y := Subtype.ext (D.embed.map_add x y)
  map_smul' r x := Subtype.ext (D.embed.map_smul r x)

end Ladic
