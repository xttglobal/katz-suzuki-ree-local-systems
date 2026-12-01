/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.DualNumberInfinitesimalUnitKernel
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.CategoryTheory.Comma.Over.Basic

/-! The dual-number base and its reduction to the original base, as
objects and morphisms over Spec K. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable (K : Type u) [CommRing K]

def actualDualNumberBase : Over (Spec (CommRingCat.of K)) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))

def actualDualNumberBaseReduction :
    Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ actualDualNumberBase K :=
  Over.homMk
    (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)) (by
      change Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) = 𝟙 _
      rw [← Spec.map_comp]
      have h : CommRingCat.ofHom (algebraMap K (DualNumber K)) ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom =
            𝟙 (CommRingCat.of K) := by
        apply CommRingCat.hom_ext
        apply RingHom.ext
        intro k
        rfl
      rw [h, Spec.map_id])

end Ladic
