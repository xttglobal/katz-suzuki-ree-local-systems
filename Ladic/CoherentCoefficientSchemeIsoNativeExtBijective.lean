/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoNativeExtCohomology

/-! The Ext/source scheme-Iso map is bijective on every original
coefficient object. Its inverse follows from the established coefficient
RΓ comparison. -/

noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coefficientSchemeIsoNativeExtCohomology_bijective
    (e : X ≅ Y) (M : SheafOfModules.{u+1} (largeCoefficientRing X L)) (n : ℕ) :
    Function.Bijective
      (proetaleAbSchemeIsoExtMap e
        ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n) := by
  let μ := coefficientSchemeIsoExtSourceCoordinate L e M n
  let ν := coefficientSchemeIsoExtTargetCoordinate L e M n
  let k := proetaleAbSchemeIsoExtMap e
    ((SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)).obj M) n
  have h : ∀ x, k (μ x) = ν x := by
    intro x
    exact (congrFun (coefficientSchemeIsoNativeExtCohomology_transport L e M n) x).symm
  have hk : (k : _ → _) = fun z => ν (μ.symm z) := by
    funext z
    obtain ⟨x, rfl⟩ := μ.surjective z
    exact (h x).trans (congrArg ν (μ.symm_apply_apply x).symm)
  change Function.Bijective (k : _ → _)
  rw [hk]
  exact ν.bijective.comp μ.symm.bijective

end Ladic
