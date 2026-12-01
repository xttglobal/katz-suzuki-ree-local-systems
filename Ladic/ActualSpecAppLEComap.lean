/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.AffineScheme

/-! The scheme appLE of an original Spec morphism is exactly the
original structural comap on the stated opens. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R S : Type u} [CommRing R] [CommRing S]

theorem actualSpecMap_appLE_eq_comap (f : R →+* S)
    (U : (Spec (CommRingCat.of R)).Opens) (V : (Spec (CommRingCat.of S)).Opens)
    (hV : V ≤ (Spec.map (CommRingCat.ofHom f)) ⁻¹ᵁ U) :
    (Spec.map (CommRingCat.ofHom f)).appLE U V hV =
      CommRingCat.ofHom (StructureSheaf.comap f U V hV) := by
  apply CommRingCat.hom_ext
  change (((Spec.structureSheaf S).obj.map (homOfLE hV).op).hom).comp
      (StructureSheaf.comap f U ((Spec.map (CommRingCat.ofHom f)) ⁻¹ᵁ U) le_rfl) =
    StructureSheaf.comap f U V hV
  rw [← StructureSheaf.comap_id_eq_map _ _ (homOfLE hV)]
  simpa only [RingHom.id_comp] using
    (StructureSheaf.comap_comp f (RingHom.id S) U
      ((Spec.map (CommRingCat.ofHom f)) ⁻¹ᵁ U) V
      (fun _ hp => hp) (fun _ hp => hV hp)).symm

end Ladic
