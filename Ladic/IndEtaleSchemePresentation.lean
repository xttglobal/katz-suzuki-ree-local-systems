/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgSpecHomColimit
public import Ladic.IndEtale
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An ind-étale R-algebra supplies a cofiltered affine étale
presentation of its spectrum over Spec(R), with the specified relative
spectrum as cone point. This is the algebra-to-scheme bridge in the
affine-base case of BS Definition 4.2.1. -/
theorem indEtale_exists_affine_etale_presentation (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] (h : IsIndEtale R S) :
    ∃ (J : Type u) (_ : SmallCategory J) (_ : IsFiltered J)
      (F : J ⥤ CommAlgCat.{u} R),
      (∀ j, Etale ((commAlgSpecOver R).obj (.op (F.obj j))).hom) ∧
      ∃ c : Cone (F.op ⋙ commAlgSpecOver R),
        c.pt = (commAlgSpecOver R).obj (.op (CommAlgCat.of R S)) ∧ Nonempty (IsLimit c) := by
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ := h
  letI := hJ
  haveI := hf
  refine ⟨J, hJ, hf, F, ?_, (commAlgSpecOver R).mapCone
    ((colimit.cocone F).extend e.hom).op, rfl, ?_⟩
  · intro j
    change Etale (Spec.map (CommRingCat.ofHom (algebraMap R (F.obj j))))
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact RingHom.etale_algebraMap.mpr (hF j)
  · exact ⟨commAlgSpecOver_isLimit R _ (IsColimit.extendIso e.hom (colimit.isColimit F))⟩

end Ladic
