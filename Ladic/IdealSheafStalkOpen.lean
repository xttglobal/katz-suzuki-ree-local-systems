/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafStalk

/-! The stalk ideal of a quasi-coherent ideal sheaf commutes with
restriction along an open immersion and with affine localization. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u
variable {X U : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem idealSheafStalk_comap_open (I : X.IdealSheafData) (i : U ⟶ X)
    [IsOpenImmersion i] (x : U) :
    (idealSheafStalk I (i x)).map (i.stalkMap x).hom = idealSheafStalk (I.comap i) x := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, _⟩ :=
    U.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let W : X.affineOpens := ⟨i ''ᵁ V, hV.image_of_isOpenImmersion i⟩
  have hxW : i x ∈ W.1 := ⟨x, hxV, rfl⟩
  rw [idealSheafStalk_eq_map_germ I W (i x) hxW,
    idealSheafStalk_eq_map_germ (I.comap i) ⟨V, hV⟩ x hxV,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  have he : (I.ideal W).comap (i.appIso V).inv.hom =
      (I.ideal W).map (i.appIso V).hom.hom :=
    Ideal.comap_symm (i.appIso V).commRingCatIsoToRingEquiv
  rw [he, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  congr 1
  rw [i.germ_stalkMap, Scheme.Hom.appIso_hom, Category.assoc, U.presheaf.germ_res']

def affineIdealSheaf (B : CommRingCat.{u}) (D : Ideal B) : (Spec B).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (D.map (Scheme.ΓSpecIso B).inv.hom)

theorem affineIdealSheaf_stalk (B : CommRingCat.{u}) (D : Ideal B) (Q : PrimeSpectrum B) :
    (idealSheafStalk (affineIdealSheaf B D) Q).map (Spec.stalkIso B Q).hom.hom =
      D.map (algebraMap B (Localization.AtPrime Q.asIdeal)) := by
  rw [idealSheafStalk_eq_map_germ _ ⟨⊤, isAffineOpen_top (Spec B)⟩ Q trivial]
  have ht : (affineIdealSheaf B D).ideal ⟨⊤, isAffineOpen_top (Spec B)⟩ =
      D.map (Scheme.ΓSpecIso B).inv.hom := by
    change (D.map (Scheme.ΓSpecIso B).inv.hom).map (RingHom.id Γ(Spec B, ⊤)) = _
    exact Ideal.map_id (I := D.map (Scheme.ΓSpecIso B).inv.hom)
  rw [ht]
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
  change D.map ((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.germ ⊤ Q trivial ≫
    (Spec.stalkIso B Q).hom).hom = _
  rw [Spec.germ_stalkMapIso_hom, Iso.inv_hom_id_assoc]
  rfl

end Ladic
