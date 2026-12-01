/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Morphisms into a sheaf glue on a two-open cover. The local maps live
on all subopens, and their compatibility is on the intersection
subopens. -/
noncomputable section
namespace Ladic
open CategoryTheory TopologicalSpace Opposite
universe u v w
variable {C : Type u} [Category.{v} C] {X : TopCat.{w}}

abbrev nativeSubopenCategory (U : Opens X) :=
  ObjectProperty.FullSubcategory (fun W : Opens X => W ≤ U)

abbrev nativeSubopenInclusion (U : Opens X) : nativeSubopenCategory U ⥤ Opens X :=
  ObjectProperty.ι (fun W : Opens X => W ≤ U)

def nativeBinaryCoverBasisIndex (U V : Opens X) :=
  {W : Opens X // W ≤ U ∨ W ≤ V}

def nativeBinaryCoverBasisOpen (U V : Opens X)
    (W : nativeBinaryCoverBasisIndex U V) : Opens X := W.val

theorem nativeBinaryCoverBasis_isBasis (U V : Opens X) (hcover : U ⊔ V = ⊤) :
    Opens.IsBasis (Set.range (nativeBinaryCoverBasisOpen U V)) := by
  apply Opens.isBasis_iff_nbhd.mpr
  intro W x hx
  have hc : x ∈ U ⊔ V := hcover.symm ▸ (show x ∈ (⊤ : Opens X) from trivial)
  rcases Opens.mem_sup.mp hc with hu | hv
  · refine ⟨W ⊓ U, ⟨⟨W ⊓ U, Or.inl inf_le_right⟩, rfl⟩, ?_, inf_le_left⟩
    exact ⟨hx, hu⟩
  · refine ⟨W ⊓ V, ⟨⟨W ⊓ V, Or.inr inf_le_right⟩, rfl⟩, ?_, inf_le_left⟩
    exact ⟨hx, hv⟩

variable (F : X.Presheaf C) (G : X.Sheaf C) (U V : Opens X)
variable (αU : (nativeSubopenInclusion U).op ⋙ F ⟶
    (nativeSubopenInclusion U).op ⋙ G.obj)
  (αV : (nativeSubopenInclusion V).op ⋙ F ⟶
    (nativeSubopenInclusion V).op ⋙ G.obj)
  (hcompat : ∀ W (hU : W ≤ U) (hV : W ≤ V),
    αU.app (op ⟨W, hU⟩) = αV.app (op ⟨W, hV⟩))

def nativeBinaryOpenSheafHom_basis :
    (inducedFunctor (nativeBinaryCoverBasisOpen U V)).op ⋙ F ⟶
      (inducedFunctor (nativeBinaryCoverBasisOpen U V)).op ⋙ G.obj where
  app W := by
    classical
    exact if h : W.unop.val ≤ U then αU.app (op ⟨W.unop.val, h⟩)
      else αV.app (op ⟨W.unop.val, W.unop.property.resolve_left h⟩)
  naturality {i j} f := by
    classical
    change F.map f.unop.hom.op ≫
        (if h : j.unop.val ≤ U then αU.app (op ⟨j.unop.val, h⟩)
          else αV.app (op ⟨j.unop.val, j.unop.property.resolve_left h⟩)) =
      (if h : i.unop.val ≤ U then αU.app (op ⟨i.unop.val, h⟩)
          else αV.app (op ⟨i.unop.val, i.unop.property.resolve_left h⟩)) ≫
        G.obj.map f.unop.hom.op
    by_cases hi : i.unop.val ≤ U
    · have hj : j.unop.val ≤ U := f.unop.hom.le.trans hi
      simp only [dif_pos hi, dif_pos hj]
      let fU : (⟨j.unop.val, hj⟩ : nativeSubopenCategory U) ⟶ ⟨i.unop.val, hi⟩ :=
        ObjectProperty.homMk f.unop.hom
      exact αU.naturality fU.op
    · have hiV : i.unop.val ≤ V := i.unop.property.resolve_left hi
      have hjV : j.unop.val ≤ V := f.unop.hom.le.trans hiV
      by_cases hj : j.unop.val ≤ U
      · simp only [dif_neg hi, dif_pos hj]
        rw [hcompat j.unop.val hj hjV]
        let fV : (⟨j.unop.val, hjV⟩ : nativeSubopenCategory V) ⟶ ⟨i.unop.val, hiV⟩ :=
          ObjectProperty.homMk f.unop.hom
        exact αV.naturality fV.op
      · simp only [dif_neg hi, dif_neg hj]
        let fV : (⟨j.unop.val, hjV⟩ : nativeSubopenCategory V) ⟶ ⟨i.unop.val, hiV⟩ :=
          ObjectProperty.homMk f.unop.hom
        exact αV.naturality fV.op

def nativeBinaryOpenSheafHom_glue (hcover : U ⊔ V = ⊤) : F ⟶ G.obj :=
  TopCat.Sheaf.restrictHomEquivHom F G (nativeBinaryCoverBasis_isBasis U V hcover)
    (nativeBinaryOpenSheafHom_basis F G U V αU αV hcompat)

theorem nativeBinaryOpenSheafHom_glue_left (hcover : U ⊔ V = ⊤)
    (W : Opens X) (hW : W ≤ U) :
    (nativeBinaryOpenSheafHom_glue F G U V αU αV hcompat hcover).app (op W) =
      αU.app (op ⟨W, hW⟩) := by
  classical
  have h := TopCat.Sheaf.extend_hom_app F G
    (nativeBinaryCoverBasis_isBasis U V hcover)
    (nativeBinaryOpenSheafHom_basis F G U V αU αV hcompat)
    (⟨W, Or.inl hW⟩ : nativeBinaryCoverBasisIndex U V)
  exact h.trans (by simp only [nativeBinaryOpenSheafHom_basis, dif_pos hW])

theorem nativeBinaryOpenSheafHom_glue_right (hcover : U ⊔ V = ⊤)
    (W : Opens X) (hW : W ≤ V) :
    (nativeBinaryOpenSheafHom_glue F G U V αU αV hcompat hcover).app (op W) =
      αV.app (op ⟨W, hW⟩) := by
  classical
  by_cases hU : W ≤ U
  · exact (nativeBinaryOpenSheafHom_glue_left F G U V αU αV hcompat hcover W hU).trans
      (hcompat W hU hW)
  · have h := TopCat.Sheaf.extend_hom_app F G
      (nativeBinaryCoverBasis_isBasis U V hcover)
      (nativeBinaryOpenSheafHom_basis F G U V αU αV hcompat)
      (⟨W, Or.inr hW⟩ : nativeBinaryCoverBasisIndex U V)
    exact h.trans (by simp only [nativeBinaryOpenSheafHom_basis, dif_neg hU])

theorem nativeBinaryOpenSheafHom_glue_unique (hcover : U ⊔ V = ⊤)
    (β : F ⟶ G.obj)
    (hU : ∀ W (hW : W ≤ U), β.app (op W) = αU.app (op ⟨W, hW⟩))
    (hV : ∀ W (hW : W ≤ V), β.app (op W) = αV.app (op ⟨W, hW⟩)) :
    β = nativeBinaryOpenSheafHom_glue F G U V αU αV hcompat hcover := by
  apply TopCat.Sheaf.hom_ext F G (nativeBinaryCoverBasis_isBasis U V hcover)
  intro W
  rcases W.property with hw | hw
  · exact (hU W.val hw).trans
      (nativeBinaryOpenSheafHom_glue_left F G U V αU αV hcompat hcover W.val hw).symm
  · exact (hV W.val hw).trans
      (nativeBinaryOpenSheafHom_glue_right F G U V αU αV hcompat hcover W.val hw).symm

end Ladic
