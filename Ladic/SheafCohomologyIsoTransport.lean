/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic

@[expose] public noncomputable section
open CategoryTheory
universe u v w r
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{w}] [HasExt.{r} (Sheaf J Ab.{w})]
  {F G T : Sheaf J Ab.{w}}

theorem sheafCohomology_iso_hom_injective (e : F ≅ G) (i : ℕ) :
    Function.Injective (Sheaf.H.map.{r, w} e.hom i) := by
  apply Function.LeftInverse.injective (g := Sheaf.H.map.{r, w} e.inv i)
  intro x
  rw [← Sheaf.H.map_comp_apply, e.hom_inv_id, Sheaf.H.map_id_apply]

theorem sheafCohomology_iso_comp_injective (e : F ≅ G) (g : G ⟶ T) (i : ℕ)
    (hg : Function.Injective (Sheaf.H.map.{r, w} g i)) :
    Function.Injective (Sheaf.H.map.{r, w} (e.hom ≫ g) i) := by
  intro x y h
  apply sheafCohomology_iso_hom_injective e i
  apply hg
  simpa only [Sheaf.H.map_comp_apply] using h

theorem sheafCohomology_iso_comp_image (e : F ≅ G) (g : G ⟶ T) (i : ℕ)
    (x : Sheaf.H.{r, w} T i) :
    (∃ y, Sheaf.H.map.{r, w} (e.hom ≫ g) i y = x) ↔
      ∃ y, Sheaf.H.map.{r, w} g i y = x := by
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨Sheaf.H.map.{r, w} e.hom i y,
      (Sheaf.H.map_comp_apply e.hom g y).symm.trans hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨Sheaf.H.map.{r, w} e.inv i y, ?_⟩
    rw [Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply e.inv e.hom,
      e.inv_hom_id, Sheaf.H.map_id_apply]
    exact hy

/-- The bundled functor map is the cohomology map. -/
theorem sheafCohomology_functorH_map_hom (f : F ⟶ G) (i : ℕ) :
    ((Sheaf.functorH.{r, w} J i).map f).hom = Sheaf.H.map.{r, w} f i := rfl

/-- Bundled form of transport of injectivity, checked before specialization. -/
theorem sheafCohomology_functorH_iso_comp_injective
    (e : F ≅ G) (g : G ⟶ T) (i : ℕ)
    (hg : Function.Injective (Sheaf.H.map.{r, w} g i)) :
    Function.Injective (((Sheaf.functorH.{r, w} J i).map (e.hom ≫ g)).hom) := by
  rw [sheafCohomology_functorH_map_hom]
  exact sheafCohomology_iso_comp_injective e g i hg

/-- Bundled form of transport of image, checked before specialization. -/
theorem sheafCohomology_functorH_iso_comp_image
    (e : F ≅ G) (g : G ⟶ T) (i : ℕ) (x : Sheaf.H.{r, w} T i) :
    (∃ y, ((Sheaf.functorH.{r, w} J i).map (e.hom ≫ g)).hom y = x) ↔
      ∃ y, Sheaf.H.map.{r, w} g i y = x := by
  rw [sheafCohomology_functorH_map_hom]
  exact sheafCohomology_iso_comp_image e g i x

end Ladic
