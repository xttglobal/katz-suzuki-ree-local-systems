/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic

/-! Canonical transport of differential modules along a ring isomorphism
preserving the original base-ring map. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K A B : CommRingCat.{u}} (f : K ⟶ A) (g : K ⟶ B) (e : A ≅ B)
  (w : f ≫ e.hom = g)

def differentialRingIsoForward : CommRingCat.KaehlerDifferential f ⟶
    (ModuleCat.restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential g) :=
  CommRingCat.KaehlerDifferential.map (g := 𝟙 K) (g' := e.hom)
    (by simpa only [Category.id_comp] using w.symm)

include w in
theorem differentialRingIso_inverse_square : g ≫ e.inv = f := by
  rw [← w, Category.assoc, e.hom_inv_id, Category.comp_id]

def differentialRingIsoBackward :
    (ModuleCat.restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential g) ⟶
      CommRingCat.KaehlerDifferential f := by
  let h := CommRingCat.KaehlerDifferential.map (f := g) (f' := f) (g := 𝟙 K) (g' := e.inv)
    (by simpa only [Category.id_comp] using (differentialRingIso_inverse_square f g e w).symm)
  exact ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential g))
    (Y := CommRingCat.KaehlerDifferential f)
    { toFun := h.hom
      map_add' := h.hom.map_add
      map_smul' := fun a x => by
        change h (e.hom a • x) = a • h x
        have hs := h.hom.map_smul (e.hom a) x
        change h (e.hom a • x) = e.inv (e.hom a) • h x at hs
        simpa only [CommRingCat.inv_hom_apply] using hs }

def differentialRingIso : CommRingCat.KaehlerDifferential f ≅
    (ModuleCat.restrictScalars e.hom.hom).obj (CommRingCat.KaehlerDifferential g) where
  hom := differentialRingIsoForward f g e w
  inv := differentialRingIsoBackward f g e w
  hom_inv_id := by
    apply CommRingCat.KaehlerDifferential.ext
    intro b
    simp [differentialRingIsoForward, differentialRingIsoBackward]
  inv_hom_id := by
    let F := differentialRingIsoForward f g e w
    let G := differentialRingIsoBackward f g e w
    let h : CommRingCat.KaehlerDifferential g ⟶ CommRingCat.KaehlerDifferential g :=
      ModuleCat.ofHom
        { toFun := fun x => F (G x)
          map_add' := by intros; simp
          map_smul' := fun b x => by
            have hb : G (b • x) = e.inv b • G x := by
              exact (CommRingCat.KaehlerDifferential.map
                (f := g) (f' := f) (g := 𝟙 K) (g' := e.inv)
                (by simpa only [Category.id_comp] using
                  (differentialRingIso_inverse_square f g e w).symm)).hom.map_smul b x
            rw [hb]
            have hf := F.hom.map_smul (e.inv b) (G x)
            change F (e.inv b • G x) = e.hom (e.inv b) • F (G x) at hf
            simp only [CommRingCat.hom_inv_apply] at hf
            exact hf }
    have hi : h = 𝟙 _ := by
      apply CommRingCat.KaehlerDifferential.ext
      intro b
      change F (G (CommRingCat.KaehlerDifferential.d b)) = _
      simp [F, G, differentialRingIsoForward, differentialRingIsoBackward]
    ext x
    exact congrArg (fun j => j x) hi

theorem differentialRingIso_d (x : A) :
    (differentialRingIso f g e w).hom (CommRingCat.KaehlerDifferential.d x) =
      CommRingCat.KaehlerDifferential.d (e.hom x) :=
  CommRingCat.KaehlerDifferential.map_d
    (by simpa only [Category.id_comp] using w.symm) x

end Ladic
