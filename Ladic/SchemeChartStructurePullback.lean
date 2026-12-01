/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! A chart's structural Cartesian square transports through its proved
geometric pullback square to the pullback chart. This uses only
universal properties and retains all original chart/structure maps. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

 theorem schemeChartStructurePullback
    {A B X Y S T : Scheme}
    (c : A ⟶ B) (jA : A ⟶ X) (jB : B ⟶ Y) (f : X ⟶ Y)
    (p : X ⟶ S) (q : Y ⟶ T) (g : S ⟶ T)
    (a : A ⟶ S) (b : B ⟶ T)
    (ha : jA ≫ p = a) (hb : jB ≫ q = b)
    (hc : IsPullback c jA jB f) (hs : IsPullback c a b g) :
    IsPullback (pullback.snd f jB) (pullback.fst f jB ≫ p) (jB ≫ q) g := by
  apply hs.of_iso hc.flip.isoPullback (Iso.refl _) (Iso.refl _) (Iso.refl _)
  · simpa only [Iso.refl_hom, Category.comp_id] using hc.flip.isoPullback_hom_snd.symm
  · simp only [Iso.refl_hom, Category.comp_id, ← Category.assoc,
      hc.flip.isoPullback_hom_fst, ha]
  · simpa only [Iso.refl_hom, Category.comp_id, Category.id_comp] using hb.symm
  · simp

end Ladic
