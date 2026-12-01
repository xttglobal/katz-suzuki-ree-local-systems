/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Open immersion images respect scheme-isomorphism transport. Morphism
equality is handled before range formation, retaining both independent
original open-immersion dictionaries. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

theorem nativeSchemeOpenImmersionRange_congr {W X : Scheme.{u}}
    (i j : W ⟶ X) [IsOpenImmersion i] [IsOpenImmersion j] (h : i = j) :
    i.opensRange = j.opensRange := by
  ext x
  change (∃ w, i w = x) ↔ (∃ w, j w = x)
  rw [h]

theorem nativeSchemeIsoOpenImmersionRange_of_eq {W X Y : Scheme.{u}}
    (E : X ≅ Y) (f : W ⟶ Y) [IsOpenImmersion f]
    (i : W ⟶ X) [IsOpenImmersion i] (h : i = f ≫ E.inv) :
    i.opensRange = E.hom ⁻¹ᵁ f.opensRange :=
  (nativeSchemeOpenImmersionRange_congr i (f ≫ E.inv) h).trans
    ((Scheme.Hom.opensRange_comp f E.inv).trans (Scheme.Hom.inv_image E f.opensRange))

end Ladic
