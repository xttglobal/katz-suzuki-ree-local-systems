/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- A jointly surjective etale family covers the terminal sheaf on the small site. -/
theorem proetale_etale_family_coversTop {X : Scheme.{u}} {I : Type v}
    (U : I → X.ProEt) [∀ i, Etale (U i).hom]
    (hs : ∀ x : X, ∃ i, x ∈ Set.range (U i).hom) :
    (ProEt.topology X).CoversTop U := by
  let T : X.ProEt := ProEt.mk (𝟙 X)
  have hT : IsTerminal T := IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom) (by
      intro V f
      apply MorphismProperty.Over.Hom.ext
      simpa [T] using MorphismProperty.Over.w f)
  apply ((ProEt.topology X).coversTop_iff_of_isTerminal T hT U).mpr
  let f (i : I) : U i ⟶ T := MorphismProperty.Over.homMk (U i).hom
  haveI (i : I) : Etale (f i).left := inferInstanceAs (Etale (U i).hom)
  apply (ProEt.topology X).superset_covering _ (proetale_etale_family_cover f hs)
  rintro V g ⟨W, a, b, ⟨i⟩, rfl⟩
  exact ⟨i, ⟨a⟩⟩
end Ladic
