/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X : Scheme.{u}} {G : Type*} [Group G] [Finite G] {U V : X.ProEt}
  (a : G →* Aut U) (b : G →* Aut V) (e : U ≅ V)
  (he : ∀ g, (a g).inv ≫ e.hom = e.hom ≫ (b g).inv)
include he

/-- Equivariant isomorphisms identify the geometric torsor comparison maps. -/
theorem proetaleDeckMap_transport :
    CategoryTheory.Limits.Sigma.map (fun _ : G => e.hom.left) ≫ proetaleDeckMap b =
      proetaleDeckMap a ≫ (prod.map e.hom e.hom).left := by
  apply Sigma.hom_ext
  intro g
  simp only [Sigma.ι_map_assoc, proetaleDeckMap, Sigma.ι_desc_assoc, Sigma.ι_desc]
  have h : e.hom ≫ prod.lift (𝟙 V) (b g).inv =
      prod.lift (𝟙 U) (a g).inv ≫ prod.map e.hom e.hom := by
    apply prod.hom_ext
    · simp
    · simpa using (he g).symm
  exact congrArg (fun k => k.left) h

/-- The finite torsor criterion is invariant under equivariant isomorphism. -/
theorem proetaleDeckMap_isIso_of_equivariant [IsIso (proetaleDeckMap a)] :
    IsIso (proetaleDeckMap b) := by
  haveI : IsIso e.hom.left := by
    change IsIso (((ProEt.forget X) ⋙ Over.forget X).map e.hom)
    infer_instance
  haveI : IsIso (prod.map e.hom e.hom).left := by
    change IsIso (((ProEt.forget X) ⋙ Over.forget X).map (prod.map e.hom e.hom))
    infer_instance
  haveI : IsIso (CategoryTheory.Limits.Sigma.map (fun _ : G => e.hom.left) ≫ proetaleDeckMap b) := by
    rw [proetaleDeckMap_transport a b e he]
    infer_instance
  exact IsIso.of_isIso_comp_left (CategoryTheory.Limits.Sigma.map (fun _ : G => e.hom.left)) (proetaleDeckMap b)
end Ladic
