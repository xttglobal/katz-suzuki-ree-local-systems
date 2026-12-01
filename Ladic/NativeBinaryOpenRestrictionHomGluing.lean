/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenRestrictionSubopenHom

/-! Morphisms on two open charts glue on the original module sheaf,
retaining their exact restriction maps. This uses the subopen maps
derived from each chart morphism, not a matching callback. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y Z : Scheme.{u}} (j : Y ⟶ X) (k : Z ⟶ X)
  [IsOpenImmersion j] [IsOpenImmersion k] {M N : X.Modules}

theorem nativeOpenRestrictionSubopenHom_global (f : M ⟶ N) :
    nativeOpenRestrictionSubopenHom j ((Scheme.Modules.restrictFunctor j).map f) =
      Functor.whiskerLeft (nativeSubopenInclusion j.opensRange).op f.mapPresheaf := by
  apply NatTrans.ext
  funext W
  let a := (eqToHom
    (nativeOpenChartImagePreimage j W.unop.obj W.unop.property)).op
  let b := (eqToHom
    (nativeOpenChartImagePreimage j W.unop.obj W.unop.property).symm).op
  have hn := f.mapPresheaf.naturality a
  change M.presheaf.map a ≫ f.app (j ''ᵁ j ⁻¹ᵁ W.unop.obj) =
    f.app W.unop.obj ≫ N.presheaf.map a at hn
  change M.presheaf.map a ≫ f.app (j ''ᵁ j ⁻¹ᵁ W.unop.obj) ≫
    N.presheaf.map b = f.app W.unop.obj
  rw [← Category.assoc, hn, Category.assoc, ← N.presheaf.map_comp]
  have hab : a ≫ b = 𝟙 (op W.unop.obj) := Subsingleton.elim _ _
  rw [hab, N.presheaf.map_id, Category.comp_id]

variable (cover : j.opensRange ⊔ k.opensRange = ⊤)
  (p : M.restrict j ⟶ N.restrict j) (q : M.restrict k ⟶ N.restrict k)
  (compatible : ∀ W (hU : W ≤ j.opensRange) (hV : W ≤ k.opensRange),
    (nativeOpenRestrictionSubopenHom j p).app (op ⟨W, hU⟩) =
      (nativeOpenRestrictionSubopenHom k q).app (op ⟨W, hV⟩))

def nativeBinaryOpenRestrictionHomGlue : M ⟶ N :=
  nativeBinaryModuleHomGlue M N j.opensRange k.opensRange cover
    (nativeOpenRestrictionSubopenHom j p) (nativeOpenRestrictionSubopenHom k q)
    compatible (nativeOpenRestrictionSubopenHom_smul j p)
    (nativeOpenRestrictionSubopenHom_smul k q)

theorem nativeBinaryOpenRestrictionHomGlue_left :
    (Scheme.Modules.restrictFunctor j).map
      (nativeBinaryOpenRestrictionHomGlue j k cover p q compatible) = p := by
  apply Scheme.Modules.hom_ext
  intro W
  have he := nativeBinaryModuleHomGlue_left M N j.opensRange k.opensRange cover
    (nativeOpenRestrictionSubopenHom j p) (nativeOpenRestrictionSubopenHom k q)
    compatible (nativeOpenRestrictionSubopenHom_smul j p)
    (nativeOpenRestrictionSubopenHom_smul k q) (j ''ᵁ W) (j.image_le_opensRange W)
  exact he.trans (nativeOpenRestrictionSubopenHom_image_app j p W)

theorem nativeBinaryOpenRestrictionHomGlue_right :
    (Scheme.Modules.restrictFunctor k).map
      (nativeBinaryOpenRestrictionHomGlue j k cover p q compatible) = q := by
  apply Scheme.Modules.hom_ext
  intro W
  have he := nativeBinaryModuleHomGlue_right M N j.opensRange k.opensRange cover
    (nativeOpenRestrictionSubopenHom j p) (nativeOpenRestrictionSubopenHom k q)
    compatible (nativeOpenRestrictionSubopenHom_smul j p)
    (nativeOpenRestrictionSubopenHom_smul k q) (k ''ᵁ W) (k.image_le_opensRange W)
  exact he.trans (nativeOpenRestrictionSubopenHom_image_app k q W)

theorem nativeBinaryOpenRestrictionHomGlue_unique (f : M ⟶ N)
    (hU : (Scheme.Modules.restrictFunctor j).map f = p)
    (hV : (Scheme.Modules.restrictFunctor k).map f = q) :
    f = nativeBinaryOpenRestrictionHomGlue j k cover p q compatible := by
  apply nativeBinaryModuleHomGlue_unique M N j.opensRange k.opensRange cover
    (nativeOpenRestrictionSubopenHom j p) (nativeOpenRestrictionSubopenHom k q)
    compatible (nativeOpenRestrictionSubopenHom_smul j p)
    (nativeOpenRestrictionSubopenHom_smul k q) f
  · intro W hW
    have he := congrArg (fun t => t.app (op ⟨W, hW⟩))
      (nativeOpenRestrictionSubopenHom_global j f)
    rw [hU] at he
    exact he.symm
  · intro W hW
    have he := congrArg (fun t => t.app (op ⟨W, hW⟩))
      (nativeOpenRestrictionSubopenHom_global k f)
    rw [hV] at he
    exact he.symm

end Ladic
