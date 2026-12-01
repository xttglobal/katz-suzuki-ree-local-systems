/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenSheafHomGluing
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-! Locally linear maps into the original module sheaf glue to a unique
original module morphism. Linearity is proved by separatedness on the
two-open cover; it is not a supplied global condition. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme} (M N : X.Modules) (U V : X.Opens)
  (cover : U ⊔ V = ⊤)
  (a : (nativeSubopenInclusion U).op ⋙ M.presheaf ⟶
    (nativeSubopenInclusion U).op ⋙ N.presheaf)
  (b : (nativeSubopenInclusion V).op ⋙ M.presheaf ⟶
    (nativeSubopenInclusion V).op ⋙ N.presheaf)
  (hab : ∀ W (hU : W ≤ U) (hV : W ≤ V),
    a.app (op ⟨W, hU⟩) = b.app (op ⟨W, hV⟩))
  (ha : ∀ W (hW : W ≤ U) (r : Γ(X, W)) (m : Γ(M, W)),
    a.app (op ⟨W, hW⟩) (r • m) = r • (show Γ(N, W) from a.app (op ⟨W, hW⟩) m))
  (hb : ∀ W (hW : W ≤ V) (r : Γ(X, W)) (m : Γ(M, W)),
    b.app (op ⟨W, hW⟩) (r • m) = r • (show Γ(N, W) from b.app (op ⟨W, hW⟩) m))

def nativeBinaryModuleHomUnderlying : M.presheaf ⟶ N.presheaf :=
  nativeBinaryOpenSheafHom_glue M.presheaf
    (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
    U V a b hab cover

include ha hb in
 theorem nativeBinaryModuleHomUnderlying_smul (W : X.Opens)
    (r : Γ(X, W)) (m : Γ(M, W)) :
    (nativeBinaryModuleHomUnderlying M N U V cover a b hab).app (op W) (r • m) =
      r • (nativeBinaryModuleHomUnderlying M N U V cover a b hab).app (op W) m := by
  let c := nativeBinaryModuleHomUnderlying M N U V cover a b hab
  have hlocal (Z : X.Opens) (i : Z ⟶ W)
      (hl : ∀ s : Γ(X, Z), ∀ t : Γ(M, Z),
        c.app (op Z) (s • t) = s • c.app (op Z) t) :
      N.presheaf.map i.op (c.app (op W) (r • m)) =
        N.presheaf.map i.op (r • c.app (op W) m) := by
    have hn (t : Γ(M, W)) :
        N.presheaf.map i.op (c.app (op W) t) =
          c.app (op Z) (M.presheaf.map i.op t) :=
      (ConcreteCategory.congr_hom (c.naturality i.op) t).symm
    calc
      _ = c.app (op Z) (M.presheaf.map i.op (r • m)) := hn _
      _ = c.app (op Z) (X.presheaf.map i.op r • M.presheaf.map i.op m) :=
        congrArg (c.app (op Z)) (Scheme.Modules.map_smul M i r m)
      _ = X.presheaf.map i.op r • c.app (op Z) (M.presheaf.map i.op m) := hl _ _
      _ = X.presheaf.map i.op r • N.presheaf.map i.op (c.app (op W) m) :=
        congrArg (fun t => X.presheaf.map i.op r • t) (hn m).symm
      _ = _ := (Scheme.Modules.map_smul N i r (c.app (op W) m)).symm
  apply (Scheme.Modules.isSheaf N).section_ext
  intro x hx
  have hc : x ∈ U ⊔ V := cover.symm ▸ (show x ∈ (⊤ : X.Opens) from trivial)
  rcases Opens.mem_sup.mp hc with hxU | hxV
  · refine ⟨W ⊓ U, inf_le_left, ⟨hx, hxU⟩, ?_⟩
    apply hlocal (W ⊓ U) (homOfLE inf_le_left)
    have he := nativeBinaryOpenSheafHom_glue_left M.presheaf
      (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
      U V a b hab cover (W ⊓ U) inf_le_right
    intro s t
    exact (congrArg (fun f => f (s • t)) he).trans
      ((ha _ inf_le_right s t).trans
        (congrArg (fun f => s • f t) he).symm)
  · refine ⟨W ⊓ V, inf_le_left, ⟨hx, hxV⟩, ?_⟩
    apply hlocal (W ⊓ V) (homOfLE inf_le_left)
    have he := nativeBinaryOpenSheafHom_glue_right M.presheaf
      (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
      U V a b hab cover (W ⊓ V) inf_le_right
    intro s t
    exact (congrArg (fun f => f (s • t)) he).trans
      ((hb _ inf_le_right s t).trans
        (congrArg (fun f => s • f t) he).symm)

def nativeBinaryModuleHomGlue : M ⟶ N where
  val :=
    { app := fun W => ModuleCat.ofHom
        { toFun := (nativeBinaryModuleHomUnderlying M N U V cover a b hab).app W
          map_add' := map_add ((nativeBinaryModuleHomUnderlying M N U V cover a b hab).app W).hom
          map_smul' := nativeBinaryModuleHomUnderlying_smul M N U V cover a b hab ha hb W.unop }
      naturality := fun {W Z} i => by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro m
        exact ConcreteCategory.congr_hom
          ((nativeBinaryModuleHomUnderlying M N U V cover a b hab).naturality i) m }

theorem nativeBinaryModuleHomGlue_left (W : X.Opens) (hW : W ≤ U) :
    (nativeBinaryModuleHomGlue M N U V cover a b hab ha hb).app W =
      a.app (op ⟨W, hW⟩) :=
  nativeBinaryOpenSheafHom_glue_left M.presheaf
    (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
    U V a b hab cover W hW

theorem nativeBinaryModuleHomGlue_right (W : X.Opens) (hW : W ≤ V) :
    (nativeBinaryModuleHomGlue M N U V cover a b hab ha hb).app W =
      b.app (op ⟨W, hW⟩) :=
  nativeBinaryOpenSheafHom_glue_right M.presheaf
    (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
    U V a b hab cover W hW

theorem nativeBinaryModuleHomGlue_unique (f : M ⟶ N)
    (hfU : ∀ W (hW : W ≤ U), f.app W = a.app (op ⟨W, hW⟩))
    (hfV : ∀ W (hW : W ≤ V), f.app W = b.app (op ⟨W, hW⟩)) :
    f = nativeBinaryModuleHomGlue M N U V cover a b hab ha hb := by
  have he := nativeBinaryOpenSheafHom_glue_unique M.presheaf
    (⟨N.presheaf, Scheme.Modules.isSheaf N⟩ : TopCat.Sheaf Ab X)
    U V a b hab cover f.mapPresheaf hfU hfV
  apply Scheme.Modules.hom_ext
  intro W
  exact congrArg (fun t => t.app (op W)) he

end Ladic
