/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryCommonOpenPullbackHomExt

/-! The original binary open cover detects invertibility of module
morphisms. The inverse is obtained by gluing the chart inverses, with
their original overlap square, and joint faithfulness proves both
inverse identities. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

private theorem inverseSquare {C : Type*} [Category* C] {A B C' D : C}
    (p : A ⟶ B) (q : C' ⟶ D) [IsIso p] [IsIso q]
    (a : A ⟶ C') (b : B ⟶ D) (h : p ≫ b = a ≫ q) :
    inv p ≫ a = b ≫ inv q := by
  apply (cancel_mono q).mp
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [← h, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]

variable {X Y Z W : Scheme.{u}}
  (j : Y ⟶ X) (k : Z ⟶ X) (r : W ⟶ Y) (s : W ⟶ Z)
  [IsOpenImmersion j] [IsOpenImmersion k]
  [IsOpenImmersion r] [IsOpenImmersion s]
  (square : r ≫ j = s ≫ k)
  (image : (r ≫ j).opensRange = j.opensRange ⊓ k.opensRange)
  (cover : j.opensRange ⊔ k.opensRange = ⊤)
  {M N : X.Modules} (f : M ⟶ N)
  [IsIso ((Scheme.Modules.pullback j).map f)]
  [IsIso ((Scheme.Modules.pullback k).map f)]

include s square image cover in
theorem nativeBinaryCommonOpenPullbackHom_isIso : IsIso f := by
  let p := (Scheme.Modules.pullback j).map f
  let q := (Scheme.Modules.pullback k).map f
  let τ := Scheme.Modules.pullbackComp r j ≪≫ Scheme.Modules.pullbackCongr square ≪≫
    (Scheme.Modules.pullbackComp s k).symm
  have hn := τ.hom.naturality f
  have hi : (Scheme.Modules.pullback r).map (inv p) ≫
      (nativeOpenPullbackOverlapIso j k r s square M).hom =
    (nativeOpenPullbackOverlapIso j k r s square N).hom ≫
      (Scheme.Modules.pullback s).map (inv q) := by
    simpa only [Functor.map_inv] using inverseSquare
      ((Scheme.Modules.pullback r).map p) ((Scheme.Modules.pullback s).map q)
      (nativeOpenPullbackOverlapIso j k r s square M).hom
      (nativeOpenPullbackOverlapIso j k r s square N).hom hn
  let g := nativeBinaryCommonOpenPullbackHomGlue j k r s square image cover (inv p) (inv q) hi
  have hj : (Scheme.Modules.pullback j).map g = inv p :=
    nativeBinaryCommonOpenPullbackHomGlue_left j k r s square image cover (inv p) (inv q) hi
  have hk : (Scheme.Modules.pullback k).map g = inv q :=
    nativeBinaryCommonOpenPullbackHomGlue_right j k r s square image cover (inv p) (inv q) hi
  have hfg : f ≫ g = 𝟙 M := by
    apply nativeBinaryCommonOpenPullbackHom_ext j k r s square image cover
    · rw [(Scheme.Modules.pullback j).map_id M,
        (Scheme.Modules.pullback j).map_comp f g, hj]
      exact IsIso.hom_inv_id p
    · rw [(Scheme.Modules.pullback k).map_id M,
        (Scheme.Modules.pullback k).map_comp f g, hk]
      exact IsIso.hom_inv_id q
  have hgf : g ≫ f = 𝟙 N := by
    apply nativeBinaryCommonOpenPullbackHom_ext j k r s square image cover
    · rw [(Scheme.Modules.pullback j).map_id N,
        (Scheme.Modules.pullback j).map_comp g f, hj]
      exact IsIso.inv_hom_id p
    · rw [(Scheme.Modules.pullback k).map_id N,
        (Scheme.Modules.pullback k).map_comp g f, hk]
      exact IsIso.inv_hom_id q
  exact ⟨⟨g, hfg, hgf⟩⟩

end Ladic
