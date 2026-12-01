/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryCommonOpenPullbackHomGluing

/- Joint faithfulness is for the pullback maps on the original binary
cover. The canonical overlap relation of each global map is supplied by
pullbackComp/pullbackCongr naturality. -/
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
universe u
variable {X Y Z W : Scheme.{u}}
  (j : Y ⟶ X) (k : Z ⟶ X) (r : W ⟶ Y) (s : W ⟶ Z)
  [IsOpenImmersion j] [IsOpenImmersion k]
  [IsOpenImmersion r] [IsOpenImmersion s]
  (square : r ≫ j = s ≫ k)
  (image : (r ≫ j).opensRange = j.opensRange ⊓ k.opensRange)
  (cover : j.opensRange ⊔ k.opensRange = ⊤)
  {M N : X.Modules}

include s square image cover in
theorem nativeBinaryCommonOpenPullbackHom_ext (f g : M ⟶ N)
    (hU : (Scheme.Modules.pullback j).map f = (Scheme.Modules.pullback j).map g)
    (hV : (Scheme.Modules.pullback k).map f = (Scheme.Modules.pullback k).map g) : f = g := by
  let τ := Scheme.Modules.pullbackComp r j ≪≫ Scheme.Modules.pullbackCongr square ≪≫
    (Scheme.Modules.pullbackComp s k).symm
  have hf : (Scheme.Modules.pullback r).map ((Scheme.Modules.pullback j).map f) ≫
      (nativeOpenPullbackOverlapIso j k r s square N).hom =
    (nativeOpenPullbackOverlapIso j k r s square M).hom ≫
      (Scheme.Modules.pullback s).map ((Scheme.Modules.pullback k).map f) :=
    τ.hom.naturality f
  have he := nativeBinaryCommonOpenPullbackHomGlue_unique j k r s square image cover
    ((Scheme.Modules.pullback j).map f) ((Scheme.Modules.pullback k).map f) hf f rfl rfl
  have hg := nativeBinaryCommonOpenPullbackHomGlue_unique j k r s square image cover
    ((Scheme.Modules.pullback j).map f) ((Scheme.Modules.pullback k).map f) hf g hU.symm hV.symm
  exact he.trans hg.symm

end Ladic
