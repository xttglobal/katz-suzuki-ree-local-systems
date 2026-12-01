/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeRankOneIsoDescent

/-! Pointwise evaluation of the image-open frame before any open or
section transport is simplified. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOpenImageFrame_apply {X Y : Scheme.{u}}
    (j : Y ⟶ X) [IsOpenImmersion j] (M : X.Modules) (V : Y.Opens)
    (e : (M.restrict j).restrict V.ι ≅ SheafOfModules.unit V.toScheme.ringCatSheaf)
    (W : (j ''ᵁ V).toScheme.Opens)
    (m : Γ(M, (j ''ᵁ V).ι ''ᵁ W)) :
    (schemeOpenImmersionImageUnitIso j M V e).hom.app W m =
      ((j.isoImage V).inv.appIso W).hom
        (e.hom.app ((j.isoImage V).inv ''ᵁ W)
          (((Scheme.Modules.restrictFunctorComp V.ι j).hom.app M).app
            ((j.isoImage V).inv ''ᵁ W)
            (((Scheme.Modules.restrictFunctorComp (j.isoImage V).inv (V.ι ≫ j)).hom.app M).app W
              (((Scheme.Modules.restrictFunctorCongr (j.isoImage_inv_ι V).symm).hom.app M).app W m)))) := rfl

end Ladic
