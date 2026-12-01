/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.InjectiveResolutionMap

/-! Exact-precomposition comparison is natural in the exact functor.
This computes on the same injective resolution. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
  [Abelian C] [Abelian D] [Abelian E]
  [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  (F F' : C ⥤ D) [F.Additive] [F'.Additive]
  [F.PreservesHomology] [F'.PreservesHomology]
  [F.PreservesInjectiveObjects] [F'.PreservesInjectiveObjects]
  (G : D ⥤ E) [G.Additive]

theorem exactPrecompRightDerivedIso_naturality_functor
    (θ : F ⟶ F') (degree : ℕ) (X : C) :
    (G.rightDerived degree).map (θ.app X) ≫
        (exactPrecompRightDerivedIso F' G degree).hom.app X =
      (exactPrecompRightDerivedIso F G degree).hom.app X ≫
        ((Functor.whiskerRight θ G).rightDerived degree).app X := by
  let I := injectiveResolution X
  let φ := (NatTrans.mapHomologicalComplex θ (ComplexShape.up ℕ)).app I.cocomplex
  have hφ : (mapInjectiveResolution F I).ι.f 0 ≫ φ.f 0 =
      θ.app X ≫ (mapInjectiveResolution F' I).ι.f 0 := by
    simp only [mapInjectiveResolution_ι_f_zero]
    exact θ.naturality (I.ι.f 0)
  have h := InjectiveResolution.isoRightDerivedObj_hom_naturality (θ.app X)
    (mapInjectiveResolution F I) (mapInjectiveResolution F' I) φ hφ G degree
  dsimp only [exactPrecompRightDerivedIso, exactPrecompRightDerivedObjIso,
    NatIso.ofComponents_hom_app, Iso.trans_hom, Iso.symm_hom]
  rw [InjectiveResolution.rightDerived_app_eq (Functor.whiskerRight θ G) I degree]
  dsimp only [I] at h ⊢
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h]
  rw [Category.assoc]
  rfl

end Ladic
