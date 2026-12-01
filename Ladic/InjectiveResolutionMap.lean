/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RightDerivedAdditive
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section

/-! Mapping an injective resolution by an exact functor preserving injectives. -/
open CategoryTheory Limits
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]

noncomputable def mapInjectiveResolution {X : C} (I : InjectiveResolution X) :
    InjectiveResolution (F.obj X) where
  cocomplex := (F.mapHomologicalComplex _).obj I.cocomplex
  injective n := F.injective_obj (I.cocomplex.X n)
  ι := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℕ) 0).inv.app X ≫
    (F.mapHomologicalComplex _).map I.ι

@[simp] theorem mapInjectiveResolution_ι_f_zero {X : C} (I : InjectiveResolution X) :
    (mapInjectiveResolution F I).ι.f 0 = F.map (I.ι.f 0) := by
  simp [mapInjectiveResolution]

variable [HasInjectiveResolutions C] [HasInjectiveResolutions D]
  {E : Type*} [Category* E] [Abelian E] (G : D ⥤ E) [G.Additive]

noncomputable def exactPrecompRightDerivedObjIso (n : ℕ) (X : C) :
    (G.rightDerived n).obj (F.obj X) ≅ ((F ⋙ G).rightDerived n).obj X :=
  (mapInjectiveResolution F (injectiveResolution X)).isoRightDerivedObj G n ≪≫
    ((injectiveResolution X).isoRightDerivedObj (F ⋙ G) n).symm

noncomputable def exactPrecompRightDerivedIso (n : ℕ) :
    F ⋙ G.rightDerived n ≅ (F ⋙ G).rightDerived n :=
  NatIso.ofComponents (exactPrecompRightDerivedObjIso F G n) (by
    intro X Y f
    let I := injectiveResolution X
    let J := injectiveResolution Y
    let φ := InjectiveResolution.desc f J I
    have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
      simpa only [HomologicalComplex.comp_f, CochainComplex.single₀_map_f_zero] using
        congrArg (fun k => k.f 0) (InjectiveResolution.desc_commutes f J I)
    have hFφ : (mapInjectiveResolution F I).ι.f 0 ≫
        ((F.mapHomologicalComplex _).map φ).f 0 =
          F.map f ≫ (mapInjectiveResolution F J).ι.f 0 := by
      simpa only [mapInjectiveResolution_ι_f_zero, Functor.mapHomologicalComplex_map_f,
        Functor.map_comp] using congrArg F.map hφ
    dsimp only [exactPrecompRightDerivedObjIso, Iso.trans_hom, Iso.symm_hom, Functor.comp_map]
    rw [← Category.assoc,
      InjectiveResolution.isoRightDerivedObj_hom_naturality (F.map f)
        (mapInjectiveResolution F I) (mapInjectiveResolution F J)
        ((F.mapHomologicalComplex _).map φ) hFφ G n,
      Category.assoc, Category.assoc,
      InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ (F ⋙ G) n]
    rfl)

end Ladic
