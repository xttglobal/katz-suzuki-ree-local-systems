/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ExtendedInjectiveResolutionUnitCoordinates
public import Ladic.ComplexMapExtendPointComponents
public import Ladic.InjectiveResolutionMap

/-! The original extended injective-resolution augmentation is carried
to the mapped injective-resolution augmentation by the single-complex
and extension comparisons. The proof uses the degree-zero augmentation
coordinates and single-complex detection. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits HomologicalComplex CochainComplex
variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [F.PreservesHomology] [F.PreservesInjectiveObjects]
  {Y : C} (I : InjectiveResolution Y)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem extendedResolutionUnit_exactFunctor :
    (singleMapHomologicalComplex F (.up ℤ) 0).inv.app Y ≫
      (F.mapHomologicalComplex (.up ℤ)).map (extendedResolutionUnit I) ≫
      (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom =
    extendedResolutionUnit (mapInjectiveResolution F I) := by
  apply from_single_hom_ext
  apply (cancel_mono
    ((mapInjectiveResolution F I).cocomplex.extendXIso
      ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom).mp
  rw [comp_f, comp_f, Functor.mapHomologicalComplex_map_f,
    singleMapHomologicalComplex_inv_app_self]
  simp only [Category.assoc]
  change (singleObjXSelf (.up ℤ) 0 (F.obj Y)).hom ≫
      F.map (singleObjXSelf (.up ℤ) 0 Y).inv ≫
      F.map ((extendedResolutionUnit I).f 0) ≫
      (mapComplexExtendIso F I.cocomplex ComplexShape.embeddingUpNat).hom.f 0 ≫
      (((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).extendXIso
        ComplexShape.embeddingUpNat (i := 0) (i' := (0 : ℤ)) rfl).hom = _
  rw [mapComplexExtendIso_coordinate]
  rw [← F.map_comp, extendedResolutionUnit_zero_coordinate]
  rw [extendedResolutionUnit_zero_coordinate]
  simp only [F.map_comp, Category.assoc, Iso.map_inv_hom_id_assoc,
    mapInjectiveResolution_ι_f_zero, CochainComplex.single₀ObjXSelf,
    Iso.refl_inv]
  have hfid := F.map_id (((single C (.up ℕ) 0).obj Y).X 0)
  exact congrArg (fun q : F.obj Y ⟶ F.obj Y =>
    (singleObjXSelf (.up ℤ) 0 (F.obj Y)).hom ≫ q ≫ F.map (I.ι.f 0)) hfid

end Ladic
