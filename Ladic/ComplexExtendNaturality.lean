/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ComplexMapExtend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors

@[expose] public section
open CategoryTheory Limits HomologicalComplex
open scoped ZeroObject
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {C D : Type*} [Category* C] [Category* D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
  {K L : HomologicalComplex C c} (φ : K ⟶ L)

theorem mapExtendComponentIso_naturality (i : Option ι) :
    F.map (extend.mapX φ i) ≫ (mapExtendComponentIso F L i).hom =
      (mapExtendComponentIso F K i).hom ≫ extend.mapX ((F.mapHomologicalComplex c).map φ) i := by
  cases i with
  | none =>
    change F.map (0 : (0 : C) ⟶ 0) ≫ _ = _ ≫ 0
    rw [Functor.map_zero, zero_comp, comp_zero]
  | some i =>
    change F.map (φ.f i) ≫ 𝟙 _ = 𝟙 _ ≫ F.map (φ.f i)
    rw [Category.comp_id, Category.id_comp]

@[reassoc]
theorem mapComplexExtendIso_naturality (e : c.Embedding c') :
    (F.mapHomologicalComplex c').map (extendMap φ e) ≫ (mapComplexExtendIso F L e).hom =
      (mapComplexExtendIso F K e).hom ≫ extendMap ((F.mapHomologicalComplex c).map φ) e := by
  ext i
  exact mapExtendComponentIso_naturality F φ (e.r i)

@[reassoc]
theorem extendSingleUpNatIso_inv_naturality {M N : C} (f : M ⟶ N) :
    (CochainComplex.singleFunctor C 0).map f ≫
        (extendSingleIso ComplexShape.embeddingUpNat N 0 0 rfl).inv =
      (extendSingleIso ComplexShape.embeddingUpNat M 0 0 rfl).inv ≫
        extendMap ((CochainComplex.single₀ C).map f) ComplexShape.embeddingUpNat := by
  change (single C (.up ℤ) 0).map f ≫ _ = _
  apply from_single_hom_ext
  simp only [HomologicalComplex.comp_f, extendSingleIso_inv_f]
  rw [extendMap_f ((CochainComplex.single₀ C).map f) ComplexShape.embeddingUpNat
    (i := 0) (i' := (0 : ℤ)) rfl]
  simp only [single_map_f_self, Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id_assoc]
end Ladic
