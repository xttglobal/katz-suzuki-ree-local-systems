/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeSchemeOpenChartUnitNormSections
import Ladic.NativeSchemeCommutingSquareStructurePushforward

/-! Chart norms give natural maps on all original ambient subopens
contained in the target chart. The target coordinate is the inverse of
the open-immersion unit coefficient, whose being an iso is proved on
every subopen. Ordinary geometric maps are retained. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y A B : Scheme.{u}} (i : B ⟶ Y) [IsOpenImmersion i]

def nativeSchemeOpenChartUnitCoefficient :
    ringUnitsSheaf Y.sheaf ⟶ nativeSchemeUnitPushforward i :=
  ⟨Functor.whiskerRight i.c ringUnitsAdditiveFunctor⟩

def nativeSchemeOpenChartUnitCoefficientRestriction :
    (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙ (ringUnitsSheaf Y.sheaf).obj ⟶
      (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙
        (nativeSchemeUnitPushforward i).obj :=
  Functor.whiskerLeft (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op
    (nativeSchemeOpenChartUnitCoefficient i).hom

def nativeSchemeOpenChartUnitCoefficientRestrictionIso :
    (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙ (ringUnitsSheaf Y.sheaf).obj ≅
      (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙
        (nativeSchemeUnitPushforward i).obj := by
  letI (V : (ObjectProperty.FullSubcategory (fun V : Y.Opens => V ≤ i.opensRange))ᵒᵖ) :
      IsIso ((nativeSchemeOpenChartUnitCoefficientRestriction i).app V) := by
    letI : IsIso (i.app V.unop.obj) := i.isIso_app V.unop.obj V.unop.property
    change IsIso (ringUnitsAdditiveFunctor.map (i.app V.unop.obj))
    infer_instance
  letI := NatIso.isIso_of_isIso_app (nativeSchemeOpenChartUnitCoefficientRestriction i)
  exact asIso (nativeSchemeOpenChartUnitCoefficientRestriction i)

variable (p : X ⟶ Y) (q : A ⟶ B) (b : A ⟶ X) (h : b ≫ p = q ≫ i)
  (N : nativeSchemeUnitPushforward q ⟶ ringUnitsSheaf B.sheaf)

def nativeSchemeOpenChartUnitNormForward :
    nativeSchemeUnitPushforward p ⟶ nativeSchemeUnitPushforward i :=
  nativeSchemeCommutingSquareUnitPushforward p q b i h ≫
    (TopCat.Sheaf.pushforward Ab.{u} i.base).map N

def nativeSchemeOpenChartUnitNormRestriction :
    (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙
        (nativeSchemeUnitPushforward p).obj ⟶
      (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op ⋙
        (ringUnitsSheaf Y.sheaf).obj :=
  Functor.whiskerLeft (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op
      (nativeSchemeOpenChartUnitNormForward i p q b h N).hom ≫
    (nativeSchemeOpenChartUnitCoefficientRestrictionIso i).inv

theorem nativeSchemeOpenChartUnitNormRestriction_projected :
    nativeSchemeOpenChartUnitNormRestriction i p q b h N ≫
        (nativeSchemeOpenChartUnitCoefficientRestrictionIso i).hom =
      Functor.whiskerLeft (ObjectProperty.ι (fun V : Y.Opens => V ≤ i.opensRange)).op
        (nativeSchemeOpenChartUnitNormForward i p q b h N).hom := by
  rw [nativeSchemeOpenChartUnitNormRestriction, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]

end Ladic
