/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexAdditiveFunctorCohomology
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift

/-! The mapped cocycle gives the shifted morphism obtained by applying
the functor, followed by its shift comparison. This makes the
Homcomplex-to-shifted-Hom square explicit. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexCocycleShiftHom_component
    {K L : CochainComplex C ℤ} {n : ℤ}
    (z : HomComplex.Cocycle K L n) (i : ℤ) :
    (HomComplex.Cocycle.equivHomShift.symm z).f i =
      (z : HomComplex.Cochain K L n).v i (i+n) rfl := by
  change (z : HomComplex.Cochain K L n).v i (i+n) rfl ≫
    (L.shiftFunctorObjXIso n i (i+n) rfl).inv = _
  exact Category.comp_id _

theorem homComplexAdditiveFunctorCocycle_shiftHom
    (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ)
    (n : ℤ) (z : HomComplex.Cocycle K L n) :
    HomComplex.Cocycle.equivHomShift.symm
        (homComplexAdditiveFunctorCocycle F K L n z) =
      (F.mapHomologicalComplex (.up ℤ)).map
          (HomComplex.Cocycle.equivHomShift.symm z) ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L := by
  ext i
  rw [homComplexCocycleShiftHom_component, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f]
  change F.map ((z : HomComplex.Cochain K L n).v i (i+n) rfl) =
    F.map ((HomComplex.Cocycle.equivHomShift.symm z).f i) ≫
      𝟙 (F.obj (L.X (i+n)))
  exact (congrArg F.map (homComplexCocycleShiftHom_component z i)).symm.trans
    (Category.comp_id _).symm

end Ladic
