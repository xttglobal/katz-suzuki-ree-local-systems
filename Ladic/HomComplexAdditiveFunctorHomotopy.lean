/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexAdditiveFunctorShift

/-! The Homcomplex cohomology-to-homotopy comparison commutes with the
additive-functor map. Its proof uses cocycle representatives and the
homotopy quotient map, including the shift comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CochainComplex HomologicalComplex
universe u u' v
variable {C : Type u} [Category.{v} C] [Preadditive C]
  {D : Type u'} [Category.{v} D] [Preadditive D]
  (F : C ⥤ D) [F.Additive] (K L : CochainComplex C ℤ)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexCohomologyHomAddEquiv_additiveFunctor
    (n : ℤ) (x : HomComplex.CohomologyClass K L n) :
    HomComplex.CohomologyClass.homAddEquiv
        (homComplexAdditiveFunctorCohomologyClass F K L n x) =
      (F.mapHomotopyCategory (.up ℤ)).map
          (HomComplex.CohomologyClass.homAddEquiv x) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map
          (((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app L) := by
  obtain ⟨z, rfl⟩ := HomComplex.CohomologyClass.mk_surjective x
  change (HomotopyCategory.quotient D (.up ℤ)).map
      (HomComplex.Cocycle.equivHomShift.symm
        (homComplexAdditiveFunctorCocycle F K L n z)) =
    (F.mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient C (.up ℤ)).map
          (HomComplex.Cocycle.equivHomShift.symm z)) ≫ _
  rw [homComplexAdditiveFunctorCocycle_shiftHom,
    Functor.map_comp, Functor.mapHomotopyCategory_map]

end Ladic
