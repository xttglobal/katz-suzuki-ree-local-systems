/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtale
public import Mathlib.Algebra.Category.CommAlgCat.Monoidal
public import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- The property of being a faithfully flat étale algebra over the fixed base. -/
def FaithfullyFlatEtaleProperty : ObjectProperty (CommAlgCat.{u} R) :=
  fun A => Algebra.Etale R A ∧ Module.FaithfullyFlat R A

theorem faithfullyFlatEtaleProperty_of_iso {A B : CommAlgCat.{u} R}
    (e : A ≅ B) (h : FaithfullyFlatEtaleProperty R A) : FaithfullyFlatEtaleProperty R B := by
  haveI := h.1
  haveI := h.2
  exact ⟨Algebra.Etale.of_equiv (CommAlgCat.algEquivOfIso e),
    Module.FaithfullyFlat.of_linearEquiv R A (CommAlgCat.algEquivOfIso e).symm.toLinearEquiv⟩

instance faithfullyFlatEtale_initial :
    (FaithfullyFlatEtaleProperty R).IsClosedUnderColimitsOfShape (Discrete.{0} PEmpty) where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    have hi : IsInitial X :=
      (IsColimit.equivOfNatIsoOfIso p.diag.uniqueFromEmpty _ _
        (by exact Cocone.ext (Iso.refl _) (by rintro ⟨⟨⟩⟩))).1 p.isColimit
    exact faithfullyFlatEtaleProperty_of_iso R (CommAlgCat.isInitialSelf.uniqueUpToIso hi)
      ⟨inferInstance, inferInstance⟩

instance faithfullyFlatEtale_binary : (FaithfullyFlatEtaleProperty R).IsClosedUnderBinaryCoproducts where
  colimitsOfShape_le := by
    rintro X ⟨p⟩
    let A := p.diag.obj ⟨WalkingPair.left⟩
    let B := p.diag.obj ⟨WalkingPair.right⟩
    haveI : Algebra.Etale R A := (p.prop_diag_obj ⟨WalkingPair.left⟩).1
    haveI : Algebra.Etale R B := (p.prop_diag_obj ⟨WalkingPair.right⟩).1
    haveI : Module.FaithfullyFlat R A := (p.prop_diag_obj ⟨WalkingPair.left⟩).2
    haveI : Module.FaithfullyFlat R B := (p.prop_diag_obj ⟨WalkingPair.right⟩).2
    haveI : Algebra.Etale R (A ⊗[R] B) := Algebra.Etale.comp R A _
    haveI : Module.FaithfullyFlat R (A ⊗[R] B) := Module.FaithfullyFlat.trans R A _
    let e : X ≅ CommAlgCat.of R (A ⊗[R] B) :=
      (colimit.isoColimitCocone ⟨_, p.isColimit⟩).symm ≪≫
        HasColimit.isoOfNatIso (diagramIsoPair p.diag) ≪≫
          colimit.isoColimitCocone ⟨_, CommAlgCat.binaryCofanIsColimit A B⟩
    exact faithfullyFlatEtaleProperty_of_iso R e.symm ⟨inferInstance, inferInstance⟩

instance faithfullyFlatEtale_finite : (FaithfullyFlatEtaleProperty R).IsClosedUnderFiniteCoproducts :=
  ObjectProperty.IsClosedUnderFiniteCoproducts.mk'

/-- Finite tensor families of faithfully flat étale algebras remain faithfully flat and étale. -/
theorem finite_coproduct_faithfullyFlat_etale {ι : Type u} [Finite ι]
    (A : ι → CommAlgCat.{u} R) (h : ∀ i, FaithfullyFlatEtaleProperty R (A i)) :
    FaithfullyFlatEtaleProperty R (∐ A) :=
  (FaithfullyFlatEtaleProperty R).prop_coproduct h

end Ladic
