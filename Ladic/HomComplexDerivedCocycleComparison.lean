/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HomComplexDerivedNaturality

/-! Evaluate the K-injective Homcomplex localization comparison on a
cocycle. The resulting shifted derived morphism is the localization of
its shifted complex morphism, followed by the localization shift
comparison. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits CategoryTheory.Abelian CochainComplex HomologicalComplex
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory C]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem homComplexDerivedHomAddEquiv_cocycle
    (K L : CochainComplex C ℤ) [L.IsKInjective]
    (n : ℤ) (z : HomComplex.Cocycle K L n) :
    homComplexDerivedHomAddEquiv K L n
        ((HomComplex.homologyAddEquiv K L n).symm
          (HomComplex.CohomologyClass.mk z)) =
      DerivedCategory.Q.map (HomComplex.Cocycle.equivHomShift.symm z) ≫
        (DerivedCategory.Q.commShiftIso n).hom.app L := by
  change (DerivedCategory.quotientCompQhIso C).inv.app K ≫
      DerivedCategory.Qh.map (HomComplex.CohomologyClass.homAddEquiv
        (HomComplex.homologyAddEquiv K L n
          ((HomComplex.homologyAddEquiv K L n).symm
            (HomComplex.CohomologyClass.mk z)))) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app (L⟦n⟧) ≫
      (DerivedCategory.Q.commShiftIso n).hom.app L = _
  rw [AddEquiv.apply_symm_apply]
  let f := HomComplex.Cocycle.equivHomShift.symm z
  change (DerivedCategory.quotientCompQhIso C).inv.app K ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app (L⟦n⟧) ≫ _ = _
  have ht : (DerivedCategory.quotientCompQhIso C).inv.app K ≫
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map f) ≫
      (DerivedCategory.quotientCompQhIso C).hom.app (L⟦n⟧) =
      DerivedCategory.Q.map f := by
    have h := (DerivedCategory.quotientCompQhIso C).hom.naturality f
    exact (congrArg (fun q => (DerivedCategory.quotientCompQhIso C).inv.app K ≫ q)
      h).trans (Iso.inv_hom_id_app_assoc
        (DerivedCategory.quotientCompQhIso C) K (DerivedCategory.Q.map f))
  simpa only [Category.assoc] using
    congrArg (fun q => q ≫ (DerivedCategory.Q.commShiftIso n).hom.app L) ht

end Ladic
