/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraSpecBasic
public import Ladic.IndEtaleAffineSubsite
public import Ladic.CommAlgSpecReflection
public import Ladic.IndEtaleCoreflection

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Spectrum lands in the ind-étale affine full subcategory. -/
noncomputable def indEtaleAlgebraSpecToAffine (R : Type u) [CommRing R] :
    (IndEtaleAlgebra R)ᵒᵖ ⥤ IndEtaleAffineSite R :=
  ObjectProperty.lift _ (indEtaleAlgebraSpec R) (fun A =>
    ⟨A.unop.obj, inferInstance, inferInstance, A.unop.property, ⟨Iso.refl _⟩⟩)

instance indEtaleAlgebraSpecToAffine_isEquivalence (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpecToAffine R).IsEquivalence := by
  haveI : (indEtaleAlgebraSpecToAffine R).Full := by
    unfold indEtaleAlgebraSpecToAffine
    infer_instance
  haveI : (indEtaleAlgebraSpecToAffine R).Faithful := by
    unfold indEtaleAlgebraSpecToAffine
    infer_instance
  haveI : (indEtaleAlgebraSpecToAffine R).EssSurj := ⟨fun U => by
    obtain ⟨B, hB, hRB, hi, ⟨e⟩⟩ := U.property
    letI := hB
    letI := hRB
    refine ⟨Opposite.op (⟨CommAlgCat.of R B, hi⟩ : IndEtaleAlgebra R), ⟨?_⟩⟩
    exact ObjectProperty.isoMk _ e.symm⟩
  exact {}

/-- Affine duality restricted to ind-étale objects over Spec(R). -/
noncomputable def indEtaleAlgebraAffineEquiv (R : Type u) [CommRing R] :
    (IndEtaleAlgebra R)ᵒᵖ ≌ IndEtaleAffineSite R :=
  (indEtaleAlgebraSpecToAffine R).asEquivalence

end Ladic
