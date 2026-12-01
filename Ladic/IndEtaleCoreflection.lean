/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraBasic
public import Ladic.IndEtaleNeighborhoodUniversal
public import Mathlib.CategoryTheory.Adjunction.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- The neighborhood formula in Bhatt–Scholze, Definition 2.2.10. -/
noncomputable def indEtaleCoreflectionObj (B : CommAlgCat.{u} R) : IndEtaleAlgebra R :=
  ⟨etaleNeighborhoodColimit R B, etaleNeighborhoodColimit_isIndEtale R B⟩

noncomputable def indEtaleCoreflectionHomEquiv (A : IndEtaleAlgebra R)
    (B : CommAlgCat.{u} R) :
    (A.obj ⟶ B) ≃ (A ⟶ indEtaleCoreflectionObj R B) := by
  let e := Equiv.ofBijective (fun f : A.obj ⟶ etaleNeighborhoodColimit R B =>
    f ≫ etaleNeighborhoodEvaluation R B)
    (indEtaleNeighborhoodEvaluation_bijective R B A.obj A.property)
  exact
    { toFun := fun f => ObjectProperty.homMk (e.symm f)
      invFun := fun f => e f.hom
      left_inv := fun f => e.apply_symm_apply f
      right_inv := fun f => ObjectProperty.hom_ext _ (e.symm_apply_apply f.hom) }

theorem indEtaleCoreflectionHomEquiv_fac (A : IndEtaleAlgebra R)
    (B : CommAlgCat.{u} R) (f : A.obj ⟶ B) :
    (indEtaleCoreflectionHomEquiv R A B f).hom ≫ etaleNeighborhoodEvaluation R B = f :=
  (indEtaleCoreflectionHomEquiv R A B).symm_apply_apply f

theorem indEtaleCoreflectionHomEquiv_natural (A' A : IndEtaleAlgebra R)
    (B : CommAlgCat.{u} R) (f : A' ⟶ A) (g : A.obj ⟶ B) :
    indEtaleCoreflectionHomEquiv R A' B (f.hom ≫ g) =
      f ≫ indEtaleCoreflectionHomEquiv R A B g := by
  apply ObjectProperty.hom_ext
  apply (indEtaleNeighborhoodEvaluation_bijective R B A'.obj A'.property).injective
  exact (indEtaleCoreflectionHomEquiv_fac R A' B (f.hom ≫ g)).trans
    ((Category.assoc _ _ _).trans
      (congrArg (f.hom ≫ ·) (indEtaleCoreflectionHomEquiv_fac R A B g))).symm

/-- Every commutative algebra has an ind-étale coreflection over its base. -/
noncomputable def indEtaleCoreflection : CommAlgCat.{u} R ⥤ IndEtaleAlgebra R :=
  Adjunction.rightAdjointOfEquiv (F := indEtaleAlgebraInclusion R)
    (indEtaleCoreflectionHomEquiv R) (indEtaleCoreflectionHomEquiv_natural R)

noncomputable def indEtaleCoreflectionAdjunction :
    indEtaleAlgebraInclusion R ⊣ indEtaleCoreflection R :=
  Adjunction.adjunctionOfEquivRight (F := indEtaleAlgebraInclusion R)
    (indEtaleCoreflectionHomEquiv R) (indEtaleCoreflectionHomEquiv_natural R)

end Ladic
