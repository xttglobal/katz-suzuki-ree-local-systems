/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleCoreflection
public import Ladic.IndEtaleBaseChange
public import Mathlib.CategoryTheory.Adjunction.Restrict

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Tensor-product base change on the full subcategories of ind-étale algebras. -/
def indEtaleBaseChangeFunctor : IndEtaleAlgebra R ⥤ IndEtaleAlgebra S where
  obj A := ⟨(commAlgBaseChange R S).obj A.obj, indEtale_baseChange R A.obj S A.property⟩
  map f := ObjectProperty.homMk ((commAlgBaseChange R S).map f.hom)
  map_id A := by
    apply ObjectProperty.hom_ext
    exact (commAlgBaseChange R S).map_id A.obj
  map_comp f g := by
    apply ObjectProperty.hom_ext
    exact (commAlgBaseChange R S).map_comp f.hom g.hom

/-- Bhatt–Scholze, Definition 2.2.10: henselization is the neighborhood
colimit of the underlying R-algebra. -/
noncomputable def indEtaleHenselization : IndEtaleAlgebra S ⥤ IndEtaleAlgebra R :=
  indEtaleAlgebraInclusion S ⋙ commAlgRestrict R S ⋙ indEtaleCoreflection R

/-- The constructed henselization is right adjoint to ind-étale base change. -/
noncomputable def indEtaleHenselizationAdjunction :
    indEtaleBaseChangeFunctor R S ⊣ indEtaleHenselization R S := by
  let adj := (indEtaleCoreflectionAdjunction R).comp (commAlgBaseChangeAdjunction R S)
  exact adj.restrictFullyFaithful
    (iC := 𝟭 (IndEtaleAlgebra R)) (iD := indEtaleAlgebraInclusion S)
    (L := indEtaleBaseChangeFunctor R S) (R := indEtaleHenselization R S)
    (Functor.FullyFaithful.ofFullyFaithful _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

end Ladic
