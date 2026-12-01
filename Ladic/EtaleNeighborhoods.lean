/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleCoequalizingQuotient
public import Mathlib.Algebra.Category.CommAlgCat.FiniteType
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Filtered.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

abbrev EtaleAlgebra := ObjectProperty.FullSubcategory
  (fun A : CommAlgCat.{u} R => Algebra.Etale R A)

instance etaleAlgebra_etale (A : EtaleAlgebra R) : Algebra.Etale R A.obj := A.property

abbrev etaleAlgebraInclusion : EtaleAlgebra R ⥤ CommAlgCat.{u} R :=
  ObjectProperty.ι (fun A : CommAlgCat.{u} R => Algebra.Etale R A)

instance etaleAlgebra_essentiallySmall : EssentiallySmall.{u} (EtaleAlgebra R) := by
  let h : (fun A : CommAlgCat.{u} R => Algebra.Etale R A) ≤
      (fun A : CommAlgCat.{u} R => Algebra.FiniteType R A) := fun A hA => by
    haveI := hA
    infer_instance
  exact essentiallySmall_of_fully_faithful (ObjectProperty.ιOfLE h)

variable (S : Type u) [CommRing S] [Algebra R S]

/-- étale R-algebras equipped with an R-algebra map to S. -/
abbrev EtaleNeighborhood := CostructuredArrow (etaleAlgebraInclusion R) (CommAlgCat.of R S)

instance etaleNeighborhood_essentiallySmall : EssentiallySmall.{u} (EtaleNeighborhood R S) :=
  inferInstanceAs (EssentiallySmall.{u}
    (CostructuredArrow (etaleAlgebraInclusion R) (CommAlgCat.of R S)))

instance etaleNeighborhood_nonempty : Nonempty (EtaleNeighborhood R S) :=
  ⟨CostructuredArrow.mk (Y := ⟨CommAlgCat.of R R, inferInstance⟩)
    (CommAlgCat.ofHom (Algebra.ofId R S))⟩

/-- The neighborhood category is filtered: tensor products combine objects,
and étale coequalizing quotients combine parallel arrows. -/
instance etaleNeighborhood_isFiltered : IsFiltered (EtaleNeighborhood R S) where
  cocone_objs A B := by
    haveI : Algebra.Etale R (A.left.obj ⊗[R] B.left.obj) :=
      Algebra.Etale.comp R A.left.obj _
    let p := Algebra.TensorProduct.lift A.hom.hom B.hom.hom (fun _ _ => Commute.all _ _)
    let Z : EtaleNeighborhood R S := CostructuredArrow.mk
      (Y := ⟨CommAlgCat.of R (A.left.obj ⊗[R] B.left.obj), inferInstance⟩)
      (CommAlgCat.ofHom p)
    refine ⟨Z, CostructuredArrow.homMk
      (ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeLeft)) ?_,
      CostructuredArrow.homMk
      (ObjectProperty.homMk (CommAlgCat.ofHom Algebra.TensorProduct.includeRight)) ?_, trivial⟩
    · exact CommAlgCat.hom_ext
        (Algebra.TensorProduct.lift_comp_includeLeft A.hom.hom B.hom.hom
          (fun _ _ => Commute.all _ _))
    · exact CommAlgCat.hom_ext
        (Algebra.TensorProduct.lift_comp_includeRight A.hom.hom B.hom.hom
          (fun _ _ => Commute.all _ _))
  cocone_maps {A B} f g := by
    have hf : B.hom.hom.comp f.left.hom.hom = A.hom.hom :=
      congrArg CommAlgCat.Hom.hom (CostructuredArrow.w f)
    have hg : B.hom.hom.comp g.left.hom.hom = A.hom.hom :=
      congrArg CommAlgCat.Hom.hom (CostructuredArrow.w g)
    obtain ⟨I, hI, heq, hker⟩ := unramified_coequalizing_quotient R A.left.obj B.left.obj S
      f.left.hom.hom g.left.hom.hom B.hom.hom (hf.trans hg.symm)
    haveI := hI
    haveI : Algebra.Etale R (B.left.obj ⧸ I) := Algebra.Etale.comp R B.left.obj _
    let q := Ideal.Quotient.mkₐ R I
    let p := Ideal.Quotient.liftₐ I B.hom.hom (fun _ hb => hker hb)
    let Z : EtaleNeighborhood R S := CostructuredArrow.mk
      (Y := ⟨CommAlgCat.of R (B.left.obj ⧸ I), inferInstance⟩) (CommAlgCat.ofHom p)
    let t : B ⟶ Z := CostructuredArrow.homMk
      (ObjectProperty.homMk (CommAlgCat.ofHom q))
      (CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp I B.hom.hom (fun _ hb => hker hb)))
    refine ⟨Z, t, ?_⟩
    apply CostructuredArrow.hom_ext
    apply ObjectProperty.hom_ext
    exact CommAlgCat.hom_ext heq

end Ladic
