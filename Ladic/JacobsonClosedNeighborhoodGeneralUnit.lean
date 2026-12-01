/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverRestrictedQuotientLifting
public import Ladic.IndEtaleCoefficientBaseChangeMap
public import Mathlib.RingTheory.TensorProduct.Quotient

@[expose] public section
open CategoryTheory
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical henselization unit is invertible at every split ind-etale
algebra whose extended closed ideal is Jacobson. This permits localizing
near the closed locus without changing the ambient base scheme. -/
theorem jacobsonClosedNeighborhood_general_unit_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥) :
    IsIso ((indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app A) := by
  let J := I.map (algebraMap R A.obj)
  let B := (indEtaleBaseChangeFunctor R (R ⧸ I)).obj A
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R (R ⧸ I))
  let T := (indEtaleHenselization R (R ⧸ I)).obj B
  let η := (indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app A
  let q := Ideal.Quotient.mkₐ R J
  let e : (A.obj ⧸ J) ≃ₐ[R] B.obj :=
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A.obj I).restrictScalars R
  let ev := (etaleNeighborhoodEvaluation R B.obj).hom
  have hη (a : A.obj) : ev (η.hom.hom a) = e (q a) :=
    indEtaleHenselization_unit_evaluation R (R ⧸ I) A a
  obtain ⟨r, hr⟩ := (splitCover_restricted_quotient_postcomp_bijective
    R A.obj hA J hI T.obj T.property).surjective (e.symm.toAlgHom.comp ev)
  have hleft : r.comp η.hom.hom = AlgHom.id R A.obj := by
    apply (splitCover_restricted_quotient_postcomp_bijective
      R A.obj hA J hI A.obj A.property).injective
    apply AlgHom.ext
    intro a
    change q (r (η.hom.hom a)) = q a
    have hx := congrArg (fun f : T.obj →ₐ[R] A.obj ⧸ J => f (η.hom.hom a)) hr
    change q (r (η.hom.hom a)) = e.symm (ev (η.hom.hom a)) at hx
    exact hx.trans ((congrArg e.symm (hη a)).trans (e.symm_apply_apply (q a)))
  have hright : η.hom.hom.comp r = AlgHom.id R T.obj := by
    apply (indEtaleNeighborhoodEvaluation_algHom_bijective R B.obj T.obj T.property).injective
    apply AlgHom.ext
    intro x
    change ev (η.hom.hom (r x)) = ev x
    have hx := congrArg (fun f : T.obj →ₐ[R] A.obj ⧸ J => f x) hr
    change q (r x) = e.symm (ev x) at hx
    exact (hη (r x)).trans ((congrArg e hx).trans (e.apply_symm_apply (ev x)))
  let eCat : A ≅ T :=
    { hom := η
      inv := ObjectProperty.homMk (CommAlgCat.ofHom r)
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact CommAlgCat.hom_ext hleft
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact CommAlgCat.hom_ext hright }
  exact eCat.isIso_hom

end Ladic
