/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorFamilyDescent
public import Ladic.EtaleClassicalAffineDescent

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Classicality descends from a finite jointly surjective family of
ind-étale affine covers; no individual member must be surjective. -/
theorem etaleClassical_of_finite_indEtale_family (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R)
    (hs : ∀ x : Spec (.of R), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap R (B k).obj))))
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (hT : ∀ k, ((etaleToProetale (Spec (.of (B k).obj))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        ((indEtaleProetaleRestriction R (B k).obj (B k).property).obj T)) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T := by
  apply (etaleInverseImage_essImage_iff_presentationContinuous R T).mpr
  apply @indEtaleTensorFamily_presentationContinuous_descends R _ K _ B hs
    ((indEtaleAlgebraSheafEquiv R).inverse.obj T)
  intro k
  have h : EtalePresentationContinuous (B k).obj
      ((indEtaleAlgebraSpec (B k).obj).rightOp ⋙
        ((indEtaleProetaleRestriction R (B k).obj (B k).property).obj T).obj) :=
    (etaleInverseImage_essImage_iff_presentationContinuous (B k).obj _).mp (hT k)
  exact @EtalePresentationContinuous.of_iso (B k).obj _ _ _
    (indEtaleProetaleRestrictionAffineIso R (B k).obj (B k).property T) h

end Ladic
