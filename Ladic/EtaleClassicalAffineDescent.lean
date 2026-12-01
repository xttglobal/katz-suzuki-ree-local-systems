/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleTensorDescent
public import Ladic.IndEtaleProetaleRestriction
public import Ladic.EtaleClassicalCriterion

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Classicality descends from a faithfully flat ind-étale affine cover,
the affine single-cover case of BS Lemma 5.1.4. -/
theorem etaleClassical_of_indEtale_faithfullyFlat (R B : Type u)
    [CommRing R] [CommRing B] [Algebra R B] (hB : IsIndEtale R B)
    (hf : (algebraMap R B).FaithfullyFlat)
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (hT : ((etaleToProetale (Spec (.of B))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        ((indEtaleProetaleRestriction R B hB).obj T)) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T := by
  apply (etaleInverseImage_essImage_iff_presentationContinuous R T).mpr
  have h : EtalePresentationContinuous B
      ((indEtaleAlgebraSpec B).rightOp ⋙
        ((indEtaleProetaleRestriction R B hB).obj T).obj) :=
    (etaleInverseImage_essImage_iff_presentationContinuous B _).mp hT
  have h' : EtalePresentationContinuous B
      (indEtaleAlgebraRestrict R B hB ⋙ (indEtaleAlgebraSpec R).rightOp ⋙ T.obj) :=
    @EtalePresentationContinuous.of_iso B _ _ _
      (indEtaleProetaleRestrictionAffineIso R B hB T) h
  exact @indEtaleTensor_presentationContinuous_descends R B _ _ _ hB hf
    ((indEtaleAlgebraSheafEquiv R).inverse.obj T) h'

end Ladic
