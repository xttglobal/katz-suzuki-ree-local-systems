/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleClassicalFiniteFamily
public import Ladic.IndEtaleFiniteSubcover

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Classicality descends from any covering family of ind-étale affine
schemes over Spec R. The family index need not be finite or small. -/
theorem etaleClassical_of_indEtale_cover_family (R : Type u) [CommRing R]
    {K : Type v} (B : K → IndEtaleAlgebra R)
    (hcover : Sieve.ofArrows (fun k => Opposite.op (B k))
      (fun k => (ObjectProperty.homMk (commAlgUnit R (B k).obj) :
        (⟨CommAlgCat.of R R, etale_isIndEtale R R⟩ : IndEtaleAlgebra R) ⟶ B k).op) ∈
      indEtaleAlgebraTopology R (.op ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩))
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (hT : ∀ k, ((etaleToProetale (Spec (.of (B k).obj))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        ((indEtaleProetaleRestriction R (B k).obj (B k).property).obj T)) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T := by
  obtain ⟨L, hL, i, hs⟩ := indEtaleAlgebra_cover_finite_subfamily R B _ hcover
  letI := hL
  exact etaleClassical_of_finite_indEtale_family R (fun l => B (i l)) hs T (fun l => hT (i l))

end Ladic
