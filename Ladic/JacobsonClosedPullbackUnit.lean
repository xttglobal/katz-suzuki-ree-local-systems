/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationPullbackUnit
public import Ladic.HenselianSplitCover
public import Ladic.SplitCoverQuotientNeighborhood
public import Ladic.SplitCoverStability
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev indEtaleSelf (R : Type u) [CommRing R] : IndEtaleAlgebra R :=
  ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩

noncomputable def indEtaleBaseChangeSelfIso (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] :
    (indEtaleBaseChangeFunctor R S).obj (indEtaleSelf R) ≅ indEtaleSelf S :=
  ObjectProperty.isoMk _ (CommAlgCat.isoMk (Algebra.TensorProduct.rid R S S))

/-- The canonical algebra adjunction unit is invertible at the base ring
for a Jacobson closed subscheme of a split-cover affine scheme. -/
theorem jacobsonClosedNeighborhood_unit_isIso (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) :
    IsIso ((indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app (indEtaleSelf R)) := by
  let H := indEtaleHenselization R (R ⧸ I)
  let e : H.obj ((indEtaleBaseChangeFunctor R (R ⧸ I)).obj (indEtaleSelf R)) ≅
      indEtaleSelf R :=
    H.mapIso (indEtaleBaseChangeSelfIso R (R ⧸ I)) ≪≫
      ObjectProperty.isoMk _ (splitCoverQuotientNeighborhoodIso R hR I hI)
  let η := (indEtaleHenselizationAdjunction R (R ⧸ I)).unit.app (indEtaleSelf R)
  have he : η ≫ e.hom = 𝟙 (indEtaleSelf R) := by
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    change (η ≫ e.hom).hom.hom = (AlgHom.id R R)
    exact (show Subsingleton (R →ₐ[R] R) from inferInstance).elim _ _
  have hη : η = e.inv := (cancel_mono e.hom).mp (he.trans e.inv_hom_id.symm)
  change IsIso η
  rw [hη]
  infer_instance

/-- The canonical inverse-image unit on the dense algebra site is bijective
over the Jacobson closed subscheme. Every geometric hypothesis is discharged
from the split-cover property and the stated Jacobson condition. -/
theorem jacobsonClosedPullback_unit_app_isIso (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) :
    IsIso ((((indEtaleBaseChangeFunctor R (R ⧸ I)).op.sheafAdjunctionContinuous
      (Type (u + 1)) (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology (R ⧸ I))).unit.app
        ((indEtaleAlgebraSheafEquiv R).inverse.obj F)).hom.app (op (.op (indEtaleSelf R)))) := by
  haveI := jacobsonClosedNeighborhood_unit_isIso R hR I hI
  apply indEtalePullback_unit_app_isIso
  exact splitWeaklyEtaleCovers_of_ringEquiv
    (Algebra.TensorProduct.rid R (R ⧸ I) (R ⧸ I)).symm.toRingEquiv
    (splitCovers_quotient_of_le_jacobson R hR I hI)

end Ladic
