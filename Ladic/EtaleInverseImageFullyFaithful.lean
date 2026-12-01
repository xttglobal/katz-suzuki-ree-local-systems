/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanHomIso

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The comparison isomorphism carries the adjunction unit. -/
theorem etaleKanInverseImageIso_unit (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    etaleKanProetaleHomEquiv R S _ (etaleKanInverseImageIso R S).hom =
      (Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
        (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).unit.app S := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  change etaleKanProetaleHomEquiv R S _
    ((etaleKanProetaleHomEquiv R S _).symm (A.homEquiv S _ (𝟙 _))) = A.unit.app S
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_id]

/-- Over an affine base, the inverse-image unit is invertible for every
sheaf, the full-faithfulness part of BS Lemma 5.1.2. -/
instance etaleInverseImage_unit_isIso (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1))) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).unit.app S) := by
  rw [← etaleKanInverseImageIso_unit R S]
  exact etaleKanProetaleHomEquiv_isIso R S _ (etaleKanInverseImageIso R S).hom

noncomputable def etaleInverseImageFullyFaithful (R : Type u) [CommRing R] :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).FullyFaithful := by
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)
  haveI : IsIso A.unit := NatIso.isIso_of_isIso_app _
  exact A.fullyFaithfulLOfIsIsoUnit

instance etaleInverseImage_full (R : Type u) [CommRing R] :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).Full :=
  (etaleInverseImageFullyFaithful R).full

instance etaleInverseImage_faithful (R : Type u) [CommRing R] :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).Faithful :=
  (etaleInverseImageFullyFaithful R).faithful

/-- Classicality is equivalent to invertibility of the counit, as following BS
Definition 5.1.3. This is not yet its filtered-continuity criterion. -/
theorem etaleInverseImage_counit_isIso_iff (R : Type u) [CommRing R]
    (T : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1))) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app T) ↔
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T :=
  Adjunction.isIso_counit_app_iff_mem_essImage _

end Ladic
