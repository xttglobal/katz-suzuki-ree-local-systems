/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleHomRestriction
public import Ladic.DiscreteLisseUnderlying
public import Ladic.LargeSetSheafPullback

@[expose] public section
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Inverse image on set sheaves preserves finite limits. -/
noncomputable instance etaleSetPullback_preservesFiniteLimits (X : Scheme.{u}) :
    PreservesFiniteLimits ((etaleToProetale X).sheafPullback (Type (u + 1))
      (smallEtaleTopology X) (ProEt.topology X)) := by
  haveI := largeSetLan_preservesFiniteLimits.{u + 1, u} (etaleToProetale X)
  exact Functor.sheafPullbackConstruction.preservesFiniteLimits _ _ _ _

/-- The classical set-sheaf counit is invertible on the Cartesian product of
two classical objects. -/
theorem etaleSetCounit_tensor_isIso (R : Type u) [CommRing R]
    (T V : Sheaf (ProEt.topology (Spec (.of R))) (Type (u + 1)))
    (hT : ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage T)
    (hV : ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage V) :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app (T ⊗ V)) := by
  haveI := (etaleInverseImage_counit_isIso_iff R T).mpr hT
  haveI := (etaleInverseImage_counit_isIso_iff R V).mpr hV
  exact natTrans_isIso_at_tensor _ T V

/-- If the underlying set sheaf of a discrete-coefficient module over Spec R
is classical, its module adjunction counit is invertible. This lifts module
operations. -/
theorem etaleModuleCounit_isIso_of_underlying_classical (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [DiscreteTopology K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K))
    (hM : ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        ((moduleUnderlyingSet.{u + 1, u} (coefficientRing (Spec (.of R)) K)).obj M)) :
    IsIso ((etaleModuleAdjunction (Spec (.of R)) K).counit.app M) := by
  let X := Spec (.of R)
  let U := moduleUnderlyingSet.{u + 1, u} (coefficientRing X K)
  let B := (sheafCompose (ProEt.topology X) (forget RingCat.{u + 1})).obj (coefficientRing X K)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology X) (ProEt.topology X)
  have hB : ((etaleToProetale X).sheafPullback (Type (u + 1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage B := etaleClassical_of_isConstant X B
    (Sheaf.isConstant_of_iso _ (coefficientUnderlyingSetIso X K ≪≫
      (proetaleDiscreteSetConstantIso X K).symm))
  haveI : IsIso (A.counit.app (U.obj M)) :=
    (etaleInverseImage_counit_isIso_iff R _).mpr hM
  haveI : IsIso (A.counit.app (U.obj M ⊗ U.obj M)) :=
    etaleSetCounit_tensor_isIso R _ _ hM hM
  haveI : IsIso (A.counit.app (B ⊗ U.obj M)) :=
    etaleSetCounit_tensor_isIso R _ _ hB hM
  apply counit_isIso_of_map_bijective (etaleModuleAdjunction X K) M
  intro N
  exact modulePushforward_map_bijective.{u + 1, u} (etaleToProetale X)
    (etaleCoefficientMap X K) M N
    (map_bijective_of_counit_isIso A (U.obj M) (U.obj N))
    (map_bijective_of_counit_isIso A (U.obj M ⊗ U.obj M) (U.obj N)).1
    (map_bijective_of_counit_isIso A (B ⊗ U.obj M) (U.obj N)).1

/-- Every discrete lisse module over an affine base is recovered by its module
inverse-image counit. Finite-rank trivialization descent is separate. -/
theorem etaleModuleCounit_isIso_of_discreteLisse (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [DiscreteTopology K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K))
    {r : ℕ} (h : IsLisseOfRank M r) :
    IsIso ((etaleModuleAdjunction (Spec (.of R)) K).counit.app M) :=
  etaleModuleCounit_isIso_of_underlying_classical R K M
    (etaleClassical_of_discreteLisse R K M h)

/-- Module inverse image recovers a discrete lisse module over Spec R from
its direct image, with no placeholder antecedent. -/
noncomputable def discreteLisseModuleDescentIso (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [DiscreteTopology K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K))
    {r : ℕ} (h : IsLisseOfRank M r) :
    (etaleModulePullback (Spec (.of R)) K).obj
      ((etaleModulePushforward (Spec (.of R)) K).obj M) ≅ M := by
  haveI := etaleModuleCounit_isIso_of_discreteLisse R K M h
  exact asIso ((etaleModuleAdjunction (Spec (.of R)) K).counit.app M)

end Ladic
