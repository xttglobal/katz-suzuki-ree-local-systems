/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DiscreteFiniteFreeSet
public import Ladic.ProetaleSliceUnderlyingSet
public import Ladic.EtaleClassicalLocallyConstant

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A discrete lisse module has a locally constant underlying set sheaf, using
exactly the pro-étale trivializing cover in `IsLisseOfRank`. -/
theorem isLisseOfRank_underlying_locallyConstant {X : Scheme.{u}}
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [DiscreteTopology K] (M : SheafOfModules.{u + 1} (coefficientRing X K))
    {r : ℕ} (h : IsLisseOfRank M r) :
    IsProetaleLocallyConstant ((moduleUnderlyingSet.{u + 1, u} (coefficientRing X K)).obj M) := by
  obtain ⟨I, U, hc, ht⟩ := h
  refine ⟨I, U, hc, fun i => ?_⟩
  obtain ⟨e⟩ := ht i
  let t := proetaleSliceModuleUnderlyingIso (U i) K M ≪≫
    (proetaleSliceUnderlyingSet (U i) K).mapIso e ≪≫
      proetaleSliceFiniteFreeUnderlyingIso (U i) K r
  exact Sheaf.isConstant_of_iso _ (t ≪≫ discreteFiniteFreeUnderlyingConstantIso (U i).left K r)

/-- Over an affine base the underlying set sheaf of every discrete lisse module
belongs to the étale inverse-image essential image (BS 5.1.5, set step). -/
theorem etaleClassical_of_discreteLisse (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [DiscreteTopology K]
    (M : SheafOfModules.{u + 1} (coefficientRing (Spec (.of R)) K))
    {r : ℕ} (h : IsLisseOfRank M r) :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        ((moduleUnderlyingSet.{u + 1, u} (coefficientRing (Spec (.of R)) K)).obj M) :=
  etaleClassical_of_proetaleLocallyConstant R _
    (isLisseOfRank_underlying_locallyConstant K M h)

end Ladic
