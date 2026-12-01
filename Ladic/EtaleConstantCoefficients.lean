/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleProetaleSite
public import Ladic.DiscreteCoefficientConstant
public import Mathlib.Algebra.Category.Ring.Colimits

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u})

local instance : HasColimitsOfSize.{u, u + 1} RingCat.{u + 1} :=
  hasColimitsOfSizeShrink.{u, u + 1, u + 1, u + 1} RingCat.{u + 1}

instance etaleRingPushforward_isRightAdjoint :
    ((etaleToProetale X).sheafPushforwardContinuous RingCat.{u + 1}
      (smallEtaleTopology X) (ProEt.topology X)).IsRightAdjoint := by
  haveI (F : X.Etaleᵒᵖ ⥤ RingCat.{u + 1}) : (etaleToProetale X).op.HasLeftKanExtension F :=
    inferInstance
  exact (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (etaleToProetale X) RingCat.{u + 1} (smallEtaleTopology X) (ProEt.topology X)).isRightAdjoint

/-- Direct image for the small-site inclusion, on ring sheaves. -/
noncomputable def etaleRingPushforward :
    Sheaf (ProEt.topology X) RingCat.{u + 1} ⥤ Sheaf (smallEtaleTopology X) RingCat.{u + 1} :=
  (etaleToProetale X).sheafPushforwardContinuous RingCat.{u + 1}
    (smallEtaleTopology X) (ProEt.topology X)

/-- Inverse image on ring sheaves, constructed without an adjoint-existence hypothesis. -/
noncomputable def etaleRingPullback :
    Sheaf (smallEtaleTopology X) RingCat.{u + 1} ⥤ Sheaf (ProEt.topology X) RingCat.{u + 1} :=
  (etaleToProetale X).sheafPullback RingCat.{u + 1}
    (smallEtaleTopology X) (ProEt.topology X)

noncomputable def etaleRingAdjunction : etaleRingPullback X ⊣ etaleRingPushforward X :=
  (etaleToProetale X).sheafAdjunctionContinuous RingCat.{u + 1}
    (smallEtaleTopology X) (ProEt.topology X)

/-- Inverse image preserves constant ring sheaves, naturally in the coefficient ring. -/
noncomputable def etalePullbackConstantIso :
    constantSheaf (smallEtaleTopology X) RingCat.{u + 1} ⋙ etaleRingPullback X ≅
      constantSheaf (ProEt.topology X) RingCat.{u + 1} :=
  ((constantSheafAdj (smallEtaleTopology X) RingCat.{u + 1}
    (terminalIsTerminal (C := X.Etale))).comp (etaleRingAdjunction X)).leftAdjointUniq
      (constantSheafAdj (ProEt.topology X) RingCat.{u + 1}
        (isLimitOfHasTerminalOfPreservesLimit (etaleToProetale X)))

/-- Continuous discrete coefficients are inverse images of classical étale constant rings. -/
noncomputable def etaleDiscreteCoefficientIso (K : Type (u + 1)) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] [DiscreteTopology K] :
    (etaleRingPullback X).obj
      ((constantSheaf (smallEtaleTopology X) RingCat.{u + 1}).obj (RingCat.of K)) ≅
        coefficientRing X K :=
  (etalePullbackConstantIso X).app (RingCat.of K) ≪≫ discreteCoefficientConstantIso X K

end Ladic
