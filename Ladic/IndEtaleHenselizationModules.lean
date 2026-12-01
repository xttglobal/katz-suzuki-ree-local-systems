/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RingedAdjointSheafPullback
public import Ladic.HenselizationCoefficientSheafification
public import Ladic.HenselizationQuotientFullyFaithful
public import Ladic.IndEtaleSpecBaseChange

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The continuous coefficient sheaf restricted to the dense ind-etale
affine site. -/
noncomputable def indEtaleCoefficientRing (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    Sheaf (indEtaleAlgebraTopology R) RingCat.{u + 1} := by
  haveI : (indEtaleAlgebraSpec R).IsContinuous
      (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R))) := by
    unfold indEtaleAlgebraTopology
    infer_instance
  exact ((indEtaleAlgebraSpec R).sheafPushforwardContinuous RingCat.{u + 1}
    (indEtaleAlgebraTopology R) (ProEt.topology (Spec (.of R)))).obj
      (coefficientRing (Spec (.of R)) K)

variable (R : Type u) [CommRing R] (I : Ideal R)
  (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]

noncomputable def indEtaleHenselizationCoefficientMap :
    (indEtaleHenselization R (R ⧸ I)).op.op ⋙ (indEtaleCoefficientRing R K).obj ⟶
      (indEtaleCoefficientRing (R ⧸ I) K).obj :=
  henselizationCoefficientComparison R (R ⧸ I) K

instance indEtaleHenselizationCoefficientMap_locallyInjective :
    Presheaf.IsLocallyInjective (indEtaleAlgebraTopology (R ⧸ I))
      (indEtaleHenselizationCoefficientMap R I K) := by
  let τ := henselizationCoefficientComparison R (R ⧸ I) K
  have h := (indEtaleAlgebraTopology (R ⧸ I)).W_iff τ
  exact (h.mpr (henselizationCoefficientComparison_sheafification_isIso R I K)).isLocallyInjective

instance indEtaleHenselizationCoefficientMap_locallySurjective :
    Presheaf.IsLocallySurjective (indEtaleAlgebraTopology (R ⧸ I))
      (indEtaleHenselizationCoefficientMap R I K) := by
  let τ := henselizationCoefficientComparison R (R ⧸ I) K
  have h := (indEtaleAlgebraTopology (R ⧸ I)).W_iff τ
  exact (h.mpr (henselizationCoefficientComparison_sheafification_isIso R I K)).isLocallySurjective

/-- The direct-image coefficient map uses the specified algebra adjunction
and the canonical evaluation map on each henselization. -/
noncomputable def indEtaleClosedCoefficientBaseChange :
    indEtaleCoefficientRing R K ⟶
      ((indEtaleBaseChangeFunctor R (R ⧸ I)).op.sheafPushforwardContinuous RingCat.{u + 1}
        (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology (R ⧸ I))).obj
          (indEtaleCoefficientRing (R ⧸ I) K) :=
  ringedAdjointSheafRingMap (indEtaleHenselizationAdjunction R (R ⧸ I)).op
    (indEtaleCoefficientRing R K) (indEtaleCoefficientRing (R ⧸ I) K)
      (indEtaleHenselizationCoefficientMap R I K)

noncomputable def indEtaleHenselizationModulePullback :
    SheafOfModules.{u + 1} (indEtaleCoefficientRing R K) ⥤
      SheafOfModules.{u + 1} (indEtaleCoefficientRing (R ⧸ I) K) :=
  ringedAdjointSheafPullback.{u + 1,u,u + 1,u,u + 1,u + 1} (indEtaleHenselizationAdjunction R (R ⧸ I)).op
    (indEtaleCoefficientRing R K) (indEtaleCoefficientRing (R ⧸ I) K)
      (indEtaleHenselizationCoefficientMap R I K)

/-- Module inverse image: this is an adjunction to the canonical
coefficient direct image, with locally bijective scalar descent discharged. -/
noncomputable def indEtaleHenselizationModuleAdjunction :
    indEtaleHenselizationModulePullback R I K ⊣
      SheafOfModules.pushforward.{u + 1} (indEtaleClosedCoefficientBaseChange R I K) :=
  ringedAdjointSheafAdjunction.{u + 1,u,u + 1,u,u + 1,u + 1} (indEtaleHenselizationAdjunction R (R ⧸ I)).op
    (indEtaleCoefficientRing R K) (indEtaleCoefficientRing (R ⧸ I) K)
      (indEtaleHenselizationCoefficientMap R I K)

/-- For T1 continuous coefficients, forgetting the module structure of
inverse image gives henselization followed by additive sheafification. -/
noncomputable def indEtaleHenselizationModuleForgetIso :
    indEtaleHenselizationModulePullback R I K ⋙
      SheafOfModules.toSheaf.{u + 1} (indEtaleCoefficientRing (R ⧸ I) K) ≅
    SheafOfModules.toSheaf.{u + 1} (indEtaleCoefficientRing R K) ⋙
      sheafToPresheaf (indEtaleAlgebraTopology R) Ab.{u + 1} ⋙
        (Functor.whiskeringLeft _ _ Ab.{u + 1}).obj (indEtaleHenselization R (R ⧸ I)).op.op ⋙
          presheafToSheaf (indEtaleAlgebraTopology (R ⧸ I)) Ab.{u + 1} :=
  ringedAdjointSheafPullbackForgetIso.{u + 1,u,u + 1,u,u + 1,u + 1} (indEtaleHenselizationAdjunction R (R ⧸ I)).op
    (indEtaleCoefficientRing R K) (indEtaleCoefficientRing (R ⧸ I) K)
      (indEtaleHenselizationCoefficientMap R I K)

end Ladic
