/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientJacobsonBoundaryComparison
public import Ladic.CoefficientBoundaryOpenSections
public import Ladic.IndEtaleClosedNeighborhoodCover
public import Ladic.IndEtaleLocalIsoDetection

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Closed/open localization for continuous-coefficient module sheaves on
an affine scheme, for a finitely generated closed ideal and T1
coefficients. The comparison is the canonical map from the constructed
boundary cokernel to geometric closed pushforward of inverse image. -/
theorem largeCoefficientClosedBoundaryComparison_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    IsIso ((largeCoefficientClosedBoundaryComparison K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).app M) := by
  let κ := (largeCoefficientClosedBoundaryComparison K
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).app M
  let Q := SheafOfModules.toSheaf (largeCoefficientRing (Spec (.of R)) K) ⋙
    sheafCompose (ProEt.topology (Spec (.of R))) (forget Ab.{u + 1}) ⋙
      (indEtaleAlgebraSheafEquiv R).inverse
  haveI : IsIso (Q.map κ) := by
    apply indEtaleSheaf_isIso_of_bijective_cover_splitObjects R
    intro A hA
    obtain ⟨ι, hι, B, f, hf, hb⟩ := indEtale_closedNeighborhood_cover R I hI A hA
    refine ⟨ι, hι, B, f, hf, ?_⟩
    intro k
    rcases hb k with ⟨hB, hJ⟩ | hJ
    · haveI := largeCoefficientJacobson_boundaryComparison_app_isIso R I (B k) hB hJ K M
      exact ConcreteCategory.bijective_of_isIso
        (κ.val.app (op ((indEtaleAlgebraSpec R).obj (.op (B k)))))
    · haveI := largeCoefficientClosedBoundaryComparison_unitIdeal_app_isIso R I (B k) hJ K M
      exact ConcreteCategory.bijective_of_isIso
        (κ.val.app (op ((indEtaleAlgebraSpec R).obj (.op (B k)))))
  exact (isIso_iff_of_reflects_iso κ Q).mp inferInstance

/-- Natural closed-boundary identification, retaining the canonical
comparison rather than choosing an unrelated isomorphism. -/
noncomputable def largeCoefficientClosedBoundaryIso
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    largeCoefficientOpenBoundaryFunctor K (closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι ≅
      largeCoefficientPullback K (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ⋙
        largeCoefficientPushforward K (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) := by
  let κ := largeCoefficientClosedBoundaryComparison K
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
  haveI : ∀ M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K),
      IsIso (κ.app M) := fun M => largeCoefficientClosedBoundaryComparison_isIso R I hI K M
  haveI : IsIso κ := NatIso.isIso_of_isIso_app κ
  exact asIso κ

/-- The geometric counit and unit form the closed/open short exact
sequence. This is the module-sheaf localization sequence itself. -/
noncomputable def largeCoefficientClosedLocalizationSequence
    (R : Type u) [CommRing R] (I : Ideal R)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    ShortComplex (SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :=
  ShortComplex.mk
    ((largeCoefficientOpenExtensionAdjunction K (closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι).counit.app M)
    ((largeCoefficientPullbackAdjunction K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app M)
    (largeCoefficientOpenCounit_comp_disjointUnit K _ _
      (closedImmersionOpenComplement_disjoint _) M)

theorem largeCoefficientClosedLocalizationSequence_shortExact
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    (largeCoefficientClosedLocalizationSequence R I K M).ShortExact := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let j := (closedImmersionOpenComplement i).ι
  haveI := largeCoefficientClosedBoundaryComparison_isIso R I hI K M
  let e : largeCoefficientOpenBoundarySequence K j M ≅
      largeCoefficientClosedLocalizationSequence R I K M :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _)
      (asIso ((largeCoefficientClosedBoundaryComparison K i).app M))
      (by
        simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
        rfl)
      (by
        simp only [Iso.refl_hom, Category.id_comp]
        exact (largeCoefficientDisjointBoundaryComparison_factor K j i
          (closedImmersionOpenComplement_disjoint i) M).symm)
  exact ShortComplex.shortExact_of_iso e (largeCoefficientOpenBoundarySequence_shortExact K j M)

end Ladic
