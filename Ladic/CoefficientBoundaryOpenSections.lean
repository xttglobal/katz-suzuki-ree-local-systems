/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientClosedComparison
public import Ladic.IndEtaleClosedSpecialization

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Vanishing of the open restriction implies vanishing of sections on
every site object mapping into that open. The factorization is the
canonical open-immersion lift, interpreted in the slice site. -/
theorem largeCoefficient_sections_isZero_of_openRestriction
    {X Y : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (j : Y ⟶ X) [IsOpenImmersion j]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K))
    (hM : IsZero ((largeCoefficientOpenRestriction K j).obj M))
    (V : X.ProEt) (hV : Set.range V.hom ⊆ Set.range j) :
    IsZero (M.val.obj (op V)) := by
  let e := proetaleSliceModuleEquivalence.{u,u + 1,u + 1}
    (ProEt.mk j) (ULift.{u + 1} K)
  let N := (SheafOfModules.overFunctor (largeCoefficientRing X K) (ProEt.mk j)).obj M
  have hN : IsZero N := (e.inverse.map_isZero hM).of_iso (e.unitIso.app N)
  let f : V ⟶ ProEt.mk j := MorphismProperty.Over.homMk
    (IsOpenImmersion.lift j V.hom hV) (IsOpenImmersion.lift_fac j V.hom hV)
  exact (SheafOfModules.evaluation _ (op (Over.mk f))).map_isZero hN

/-- Both sides of the closed-boundary comparison vanish on objects
contained in the open complement, so its component is invertible there. -/
theorem largeCoefficientClosedBoundaryComparison_open_app_isIso
    {X Z : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (i : Z ⟶ X) [IsClosedImmersion i]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K))
    (V : X.ProEt)
    (hV : Set.range V.hom ⊆ Set.range (closedImmersionOpenComplement i).ι) :
    IsIso (((largeCoefficientClosedBoundaryComparison K i).app M).val.app (op V)) := by
  let j := (closedImmersionOpenComplement i).ι
  have hs := largeCoefficient_sections_isZero_of_openRestriction K j
    ((largeCoefficientOpenBoundaryFunctor K j).obj M)
    (largeCoefficientOpenBoundary_restrict_isZero K j M) V hV
  have ht := largeCoefficient_sections_isZero_of_openRestriction K j
    ((largeCoefficientPushforward K i).obj ((largeCoefficientPullback K i).obj M))
    (largeCoefficientOpenRestriction_pushforward_isZero K j i
      (closedImmersionOpenComplement_disjoint i) _) V hV
  exact hs.isIso ht _

/-- Principal-open pieces of the closed-neighborhood cover satisfy this
criterion: the closed ideal becomes the unit ideal. -/
theorem largeCoefficientClosedBoundaryComparison_unitIdeal_app_isIso
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hI : I.map (algebraMap R A.obj) = ⊤)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)) :
    IsIso ((((largeCoefficientClosedBoundaryComparison K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).app M).val.app
        (op ((indEtaleAlgebraSpec R).obj (.op A))))) := by
  apply largeCoefficientClosedBoundaryComparison_open_app_isIso
  rw [Scheme.Opens.range_ι]
  rintro x ⟨p, rfl⟩
  change PrimeSpectrum.comap (algebraMap R A.obj) p ∉
    Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  intro hp
  rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker] at hp
  have hi : I.map (algebraMap R A.obj) ≤ p.asIdeal := Ideal.map_le_iff_le_comap.mpr hp
  rw [hI] at hi
  exact p.isPrime.ne_top (top_le_iff.mp hi)

end Ladic
