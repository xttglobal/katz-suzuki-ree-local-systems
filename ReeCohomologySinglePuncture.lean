/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyClosedChartLocalization
import GaussChartSpecialization
import Ladic.CoefficientPushforwardGlobalCohomology
import Ladic.CoefficientHZero
import Ladic.SepClosedGlobalCohomology
import Ladic.SinglePointBoundaryHOneExactness

/-! Removing one rational point from a proper scheme over a separably
closed field does not change its first compactly supported cohomology.
The comparison is the extension-by-zero counit on the coefficient sheaf.
All of the localization and direct-image inputs are proved here. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
variable {K : Type} [Field K] [IsSepClosed K]
  (L : Type) [Field L] [TopologicalSpace L] [IsTopologicalRing L] [T2Space L]

private theorem pointUnitSections_surjective {X : Scheme} (i : Spec (.of K) ⟶ X) :
    Function.Surjective ((largeCoefficientGlobalSections L X).map
      (largeCoefficientUnitForward L i)) := by
  let U := SheafOfModules.unit (largeCoefficientRing (Spec (.of K)) L)
  let E := (largeCoefficientPushforwardGlobalSectionsIso L i).app U
  intro y
  let s : C(Spec (.of K), ULift.{1} L) := E.hom y
  let c : ULift.{1} L := s (IsLocalRing.closedPoint K)
  let x : (largeCoefficientGlobalSections L X).obj
      (SheafOfModules.unit (largeCoefficientRing X L)) :=
    (show C(X, ULift.{1} L) from ContinuousMap.const X c)
  refine ⟨x, (ConcreteCategory.bijective_of_isIso E.hom).injective ?_⟩
  change (show C(Spec (.of K), ULift.{1} L) from
    E.hom ((largeCoefficientGlobalSections L X).map (largeCoefficientUnitForward L i) x)) = s
  apply ContinuousMap.ext
  intro z
  change s (IsLocalRing.closedPoint K) = s z
  exact continuousMap_preirreducible_apply_eq s _ _

private theorem pointUnitHZero_surjective {X : Scheme} (i : Spec (.of K) ⟶ X) :
    Function.Surjective ((largeCoefficientGlobalCohomology L X 0).map
      (largeCoefficientUnitForward L i)) := by
  let H := largeCoefficientGlobalCohomology L X 0
  let G := largeCoefficientGlobalSections L X
  let Z := largeCoefficientGlobalCohomologyZeroIso L X
  let M := SheafOfModules.unit (largeCoefficientRing X L)
  let N := (largeCoefficientPushforward L i).obj
    (SheafOfModules.unit (largeCoefficientRing (Spec (.of K)) L))
  let u : M ⟶ N := largeCoefficientUnitForward L i
  intro y
  obtain ⟨x, hx⟩ := pointUnitSections_surjective L i ((Z.app N).hom y)
  refine ⟨(Z.app M).inv x, (ConcreteCategory.bijective_of_isIso (Z.app N).hom).injective ?_⟩
  have hn := ConcreteCategory.congr_hom (Z.hom.naturality u) ((Z.app M).inv x)
  have hz := ConcreteCategory.congr_hom (Z.inv_hom_id_app M) x
  calc
    (Z.app N).hom (H.map u ((Z.app M).inv x)) =
        G.map u ((Z.app M).hom ((Z.app M).inv x)) := hn
    _ = G.map u x := congrArg (G.map u) hz
    _ = (Z.app N).hom y := hx

theorem singlePoint_compactToProper_bijective {W P : Scheme}
    (j : W ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of K)) [IsProper p]
    (z : Spec (.of K) ⟶ P) (section_id : z ≫ p = 𝟙 _)
    (complement : Set.range z = (Set.range j)ᶜ) :
    Function.Bijective (compactToProperHOne L j) := by
  letI : IsClosedImmersion z := isClosedImmersion_of_comp_eq_id p z section_id
  letI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  let c := closedPointChart z
  let e := ClosedChart.boundaryUnitIso L c j complement
  let M := SheafOfModules.unit (largeCoefficientRing P L)
  let S := largeCoefficientOpenBoundarySequence L j M
  let u := largeCoefficientUnitForward L z
  have hf : S.g ≫ e.hom = u := ClosedChart.boundaryUnitIso_projection L c j complement
  let H := largeCoefficientGlobalCohomology L P 0
  have h0 : Function.Surjective (H.map S.g) := by
    intro y
    obtain ⟨x,hx⟩ := pointUnitHZero_surjective L z ((H.mapIso e).hom y)
    refine ⟨x, (ConcreteCategory.bijective_of_isIso (H.mapIso e).hom).injective ?_⟩
    have hm : H.map S.g ≫ H.map e.hom = H.map u := by rw [← H.map_comp,hf]
    exact (ConcreteCategory.congr_hom hm x).trans hx
  letI := ClosedChart.pushforward_preservesHomology L c j complement
  letI := ClosedChart.pushforward_preservesInjectiveObjects L c
  let t := (largeCoefficientGlobalCohomology L P 1).mapIso e ≪≫
    (coefficientPushforwardGlobalCohomologyIso L z 1).app
      (SheafOfModules.unit (largeCoefficientRing (Spec (.of K)) L))
  have h1 := (sepClosedCoefficientGlobalCohomology_isZero K L _ 0).of_iso t
  exact singlePointBoundaryHOne_bijective L P S (largeCoefficientOpenBoundarySequence_shortExact L j M) h0 h1

end Katz.FiniteBoundary
