/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyRelativeLocalization
import Ladic.CoherentCoefficientSchemeIsoForwardFixedConnecting
import Ladic.CoefficientBoundaryLinearMapCoordinates
import Ladic.FixedBoundarySourceGlobalAction

/-! Every automorphism of the open pair that acts trivially on the
closed scheme acts trivially on the image of its connecting morphism.
All three arrows of the short-exact sequence are geometric. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000

variable (E : Type) [Field E] [CharZero E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]
  {W V Z P : Scheme} (i : W ⟶ V) [IsOpenImmersion i] (j : V ⟶ P) [IsOpenImmersion j]
  (z : Z ⟶ V) (hc : Set.range z = (Set.range i)ᶜ)
local notation "seq" => relativeClosedSequence E i j z hc
local notation "sh" => SheafOfModules.unit (largeCoefficientRing P E)
local notation "big" => largeCoefficientOpenBoundarySequence E j sh
local notation "small" => largeCoefficientOpenBoundarySequence E (i ≫ j) sh

theorem relativeConnecting_fixed [IsClosedImmersion (z ≫ j)] [IsLocallyNoetherian P]
    (a : CompactPairAut (i ≫ j)) (b : CompactPairAut j) (hab : a.proper = b.proper)
    (hz : z ≫ b.affine.hom = z) (y : (largeCoefficientGlobalCohomology E P 0).obj (seq).X₃) :
    let h := relativeClosedSequence_shortExact E i j z hc
    compactHOneAction E a (coefficientGlobalCohomologyBoundaryLinearMap E P seq h 0 y) =
      coefficientGlobalCohomologyBoundaryLinearMap E P seq h 0 y := by
  obtain ⟨aw,ap,ha⟩ := a
  obtain ⟨bv,bp,hb⟩ := b
  change ap = bp at hab
  subst bp
  let q := z ≫ j
  have fixed : q ≫ ap.hom = q := by
    change (z ≫ j) ≫ ap.hom = z ≫ j
    rw [Category.assoc,← hb,← Category.assoc]
    exact congrArg (fun k => k ≫ j) hz
  let D := largeCoefficientPushforward E ap.hom
  let s := coefficientOpenNativeRestrictedForward E (i ≫ j) aw ap ha sh (largeCoefficientUnitForward E ap.hom)
  let t := coefficientOpenNativeRestrictedForward E j bv ap hb sh (largeCoefficientUnitForward E ap.hom)
  let r := (fixedBoundaryCoefficientPushforwardTransportIso E q ap.hom fixed).inv
  let f := includeSupports E i j sh
  have hs : s ≫ D.map (small).f = (small).f ≫ largeCoefficientUnitForward E ap.hom :=
    coefficientOpenNativeRestrictedForward_counit E (i ≫ j) aw ap ha _ _
  have ht : t ≫ D.map (big).f = (big).f ≫ largeCoefficientUnitForward E ap.hom :=
    coefficientOpenNativeRestrictedForward_counit E j bv ap hb _ _
  have hr : largeCoefficientUnitForward E q ≫ r =
      largeCoefficientUnitForward E ap.hom ≫ D.map (largeCoefficientUnitForward E q) := by
    simpa only [largeCoefficientUnitForward] using fixedBoundaryCoefficientPushforwardTransportIso_inv_forward E q ap.hom fixed
  have hst : s ≫ D.map f = f ≫ t := by
    letI : Mono (big).f := (largeCoefficientOpenBoundarySequence_shortExact E j sh).mono_f
    apply (cancel_mono (D.map (big).f)).mp
    rw [Category.assoc, ← D.map_comp, includeSupports_counit, hs, Category.assoc, ht, ← Category.assoc, includeSupports_counit]
  let φ : seq ⟶ (seq).map D :=
    { τ₁ := s
      τ₂ := t
      τ₃ := r
      comm₁₂ := hst
      comm₂₃ := by
        change t ≫ D.map ((big).f ≫ largeCoefficientUnitForward E q) = ((big).f ≫ largeCoefficientUnitForward E q) ≫ r
        rw [D.map_comp,← Category.assoc,ht,Category.assoc,Category.assoc,hr] }
  letI := closedPushforward_preservesHomology E q
  letI := closedPushforward_preservesInjectiveObjects E q
  have hf : forwardGlobalCohomologyTransport D (largeCoefficientGlobalCohomology E P 0)
      (largeCoefficientSchemeIsoGlobalCohomologyIso E ap 0) r = 𝟙 _ :=
    fixedBoundaryCoefficientUnit_global_action_eq_id E q ap fixed 0
  let h := relativeClosedSequence_shortExact E i j z hc
  simp only [coefficientGlobalCohomologyBoundaryLinearMap_apply]
  exact coefficientSchemeIsoForward_fixedConnecting E ap seq h φ 0 hf y

end Katz.FiniteBoundary
