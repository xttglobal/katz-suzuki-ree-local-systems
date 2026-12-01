/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientUnitForwardMap
import ReeCohomologyClosedChartExact
import Ladic.CoefficientStratifiedMono
import Ladic.CoefficientBoundaryUnitNormalization

/-! The pro-étale coefficient boundary of an open is the direct image
from its closed complement when the latter admits one affine chart. -/
noncomputable section
namespace Katz.FiniteBoundary.ClosedChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000
variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]
  {Z X W : Scheme} {z : Z ⟶ X} (c : ClosedChart z) (j : W ⟶ X) [IsOpenImmersion j]
  (hc : Set.range z = (Set.range j)ᶜ)
local notation "q" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk c.I))
local notation "Sh" => SheafOfModules.{1} (largeCoefficientRing X E)

include hc in
private theorem disjoint : Disjoint (Set.range j) (Set.range z) := hc ▸ disjoint_compl_right

include c hc

theorem jointlyReflectZero (M : Sh) (hA : IsZero ((largeCoefficientPullback E j).obj M))
    (hI : IsZero ((largeCoefficientPullback E z).obj M)) : IsZero M := by
  let g := (closedImmersionOpenComplement q).ι
  have hg : Set.range (g ≫ c.chart) ⊆ Set.range j := by
    rintro _ ⟨y,rfl⟩
    by_contra hx
    have hy : (g ≫ c.chart) y ∈ Set.range z := hc.symm ▸ hx
    obtain ⟨v,hv⟩ := hy
    have h' : c.chart (q (c.e.hom v)) = c.chart (g y) := by
      exact (congrArg (fun f : Z ⟶ X => f v) c.factor).trans hv
    exact y.property ⟨c.e.hom v, c.chart.isOpenEmbedding.injective h'⟩
  let v := IsOpenImmersion.lift j (g ≫ c.chart) hg
  letI : (largeCoefficientPullback E v).IsLeftAdjoint := (largeCoefficientPullbackAdjunction E v).isLeftAdjoint
  letI : (largeCoefficientPullback E v).PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have hv : v ≫ j = g ≫ c.chart := IsOpenImmersion.lift_fac _ _ _
  have hgM : IsZero ((largeCoefficientPullback E g).obj ((largeCoefficientPullback E c.chart).obj M)) := by
    have hz := (largeCoefficientPullback E v).map_isZero hA
    have hz' : IsZero ((largeCoefficientPullback E (g ≫ c.chart)).obj M) := by
      rw [← hv]
      exact hz.of_iso ((largeCoefficientPullbackCompIso E v j).symm.app M)
    exact hz'.of_iso ((largeCoefficientPullbackCompIso E g c.chart).app M)
  have hqM : IsZero ((largeCoefficientPullback E q).obj ((largeCoefficientPullback E c.chart).obj M)) := by
    letI : (largeCoefficientPullback E c.e.hom).IsEquivalence := largeCoefficientSchemeIsoPullback_isEquivalence E c.e
    exact IsZero.of_full_of_faithful_of_isZero (largeCoefficientPullback E c.e.hom) _
      (hI.of_iso ((pullbackIso E c).app M))
  have hNM := largeCoefficient_isZero_of_affine_open_closed c.R c.I c.fg E _ hgM hqM
  let U : Bool → X.ProEt
    | false => ProEt.mk c.chart
    | true => ProEt.mk j
  letI : ∀ b, Etale (U b).hom := by
    intro b
    cases b with
    | false => exact inferInstanceAs (Etale c.chart)
    | true => exact inferInstanceAs (Etale j)
  have hU : ∀ x : X, ∃ b, x ∈ Set.range (U b).hom := by
    intro x
    rcases c.covered j hc x with h | h
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  apply largeCoefficient_isZero_of_etale_cover E U hU M
  intro b
  cases b
  · exact hNM
  · exact hA

theorem jointlyReflectIso {M N : Sh} (f : M ⟶ N)
    (hA : IsIso ((largeCoefficientPullback E j).map f))
    (hI : IsIso ((largeCoefficientPullback E z).map f)) : IsIso f := by
  let A := largeCoefficientPullback E j
  let I := largeCoefficientPullback E z
  letI : PreservesFiniteLimits I := pullback_preservesFiniteLimits E c
  letI : I.IsLeftAdjoint := (largeCoefficientPullbackAdjunction E z).isLeftAdjoint
  letI := hA
  letI := hI
  have hk := jointlyReflectZero E c j hc (kernel f)
    ((isZero_kernel_of_mono (A.map f)).of_iso (PreservesKernel.iso A f))
    ((isZero_kernel_of_mono (I.map f)).of_iso (PreservesKernel.iso I f))
  have hcok := jointlyReflectZero E c j hc (cokernel f)
    ((isZero_cokernel_of_epi (A.map f)).of_iso (PreservesCokernel.iso A f))
    ((isZero_cokernel_of_epi (I.map f)).of_iso (PreservesCokernel.iso I f))
  letI : Mono f := Preadditive.mono_of_isZero_kernel f hk
  letI : Epi f := Preadditive.epi_of_isZero_cokernel f hcok
  exact isIso_of_mono_of_epi f

theorem boundaryComparison_isIso (M : Sh) :
    IsIso ((largeCoefficientDisjointBoundaryComparison E j z (disjoint j hc)).app M) := by
  let I := largeCoefficientPullback E z
  let κ := (largeCoefficientDisjointBoundaryComparison E j z (disjoint j hc)).app M
  let p := (largeCoefficientOpenBoundaryProjection E j).app M
  letI : PreservesFiniteLimits I := pullback_preservesFiniteLimits E c
  letI : I.IsLeftAdjoint := (largeCoefficientPullbackAdjunction E z).isLeftAdjoint
  letI : I.Additive := Functor.additive_of_preserves_binary_products I
  letI : I.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels I
  have hp : IsIso (I.map p) := by
    have hs := (largeCoefficientOpenBoundarySequence_shortExact E j M).map_of_exact I
    apply hs.isIso_g_iff.mpr
    exact largeCoefficientPullback_openExtension_isZero E j z (disjoint j hc) _
  have ht := congrArg I.map (largeCoefficientDisjointBoundaryComparison_factor E j z (disjoint j hc) M)
  rw [I.map_comp] at ht
  letI := hp
  letI := pullback_unit_isIso E c M
  have hκ : IsIso (I.map κ) := by
    apply (isIso_comp_left_iff (I.map p) (I.map κ)).mp
    rw [ht]
    infer_instance
  apply jointlyReflectIso E c j hc κ
  · exact (largeCoefficientOpenBoundary_pullback_isZero E j M).isIso
      (largeCoefficientOpenPullback_pushforward_isZero E j z (disjoint j hc) _) _
  · exact hκ

def boundaryUnitIso :
    (largeCoefficientOpenBoundaryFunctor E j).obj (SheafOfModules.unit (largeCoefficientRing X E)) ≅
      (largeCoefficientPushforward E z).obj (SheafOfModules.unit (largeCoefficientRing Z E)) := by
  letI := boundaryComparison_isIso E c j hc (SheafOfModules.unit (largeCoefficientRing X E))
  exact asIso ((largeCoefficientDisjointBoundaryComparison E j z (disjoint j hc)).app _) ≪≫
    (largeCoefficientPushforward E z).mapIso (largeCoefficientPullbackUnitIso E z)

theorem boundaryUnitIso_projection :
    (largeCoefficientOpenBoundaryProjection E j).app (SheafOfModules.unit (largeCoefficientRing X E)) ≫
      (boundaryUnitIso E c j hc).hom = largeCoefficientUnitForward E z := by
  simpa only [largeCoefficientUnitForward, boundaryUnitIso, Iso.trans_hom, asIso_hom, Functor.mapIso_hom, Category.assoc] using
    largeCoefficientBoundaryUnit_normalized_factor E z j (disjoint j hc)

end Katz.FiniteBoundary.ClosedChart
