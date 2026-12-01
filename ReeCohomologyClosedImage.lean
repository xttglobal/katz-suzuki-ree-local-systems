/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyClosedChartExact
import Ladic.CoefficientHigherOpenBaseChange

/-! Closed immersions of locally Noetherian schemes give exact direct
and inverse image on continuous coefficient modules. The calculation on
finitely generated affine quotient charts descends to any scheme. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

def affineTargetClosedChart (R : CommRingCat) [IsNoetherianRing R] {Z : Scheme}
    (z : Z ⟶ Spec R) [IsClosedImmersion z] : ClosedChart z := by
  have h := (IsClosedImmersion.Spec_iff (R := R) (f := z)).mp (inferInstance : IsClosedImmersion z)
  let I := h.choose
  let e := h.choose_spec.choose
  exact ⟨R,𝟙 _,inferInstance,I,I.fg_of_isNoetherianRing,e,(Category.comp_id _).trans h.choose_spec.choose_spec.symm⟩

variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]
  {Z X : Scheme} (z : Z ⟶ X) [IsClosedImmersion z] [IsLocallyNoetherian X]
local notation "V" => X.affineOpenCover
local notation "j" a => X.affineOpenCover.f a
local notation "g" a => pullback.fst (X.affineOpenCover.f a) z
local notation "i" a => pullback.snd (X.affineOpenCover.f a) z
local notation "F" => largeCoefficientPullback E z
local notation "D" => largeCoefficientPushforward E z

def localClosedChart (a : (V).I₀) : ClosedChart (g a) := by
  letI : IsNoetherianRing ((V).X a) :=
    isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian (j a))
  exact affineTargetClosedChart _ _

theorem closedPushforward_preservesHomology : (D).PreservesHomology := by
  letI : (D).PreservesEpimorphisms := by
    constructor
    intro M N φ hφ
    letI := hφ
    let U (a : (V).I₀) := ProEt.mk (j a)
    letI : ∀ a, Etale (U a).hom := fun a => inferInstanceAs (Etale (j a))
    have cover (x : X) : ∃ a, x ∈ Set.range (U a).hom := ⟨(V).idx x,(V).covers x⟩
    apply coherentLargeCoefficient_epi_of_etale_cover E U cover
    intro a
    let q := g a
    let k := (closedImmersionOpenComplement q).ι
    have comp : Set.range q = (Set.range k)ᶜ := by
      change Set.range q = (Set.range (closedImmersionOpenComplement q).ι)ᶜ
      rw [Scheme.Opens.range_ι]
      exact (compl_compl _).symm
    letI : (largeCoefficientPushforward E q).PreservesHomology :=
      ClosedChart.pushforward_preservesHomology E (localClosedChart z a) k comp
    letI : (largeCoefficientPushforward E q).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_map_exact _ (fun _ h => h.map _)
    let e := largeCoefficientOpenPullbackPushforwardIso E q (i a) (j a) z (IsPullback.of_hasPullback _ _)
    haveI : Epi ((largeCoefficientPullback E (i a) ⋙ largeCoefficientPushforward E q).map φ) :=
      inferInstanceAs (Epi ((largeCoefficientPushforward E q).map ((largeCoefficientPullback E (i a)).map φ)))
    exact epi_map_of_natIso e φ
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem closedPullback_preservesMonomorphisms : (F).PreservesMonomorphisms where
  preserves {M N} φ hφ := by
    letI := hφ
    let U (a : (V).I₀) := ProEt.mk (i a)
    letI : ∀ a, Etale (U a).hom := fun a => inferInstanceAs (Etale (i a))
    have cover (x : Z) : ∃ a, x ∈ Set.range (U a).hom := by
      refine ⟨(V).idx (z x),?_⟩
      exact (IsOpenImmersion.range_pullbackSnd (j ((V).idx (z x))) z).ge ((V).covers (z x))
    apply Preadditive.mono_of_isZero_kernel
    apply largeCoefficient_isZero_of_etale_cover E U cover
    intro a
    let G := largeCoefficientPullback E (g a)
    let I := largeCoefficientPullback E (i a)
    let J := largeCoefficientPullback E (j a)
    letI : PreservesFiniteLimits G := ClosedChart.pullback_preservesFiniteLimits E (localClosedChart z a)
    let e : F ⋙ I ≅ J ⋙ G :=
      largeCoefficientPullbackCompIso E (i a) z ≪≫
        eqToIso (congrArg (largeCoefficientPullback E) pullback.condition.symm) ≪≫
          (largeCoefficientPullbackCompIso E (g a) (j a)).symm
    haveI : Mono ((J ⋙ G).map φ) := inferInstanceAs (Mono (G.map (J.map φ)))
    haveI : Mono (I.map ((F).map φ)) := mono_map_of_natIso e φ
    exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso I ((F).map φ))

theorem closedPushforward_preservesInjectiveObjects : (D).PreservesInjectiveObjects := by
  letI := closedPullback_preservesMonomorphisms E z
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (largeCoefficientPullbackAdjunction E z)

theorem closedPullback_preservesFiniteLimits : PreservesFiniteLimits F := by
  letI := closedPullback_preservesMonomorphisms E z
  letI : (F).IsLeftAdjoint := (largeCoefficientPullbackAdjunction E z).isLeftAdjoint
  letI : (F).PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  letI := preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  letI : (F).Additive := Functor.additive_of_preservesBinaryBiproducts F
  letI : (F).PreservesHomology := Functor.preservesHomology_of_preservesMonos_and_cokernels _
  exact (F).preservesFiniteLimits_of_preservesHomology

end Katz.FiniteBoundary
