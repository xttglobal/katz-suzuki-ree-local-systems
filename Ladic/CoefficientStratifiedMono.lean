/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientClosedBoundaryIso
public import Ladic.ClosedCoefficientPullbackExact
public import Ladic.CoefficientOpenComposition
public import Ladic.CoefficientCoverZero
public import Ladic.Restriction

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport monicity across a natural isomorphism without installing a
global preservation instance. -/
theorem mono_map_of_natIso {C D : Type*} [Category* C] [Category* D]
    {F G : C ⥤ D} (e : F ≅ G) {M N : C} (φ : M ⟶ N) [Mono (G.map φ)] :
    Mono (F.map φ) := mono_of_mono_fac (e.hom.naturality φ)

/-- Pullback along any weakly étale map is exact restriction through the
pro-étale slice equivalence; in particular it preserves monomorphisms. -/
theorem largeCoefficientWeaklyEtalePullback_preservesMonomorphisms
    {X Y : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y) [WeaklyEtale f] :
    (largeCoefficientPullback K f).PreservesMonomorphisms := by
  haveI : (largeCoefficientSliceRestriction K (ProEt.mk f)).PreservesMonomorphisms := by
    unfold largeCoefficientSliceRestriction
    infer_instance
  exact Functor.preservesMonomorphisms.of_iso
    (largeCoefficientSliceRestrictionIsoPullback K (ProEt.mk f))

/-- Source-open restrictions detect monicity of coefficient sheaves. -/
theorem largeCoefficient_mono_of_binary_open_cover
    {X V₀ V₁ : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (j₀ : V₀ ⟶ X) (j₁ : V₁ ⟶ X) [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (hs : ∀ x : X, x ∈ Set.range j₀ ∨ x ∈ Set.range j₁)
    {M N : SheafOfModules.{u + 1} (largeCoefficientRing X K)} (φ : M ⟶ N)
    [Mono ((largeCoefficientPullback K j₀).map φ)]
    [Mono ((largeCoefficientPullback K j₁).map φ)] : Mono φ := by
  apply Preadditive.mono_of_isZero_kernel
  let U : Bool → X.ProEt
    | false => ProEt.mk j₀
    | true => ProEt.mk j₁
  haveI : ∀ b, Etale (U b).hom := by
    intro b
    cases b <;> dsimp [U] <;> infer_instance
  have hU : ∀ x : X, ∃ b, x ∈ Set.range (U b).hom := by
    intro x
    rcases hs x with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  apply largeCoefficient_isZero_of_etale_cover K U hU (kernel φ)
  intro b
  cases b with
  | false =>
      exact (isZero_kernel_of_mono ((largeCoefficientPullback K j₀).map φ)).of_iso
        (PreservesKernel.iso (largeCoefficientPullback K j₀) φ)
  | true =>
      exact (isZero_kernel_of_mono ((largeCoefficientPullback K j₁).map φ)).of_iso
        (PreservesKernel.iso (largeCoefficientPullback K j₁) φ)

/-- Monicity preservation for inverse image is local on two open charts
of the source of the scheme map. -/
theorem largeCoefficientPullback_preservesMonomorphisms_of_binary_source_cover
    {X Y V₀ V₁ : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (f : X ⟶ Y) (j₀ : V₀ ⟶ X) (j₁ : V₁ ⟶ X)
    [IsOpenImmersion j₀] [IsOpenImmersion j₁]
    (hs : ∀ x : X, x ∈ Set.range j₀ ∨ x ∈ Set.range j₁)
    (h₀ : (largeCoefficientPullback K (j₀ ≫ f)).PreservesMonomorphisms)
    (h₁ : (largeCoefficientPullback K (j₁ ≫ f)).PreservesMonomorphisms) :
    (largeCoefficientPullback K f).PreservesMonomorphisms where
  preserves {M N} φ hφ := by
    letI := hφ
    letI := h₀
    letI := h₁
    haveI : Mono ((largeCoefficientPullback K j₀).map
        ((largeCoefficientPullback K f).map φ)) :=
      mono_map_of_natIso (largeCoefficientPullbackCompIso K j₀ f) φ
    haveI : Mono ((largeCoefficientPullback K j₁).map
        ((largeCoefficientPullback K f).map φ)) :=
      mono_map_of_natIso (largeCoefficientPullbackCompIso K j₁ f) φ
    exact largeCoefficient_mono_of_binary_open_cover K j₀ j₁ hs _

/-- Open and closed geometric restrictions jointly detect zero coefficient
modules, by the canonical localization sequence. -/
theorem largeCoefficient_isZero_of_affine_open_closed
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K))
    (ho : IsZero ((largeCoefficientPullback K (closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι).obj M))
    (hc : IsZero ((largeCoefficientPullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).obj M)) : IsZero M := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let j := (closedImmersionOpenComplement i).ι
  have ho' : IsZero ((largeCoefficientOpenRestriction K j).obj M) :=
    ho.of_iso ((largeCoefficientOpenRestrictionIsoPullback K j).app M)
  have hs := largeCoefficientClosedLocalizationSequence_shortExact R I hI K M
  exact hs.exact.isZero_X₂
    (((largeCoefficientOpenExtension K j).map_isZero ho').eq_of_src _ _)
    (((largeCoefficientPushforward K i).map_isZero hc).eq_of_tgt _ _)

/-- Monicity is detected by the open and closed inverse images. Exactness of
closed inverse image is proved from henselization. -/
theorem largeCoefficient_mono_of_affine_open_closed
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {M N : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of R)) K)}
    (φ : M ⟶ N)
    [Mono ((largeCoefficientPullback K (closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι).map φ)]
    [Mono ((largeCoefficientPullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map φ)] : Mono φ := by
  apply Preadditive.mono_of_isZero_kernel
  apply largeCoefficient_isZero_of_affine_open_closed R I hI K (kernel φ)
  · exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ φ)
  · exact (isZero_kernel_of_mono _).of_iso (PreservesKernel.iso _ φ)

/-- To prove left exactness of geometric inverse image, it suffices to
prove monicity after its compositions with an affine open/closed partition.
The partition is on the source of the scheme map. -/
theorem largeCoefficientPullback_preservesMonomorphisms_of_affine_strata
    (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    {Y : Scheme.{u}} (f : Spec (.of R) ⟶ Y)
    (ho : (largeCoefficientPullback K ((closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι ≫ f)).PreservesMonomorphisms)
    (hc : (largeCoefficientPullback K
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) ≫ f)).PreservesMonomorphisms) :
    (largeCoefficientPullback K f).PreservesMonomorphisms where
  preserves {M N} φ hφ := by
    letI := hφ
    letI := ho
    letI := hc
    let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
    let j := (closedImmersionOpenComplement i).ι
    haveI : Mono ((largeCoefficientPullback K j).map
        ((largeCoefficientPullback K f).map φ)) :=
      mono_map_of_natIso (largeCoefficientPullbackCompIso K j f) φ
    haveI : Mono ((largeCoefficientPullback K i).map
        ((largeCoefficientPullback K f).map φ)) :=
      mono_map_of_natIso (largeCoefficientPullbackCompIso K i f) φ
    exact largeCoefficient_mono_of_affine_open_closed R I hI K _

end Ladic
