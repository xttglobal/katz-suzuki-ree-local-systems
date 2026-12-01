/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryCoefficientProjection
import Ladic.OriginalSuzukiAiryReciprocalBaseNativePicard
import Ladic.NativeBinaryCommonOpenPullbackIsoDetection

/-! The polynomial coefficient charts cover the coefficient reciprocal
base, including the empty base. Their source charts are open immersions
in the same rank-four Airy coefficient family. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u

/-- A Cartesian open chart has precisely the inverse-image range. -/
theorem finiteProjectionCartesianOpenChart_range
    {A U X Y : Scheme.{u}} (r : A ⟶ U) (j : A ⟶ X)
    (i : U ⟶ Y) (p : X ⟶ Y) [IsOpenImmersion i]
    [IsOpenImmersion j] (H : IsPullback r j i p) :
    j.opensRange = p ⁻¹ᵁ i.opensRange := by
  ext z
  change (∃ x, j x = z) ↔ ∃ y, i y = p z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨r x, by simpa only [Scheme.Hom.comp_apply] using
      (congrArg (fun f => f x) H.w)⟩
  · intro hz
    obtain ⟨v, hv⟩ := (IsOpenImmersion.range_pullbackSnd i p).ge hz
    refine ⟨H.isoPullback.inv v, ?_⟩
    calc
      j (H.isoPullback.inv v) = pullback.snd i p v := by
        simpa only [Scheme.Hom.comp_apply] using
          congrArg (fun f => f v) H.isoPullback_inv_snd
      _ = z := hv

/-- The checked binary gluing detector applies to the canonical
pullback intersection of any two covering open immersions. -/
theorem finiteProjectionBinaryOpenChart_isIso
    {X U V : Scheme.{u}} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (hc : i.opensRange ⊔ j.opensRange = ⊤)
    {M N : X.Modules} (f : M ⟶ N)
    [IsIso ((Scheme.Modules.pullback i).map f)]
    [IsIso ((Scheme.Modules.pullback j).map f)] : IsIso f := by
  exact nativeBinaryCommonOpenPullbackHom_isIso i j
    (pullback.fst i j) (pullback.snd i j)
    (pullback.condition (f := i) (g := j))
    (TopologicalSpace.Opens.ext (IsOpenImmersion.range_pullback_to_base_of_left i j)) hc f
end Ladic
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K B : Type} [Field K] [CharP K 2] [CommRing B] [Algebra K B]
local instance : Algebra K[X] B[X] :=
  (Polynomial.mapRingHom (algebraMap K B)).toAlgebra

theorem originalAiryCoefficientInverseBaseChart_cartesian :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
      (originalAiryCoefficientInverseBaseChart (K := K) (B := B))
      OriginalAiryReciprocalBase.affine
      (pullback.fst OriginalAiryReciprocalBase.structureMap
        (Spec.map (CommRingCat.ofHom (algebraMap K B)))) :=
  finiteProjectionCoefficientBaseChart_cartesian _ _ _ _ _ _

theorem originalAiryCoefficientPositiveBaseChart_cartesian :
    IsPullback
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap K B))))
      (originalAiryCoefficientPositiveBaseChart (K := K) (B := B))
      OriginalAiryReciprocalBase.infinity
      (pullback.fst OriginalAiryReciprocalBase.structureMap
        (Spec.map (CommRingCat.ofHom (algebraMap K B)))) :=
  finiteProjectionCoefficientBaseChart_cartesian _ _ _ _ _ _

instance originalAiryCoefficientInverseBaseChart_isOpenImmersion :
    IsOpenImmersion (originalAiryCoefficientInverseBaseChart (K := K) (B := B)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalAiryCoefficientInverseBaseChart_cartesian (K := K) (B := B)) inferInstance

instance originalAiryCoefficientPositiveBaseChart_isOpenImmersion :
    IsOpenImmersion (originalAiryCoefficientPositiveBaseChart (K := K) (B := B)) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalAiryCoefficientPositiveBaseChart_cartesian (K := K) (B := B)) inferInstance

instance originalAiryInverseCoefficientChartInclusion_isOpenImmersion (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryInverseCoefficientChartInclusion (B := B) n a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalAiryCoefficientProjection_inverse_cartesian (B := B) n a).flip inferInstance

instance originalAiryPositiveCoefficientChartInclusion_isOpenImmersion (n : ℕ) (a : K) :
    IsOpenImmersion (originalAiryPositiveCoefficientChartInclusion (B := B) n a) :=
  MorphismProperty.of_isPullback (P := @IsOpenImmersion)
    (originalAiryCoefficientProjection_positive_cartesian (B := B) n a).flip inferInstance

/-- Both coefficient polynomial charts cover the base. -/
theorem originalAiryCoefficientBaseCharts_cover :
    (originalAiryCoefficientInverseBaseChart (K := K) (B := B)).opensRange ⊔
      (originalAiryCoefficientPositiveBaseChart (K := K) (B := B)).opensRange = ⊤ := by
  rw [finiteProjectionCartesianOpenChart_range _ _ _ _
      (originalAiryCoefficientInverseBaseChart_cartesian (K := K) (B := B)),
    finiteProjectionCartesianOpenChart_range _ _ _ _
      (originalAiryCoefficientPositiveBaseChart_cartesian (K := K) (B := B))]
  ext z
  change ((∃ x, OriginalAiryReciprocalBase.affine x = _) ∨
    (∃ y, OriginalAiryReciprocalBase.infinity y = _)) ↔ True
  exact ⟨fun _ => trivial, fun _ => OriginalAiryReciprocalBase.covered _⟩

/-- Consequently both tensor charts cover the same original family. -/
theorem originalAiryCoefficientSourceCharts_cover (n : ℕ) (a : K) :
    (originalAiryInverseCoefficientChartInclusion (B := B) n a).opensRange ⊔
      (originalAiryPositiveCoefficientChartInclusion (B := B) n a).opensRange = ⊤ := by
  rw [finiteProjectionCartesianOpenChart_range _ _ _ _
      (originalAiryCoefficientProjection_inverse_cartesian (B := B) n a).flip,
    finiteProjectionCartesianOpenChart_range _ _ _ _
      (originalAiryCoefficientProjection_positive_cartesian (B := B) n a).flip]
  ext z
  have hz := congrArg (fun U => (originalAiryCoefficientProjection (B := B) n a) z ∈ U)
    (originalAiryCoefficientBaseCharts_cover (K := K) (B := B))
  exact iff_of_eq hz
end Suzuki
