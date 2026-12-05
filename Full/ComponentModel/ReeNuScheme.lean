/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeNuRings
import Ladic.SchemeBinaryDescent
import Ladic.SchemeBinaryIntersection
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # (ν), scheme level: `ν₀ : Ē ⟶ asModel K 3 (m'+1) (Z²)`

The Gaussian curve `Ē = GaussianProper.curve` is covered by its affine chart and
by `D(s) ⊂` its chart at infinity (`s = 1 − u²`; the points `u = ±1` lie in the
affine chart). `ν₀` is glued (`Scheme.Cover.glueMorphisms`) from

* `aMap`: affine chart `≅` the Artin–Schreier affine chart (`Z ↦ y`, `W ↦ x`);
* `bMap`: `Spec Inf_s ⟶` the Artin–Schreier chart at infinity (`nuInfinity`).

The compatibility on the overlap is `nuOverlap_affine` / `nuOverlap_infinity`
(`ReeNuRings.lean`) through `asCharts_agree`.
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance reeNuSchemeFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (K : Type) [Field K] [CharP K 3] (m' : ℕ)

/-- The cuspidal closed-fibre model `W³ − W = Z²`. -/
abbrev M : Scheme := asModel K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m')

/-- `Spec Inf_s ⟶ Spec Inf`. -/
def iotaS : Spec (.of (InfS K)) ⟶ Spec (.of (Inf K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (Inf K) (InfS K)))

instance iotaS_open : IsOpenImmersion (iotaS K) :=
  IsOpenImmersion.of_isLocalization (sI K)

/-- `Spec T ⟶ Spec Inf_s`. -/
def iotaT : Spec (.of (Tr K)) ⟶ Spec (.of (InfS K)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (InfS K) (Tr K)))

instance iotaT_open : IsOpenImmersion (iotaT K) :=
  IsOpenImmersion.of_isLocalization (algebraMap (Inf K) (InfS K) (uI K))

/-- `D(s)` of the Gaussian chart at infinity, inside `Ē`. -/
def jS : Spec (.of (InfS K)) ⟶ GaussianProper.curve (K := K) :=
  iotaS K ≫ GaussianProper.infinityInclusion

instance jS_open : IsOpenImmersion (jS K) :=
  @IsOpenImmersion.comp _ _ _ (iotaS K) GaussianProper.infinityInclusion (iotaS_open K)
    GaussianProper.infinityInclusion_open

/-- The affine chart isomorphism, as a map of spectra. -/
def affineIsoMap : GaussianProper.affine (K := K) ⟶ Spec (.of (asAffineRing K 3 (X ^ 2 : K[X]))) :=
  (GaussianProper.asAffineIso (K := K)).inv

instance affineIsoMap_isIso : IsIso (affineIsoMap K) := by
  unfold affineIsoMap; infer_instance

theorem affineIsoMap_eq : affineIsoMap K = Spec.map (CommRingCat.ofHom
    (GaussianProper.asAffineEquiv (K := K)).toAlgHom.toRingHom) := rfl

/-- `ν₀` on the affine chart. -/
def aMap : GaussianProper.affine (K := K) ⟶ M K m' :=
  affineIsoMap K ≫ asAffineChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m')

instance aMap_open : IsOpenImmersion (aMap K m') := by
  unfold aMap; infer_instance

/-- `ν₀` on `D(s)` of the chart at infinity. -/
def bMap : Spec (.of (InfS K)) ⟶ M K m' :=
  Spec.map (CommRingCat.ofHom (nuInfinity K m')) ≫
    asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m')

/-! ## Points -/

/-- A point of the Gaussian chart at infinity with `u` invertible lies in the
affine chart. -/
theorem infinity_mem_affine (y : Spec (.of (Inf K))) (hy : uI K ∉ y.asIdeal) :
    ∃ x, GaussianProper.affineInclusion x = GaussianProper.infinityInclusion y := by
  have hr := PrimeSpectrum.localization_away_comap_range (GaussianProper.OverlapAlgebra K) (uI K)
  have hmem : y ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K))) := by
    rw [hr]; exact hy
  obtain ⟨v, hv⟩ := hmem
  refine ⟨GaussianProper.toAffine v, ?_⟩
  have hv' : GaussianProper.toInfinity (K := K) v = y := hv
  rw [← hv', ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  exact congrArg (fun f => f v) (pushout.condition (f := GaussianProper.toAffine (K := K))
    (g := GaussianProper.toInfinity))

/-- A point of the affine chart which is also in the chart at infinity has `u ∉ y`. -/
theorem infinity_of_affine (x : GaussianProper.affine (K := K)) (y : Spec (.of (Inf K)))
    (h : GaussianProper.affineInclusion x = GaussianProper.infinityInclusion y) :
    uI K ∉ y.asIdeal := by
  obtain ⟨v, -, hv⟩ := (binaryGluing_eq_iff GaussianProper.toAffine GaussianProper.toInfinity
    x y).mp h
  have hr := PrimeSpectrum.localization_away_comap_range (GaussianProper.OverlapAlgebra K) (uI K)
  have : y ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K))) := ⟨v, hv⟩
  rw [hr] at this
  exact this

/-- `Ē` is covered by the affine chart and `D(s)`. -/
theorem curve_cover (z : GaussianProper.curve (K := K)) :
    (∃ a, GaussianProper.affineInclusion a = z) ∨ (∃ b, jS K b = z) := by
  rcases GaussianProper.curve_covered z with ⟨x, hx⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨x, hx⟩
  · by_cases hu : uI K ∈ y.asIdeal
    · right
      have hs : sI K ∉ y.asIdeal := by
        intro hs
        apply y.isPrime.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : Inf K) = sI K + uI K * uI K := by ring
        rw [this]
        exact y.asIdeal.add_mem hs (y.asIdeal.mul_mem_left _ hu)
      have hr := PrimeSpectrum.localization_away_comap_range (InfS K) (sI K)
      have hmem : y ∈ Set.range (PrimeSpectrum.comap (algebraMap (Inf K) (InfS K))) := by
        rw [hr]; exact hs
      obtain ⟨q, hq⟩ := hmem
      exact ⟨q, by rw [jS, Scheme.Hom.comp_apply]; exact congrArg _ hq⟩
    · obtain ⟨x, hx⟩ := infinity_mem_affine K y hu
      exact Or.inl ⟨x, hx⟩

/-- The cover of `Ē` by the affine chart and `D(s)`. -/
def cover : (GaussianProper.curve (K := K)).OpenCover :=
  Ladic.binaryOpenCover GaussianProper.affineInclusion (jS K) (curve_cover K)

/-! ## The gluing -/

theorem iota_square' : iotaT K ≫ iotaS K =
    Spec.map (CommRingCat.ofHom (ovT K)) ≫
      Spec.map (CommRingCat.ofHom (algebraMap (Inf K) (GaussianProper.OverlapAlgebra K))) := by
  rw [iotaT, iotaS, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp, ovT_comp]

/-- `Spec T ⟶ Ov`, typed through the Gaussian overlap. -/
def ovMap : Spec (.of (Tr K)) ⟶ GaussianProper.overlap (K := K) :=
  Spec.map (CommRingCat.ofHom (ovT K))

theorem iota_square : iotaT K ≫ iotaS K ≫ GaussianProper.infinityInclusion =
    ovMap K ≫ GaussianProper.toInfinity ≫ GaussianProper.infinityInclusion := by
  rw [← Category.assoc, iota_square' K, Category.assoc]
  rfl

theorem ra_square' : Spec.map (CommRingCat.ofHom (ovT K)) ≫
    Spec.map (CommRingCat.ofHom (GaussianReciprocal.affineOverlapMap (K := K))) ≫
      Spec.map (CommRingCat.ofHom (GaussianProper.asAffineEquiv (K := K)).toAlgHom.toRingHom) =
    Spec.map (CommRingCat.ofHom (ra K)) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  rfl

theorem ra_square : ovMap K ≫ GaussianProper.toAffine ≫
    affineIsoMap K = Spec.map (CommRingCat.ofHom (ra K)) :=
  ra_square' K

theorem rb_square : iotaT K ≫ Spec.map (CommRingCat.ofHom (nuInfinity K m')) =
    Spec.map (CommRingCat.ofHom (rb K m')) := by
  simp only [iotaT, rb, ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem charts_square : Spec.map (CommRingCat.ofHom (ra K)) ≫
      asAffineChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') =
    Spec.map (CommRingCat.ofHom (rb K m')) ≫
      asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') := by
  rw [← nuOverlap_affine, ← nuOverlap_infinity K m', CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  congr 1
  exact asCharts_agree K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m')

/-- **The gluing condition.** -/
theorem glue_key {Z : Scheme.{0}} (α : Z ⟶ GaussianProper.affine (K := K))
    (β : Z ⟶ Spec (.of (InfS K)))
    (h : α ≫ GaussianProper.affineInclusion = β ≫ jS K) :
    α ≫ aMap K m' = β ≫ bMap K m' := by
  have hrange : Set.range β ⊆ Set.range (iotaT K) := by
    rintro _ ⟨z, rfl⟩
    have hz : GaussianProper.affineInclusion (α z) =
        GaussianProper.infinityInclusion (iotaS K (β z)) := by
      rw [← Scheme.Hom.comp_apply, h, jS, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
      rfl
    have hu := infinity_of_affine K (α z) _ hz
    have hr := PrimeSpectrum.localization_away_comap_range (Tr K)
      (algebraMap (Inf K) (InfS K) (uI K))
    have : β z ∈ Set.range (PrimeSpectrum.comap (algebraMap (InfS K) (Tr K))) := by
      rw [hr]
      exact hu
    exact this
  set l := IsOpenImmersion.lift (iotaT K) β hrange
  have hl : l ≫ iotaT K = β := IsOpenImmersion.lift_fac _ _ _
  have pc : GaussianProper.toAffine ≫ GaussianProper.affineInclusion =
      GaussianProper.toInfinity ≫ GaussianProper.infinityInclusion (K := K) := pushout.condition
  have hα : α = l ≫ ovMap K ≫ GaussianProper.toAffine := by
    rw [← cancel_mono GaussianProper.affineInclusion, h, ← hl]
    simp only [Category.assoc]
    rw [pc, jS, iota_square]
  have hA : ovMap K ≫ GaussianProper.toAffine ≫ aMap K m' =
      Spec.map (CommRingCat.ofHom (ra K)) ≫
        asAffineChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') := by
    rw [aMap, ← Category.assoc GaussianProper.toAffine, ← Category.assoc, ra_square]
  have hB : iotaT K ≫ bMap K m' = Spec.map (CommRingCat.ofHom (rb K m')) ≫
      asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') := by
    rw [bMap, ← Category.assoc, rb_square]
  calc α ≫ aMap K m' = l ≫ (ovMap K ≫ GaussianProper.toAffine ≫
        aMap K m') := by rw [hα]; simp only [Category.assoc]
    _ = l ≫ (iotaT K ≫ bMap K m') := by rw [hA, hB, charts_square]
    _ = β ≫ bMap K m' := by rw [← Category.assoc, hl]

/-- **`ν₀ : Ē ⟶ M`**. -/
def nu0 : GaussianProper.curve (K := K) ⟶ M K m' :=
  (cover K).glueMorphisms (fun b => match b with
    | false => aMap K m'
    | true => bMap K m') (by
      rintro (_ | _) (_ | _)
      · exact congrArg (· ≫ aMap K m') (fst_eq_snd_of_mono_eq _)
      · exact glue_key K m' _ _ pullback.condition
      · exact (glue_key K m' _ _ pullback.condition.symm).symm
      · exact congrArg (· ≫ bMap K m') (fst_eq_snd_of_mono_eq _))

theorem affine_nu0 : GaussianProper.affineInclusion ≫ nu0 K m' = aMap K m' :=
  (cover K).ι_glueMorphisms _ _ false

theorem jS_nu0 : jS K ≫ nu0 K m' = bMap K m' :=
  (cover K).ι_glueMorphisms _ _ true

end Ree.ComponentModel.Nu
