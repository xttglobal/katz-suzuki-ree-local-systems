/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuCover
import Ladic.SchemeBinaryDescent
import Ladic.SchemeBinaryIntersection
import Ladic.SchemeBinaryGluing

/-! # The Suzuki `ν₀`, scheme level: `ν₀ : quadraticGluedCurve n ⟶ asCover K 2 m F₀ …`

The leaf `E = quadraticGluedCurve n` is covered by its affine chart and by
`D(1 + z) ⊂` its chart at infinity (the points `z = −1`, i.e. `u = 1`, lie in the affine
chart). `ν₀` is glued from

* `aMap`: affine chart `≅` the affine chart of `asCover` (`Spec alpha`);
* `bMap`: `Spec LBs ⟶` the chart at infinity of `asCover` (`Spec beta`).
-/
noncomputable section
namespace Suzuki.ComponentModel.Nu
open Suzuki Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits
  AlgebraicGeometry
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
  (F₀ : K[X]) (hF₀ : F₀ = C a * X)
  (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))
  (m : ℕ) (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ 2 * m) (M : ℕ) (hM : h n + 1 ≤ 2 * M)
  (G' : asInfinityRing K 2 m F₀)
  (hGc : asInfinityOverlap hFd G' =
    asInfinityOverlap hFd (asInfinityCoordinate K 2 m F₀) ^ (2 * M) * asAffineOverlap G)

/-- The leaf. -/
abbrev E : Scheme := quadraticGluedCurve (K := K) n

/-- The cuspidal model. -/
abbrev T : Scheme := asCover K 2 m F₀ hFd M G G' hGc

/-- `Spec LBs ⟶ Spec LB`. -/
def iotaS : Spec (.of (LBs K n)) ⟶ quadraticInfinityCurve (K := K) n :=
  Spec.map (CommRingCat.ofHom (algebraMap (LB K n) (LBs K n)))

instance iotaS_open : IsOpenImmersion (iotaS (K := K) n) :=
  IsOpenImmersion.of_isLocalization (1 + zB K n)

/-- `Spec Tr ⟶ Spec LBs`. -/
def iotaT : Spec (.of (Tr K n)) ⟶ Spec (.of (LBs K n)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (LBs K n) (Tr K n)))

instance iotaT_open : IsOpenImmersion (iotaT (K := K) n) :=
  IsOpenImmersion.of_isLocalization (zs K n)

/-- `D(1 + z)` of the leaf chart at infinity, inside `E`. -/
def jS : Spec (.of (LBs K n)) ⟶ E (K := K) n :=
  iotaS n ≫ quadraticGluedInfinityInclusion n

instance jS_open : IsOpenImmersion (jS (K := K) n) := by
  unfold jS; infer_instance

/-- The leaf affine chart in `E`. -/
abbrev iA : quadraticASCurve (K := K) n ⟶ E (K := K) n := quadraticGluedAffineInclusion n

/-- `ν₀` on the affine chart. -/
def aMap : quadraticASCurve (K := K) n ⟶ T F₀ G m hFd M G' hGc :=
  Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG)) ≫
    asCoverAffineChart K 2 m F₀ hFd M G G' hGc

instance specAlpha_isIso :
    IsIso (Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG))) := by
  rw [← affineEquiv_toRingHom]
  exact (Scheme.Spec.mapIso (affineEquiv n ha F₀ hF₀ G hG).toCommRingCatIso.op).isIso_hom

instance aMap_open : IsOpenImmersion (aMap n ha F₀ hF₀ G hG m hFd M G' hGc) := by
  unfold aMap; infer_instance

/-- `ν₀` on `D(1 + z)` of the chart at infinity. -/
def bMap : Spec (.of (LBs K n)) ⟶ T F₀ G m hFd M G' hGc :=
  Spec.map (CommRingCat.ofHom (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)) ≫
    asCoverInfinityChart K 2 m F₀ hFd M G G' hGc

/-! ## Points -/

/-- `Spec LB_z ⟶ Spec LB`. -/
abbrev specLoc : Spec (.of (QuadraticInfinityOverlap K n)) ⟶ quadraticInfinityCurve (K := K) n :=
  Spec.map (CommRingCat.ofHom (algebraMap (LB K n) (QuadraticInfinityOverlap K n)))

theorem toInfinity_eq : quadraticCurveOverlapToInfinity (K := K) n =
    (affineAlgebraIso (quadraticOverlapEquiv (K := K) n)).hom ≫ specLoc n := rfl

theorem range_specLoc (y : quadraticInfinityCurve (K := K) n) :
    y ∈ Set.range (specLoc (K := K) n) ↔ zB K n ∉ y.asIdeal := by
  have hr := PrimeSpectrum.localization_away_comap_range (QuadraticInfinityOverlap K n) (zB K n)
  change y ∈ Set.range (PrimeSpectrum.comap
    (algebraMap (LB K n) (QuadraticInfinityOverlap K n))) ↔ _
  rw [hr]
  rfl

/-- A point of the chart at infinity with `z ∉ y` lies in the affine chart. -/
theorem infinity_mem_affine (y : quadraticInfinityCurve (K := K) n) (hy : zB K n ∉ y.asIdeal) :
    ∃ x, iA n x = quadraticGluedInfinityInclusion n y := by
  obtain ⟨v, hv⟩ := (range_specLoc n y).mpr hy
  let e := affineAlgebraIso (quadraticOverlapEquiv (K := K) n)
  refine ⟨quadraticCurveOverlapToAffine n (e.inv v), ?_⟩
  have h1 : quadraticCurveOverlapToInfinity n (e.inv v) = y := by
    change specLoc n (e.hom (e.inv v)) = y
    rw [← Scheme.Hom.comp_apply e.inv e.hom, Iso.inv_hom_id]
    exact hv
  rw [← h1, ← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply]
  exact congrArg (fun f => f (e.inv v)) (quadraticGluedCurve_glue_condition (K := K) n)

/-- A point of the affine chart which is also in the chart at infinity has `z ∉ y`. -/
theorem infinity_of_affine (x : quadraticASCurve (K := K) n)
    (y : quadraticInfinityCurve (K := K) n)
    (hxy : iA n x = quadraticGluedInfinityInclusion n y) : zB K n ∉ y.asIdeal := by
  obtain ⟨v, -, hv⟩ := (binaryGluing_eq_iff (quadraticCurveOverlapToAffine (K := K) n)
    (quadraticCurveOverlapToInfinity n) x y).mp hxy
  apply (range_specLoc n y).mp
  rw [toInfinity_eq, Scheme.Hom.comp_apply] at hv
  exact ⟨_, hv⟩

theorem range_iotaS (y : quadraticInfinityCurve (K := K) n) :
    y ∈ Set.range (iotaS (K := K) n) ↔ (1 + zB K n) ∉ y.asIdeal := by
  have hr := PrimeSpectrum.localization_away_comap_range (LBs K n) (1 + zB K n)
  change y ∈ Set.range (PrimeSpectrum.comap (algebraMap (LB K n) (LBs K n))) ↔ _
  rw [hr]
  rfl

/-- `E` is covered by the affine chart and `D(1 + z)`. -/
theorem curve_cover (x : E (K := K) n) :
    (∃ y, iA n y = x) ∨ (∃ b, jS n b = x) := by
  rcases binaryGluing_jointly_surjective (quadraticCurveOverlapToAffine (K := K) n)
    (quadraticCurveOverlapToInfinity n) x with ⟨y, hy⟩ | ⟨y, rfl⟩
  · exact Or.inl ⟨y, hy⟩
  · by_cases hz : zB K n ∈ y.asIdeal
    · right
      have hs : (1 + zB K n) ∉ y.asIdeal := by
        intro hs
        apply y.isPrime.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : LB K n) = (1 + zB K n) - zB K n := by ring
        rw [this]
        exact y.asIdeal.sub_mem hs hz
      obtain ⟨q, hq⟩ := (range_iotaS n y).mpr hs
      exact ⟨q, by rw [jS, Scheme.Hom.comp_apply]; exact congrArg _ hq⟩
    · obtain ⟨x', hx'⟩ := infinity_mem_affine n y hz
      exact Or.inl ⟨x', hx'⟩

/-- The cover of `E` by the affine chart and `D(1 + z)`. -/
def cover : (E (K := K) n).OpenCover :=
  Ladic.binaryOpenCover (iA n) (jS n) (curve_cover n)

/-! ## The gluing -/

/-- `Spec Tr ⟶` the leaf overlap `Spec LA_u`. -/
def ovMap : Spec (.of (Tr K n)) ⟶ quadraticCurveOverlap (K := K) n :=
  Spec.map (CommRingCat.ofHom ((ovT K n).comp (quadraticOverlapEquiv (K := K) n).toAlgHom.toRingHom))

theorem ovMap_toInfinity : ovMap n ≫ quadraticCurveOverlapToInfinity (K := K) n =
    iotaT n ≫ iotaS n := by
  rw [toInfinity_eq]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom
    (quadraticOverlapEquiv (K := K) n).symm.toAlgHom.toRingHom) ≫ specLoc n = _
  rw [iotaT, iotaS, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  refine RingHom.ext fun x => ?_
  change ovT K n (quadraticOverlapEquiv n ((quadraticOverlapEquiv n).symm
    (algebraMap (LB K n) (QuadraticInfinityOverlap K n) x))) = _
  rw [AlgEquiv.apply_symm_apply, ovT_of]
  rfl

theorem ovMap_toAffine_alpha : ovMap n ≫ quadraticCurveOverlapToAffine (K := K) n ≫
    Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG)) =
      Spec.map (CommRingCat.ofHom ((iotaA K n).comp (alpha n ha F₀ hF₀ G hG))) := by
  rw [ovMap, quadraticCurveOverlapToAffine, ← Spec.map_comp, ← Spec.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency true in
theorem charts_square :
    Spec.map (CommRingCat.ofHom ((iotaA K n).comp (alpha n ha F₀ hF₀ G hG))) ≫
        asCoverAffineChart K 2 m F₀ hFd M G G' hGc =
      Spec.map (CommRingCat.ofHom ((algebraMap (LBs K n) (Tr K n)).comp
        (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc))) ≫
        asCoverInfinityChart K 2 m F₀ hFd M G G' hGc := by
  have e1 : CommRingCat.ofHom ((iotaA K n).comp (alpha n ha F₀ hF₀ G hG)) =
      CommRingCat.ofHom (coverAOverlap (asAffineOverlap (O := K) (p := 2) (F := F₀)) 2 G) ≫
        CommRingCat.ofHom (psi₂ n ha F₀ hF₀ G hG) := by
    rw [← CommRingCat.ofHom_comp, psi₂_affine]
  have e2 : CommRingCat.ofHom ((algebraMap (LBs K n) (Tr K n)).comp
        (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)) =
      CommRingCat.ofHom (coverBOverlap (asAffineOverlap (O := K) (p := 2) (F := F₀))
        (asInfinityOverlap hFd) 2 (asInfinityCoordinate K 2 m F₀)
        (asInfinityCoordinate_isUnit hFd) M G G' hGc) ≫
        CommRingCat.ofHom (psi₂ n ha F₀ hF₀ G hG) := by
    rw [← CommRingCat.ofHom_comp, psi₂_infinity]
  have h1 := congrArg (fun f => Spec.map f ≫ asCoverAffineChart K 2 m F₀ hFd M G G' hGc) e1
  have h2 := congrArg (fun f => Spec.map f ≫ asCoverInfinityChart K 2 m F₀ hFd M G G' hGc) e2
  refine h1.trans (Eq.trans ?_ h2.symm)
  have hc := asCoverCharts_agree K 2 m F₀ hFd M G G' hGc
  have h3 := congrArg (fun f => Spec.map (CommRingCat.ofHom (psi₂ n ha F₀ hF₀ G hG)) ≫ f) hc
  simp only [Spec.map_comp, Category.assoc]
  exact h3

/-- **The gluing condition.** -/
theorem glue_key {Z : Scheme.{0}} (α : Z ⟶ quadraticASCurve (K := K) n)
    (β : Z ⟶ Spec (.of (LBs K n))) (hαβ : α ≫ iA n = β ≫ jS n) :
    α ≫ aMap n ha F₀ hF₀ G hG m hFd M G' hGc =
      β ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc := by
  have hrange : Set.range β ⊆ Set.range (iotaT (K := K) n) := by
    rintro _ ⟨z, rfl⟩
    have hz : iA n (α z) = quadraticGluedInfinityInclusion n (iotaS n (β z)) := by
      rw [← Scheme.Hom.comp_apply, hαβ, jS, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply]
    have hu := infinity_of_affine n (α z) _ hz
    have hr := PrimeSpectrum.localization_away_comap_range (Tr K n) (zs K n)
    have : β z ∈ Set.range (PrimeSpectrum.comap (algebraMap (LBs K n) (Tr K n))) := by
      rw [hr]
      intro hmem
      apply hu
      change zB K n ∈ (PrimeSpectrum.comap (algebraMap (LB K n) (LBs K n)) (β z)).asIdeal
      exact hmem
    exact this
  set l := IsOpenImmersion.lift (iotaT (K := K) n) β hrange
  have hl : l ≫ iotaT n = β := IsOpenImmersion.lift_fac _ _ _
  have pc : quadraticCurveOverlapToAffine (K := K) n ≫ iA n =
      quadraticCurveOverlapToInfinity n ≫ quadraticGluedInfinityInclusion n :=
    quadraticGluedCurve_glue_condition n
  have hα : α = l ≫ ovMap n ≫ quadraticCurveOverlapToAffine n := by
    rw [← cancel_mono (iA (K := K) n), hαβ, ← hl]
    simp only [Category.assoc]
    rw [pc, ← Category.assoc (ovMap n), ovMap_toInfinity, jS, Category.assoc]
  calc α ≫ aMap n ha F₀ hF₀ G hG m hFd M G' hGc
      = l ≫ (ovMap n ≫ quadraticCurveOverlapToAffine n ≫
          Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG))) ≫
            asCoverAffineChart K 2 m F₀ hFd M G G' hGc := by
        rw [hα, aMap]; simp only [Category.assoc]
    _ = l ≫ iotaT n ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc := by
        rw [ovMap_toAffine_alpha n ha F₀ hF₀ G hG,
          charts_square n ha F₀ hF₀ G hG m hm hFd M hM G' hGc, bMap, iotaT, ← Category.assoc
          (Spec.map (CommRingCat.ofHom (algebraMap (LBs K n) (Tr K n)))), ← Spec.map_comp]
        rfl
    _ = β ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc := by rw [← Category.assoc, hl]

/-- **`ν₀ : E ⟶ T`**. -/
def nu0 : E (K := K) n ⟶ T F₀ G m hFd M G' hGc :=
  (cover n).glueMorphisms (fun b => match b with
    | false => aMap n ha F₀ hF₀ G hG m hFd M G' hGc
    | true => bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) (by
      rintro (_ | _) (_ | _)
      · exact congrArg (· ≫ aMap n ha F₀ hF₀ G hG m hFd M G' hGc) (fst_eq_snd_of_mono_eq _)
      · exact glue_key n ha F₀ hF₀ G hG m hm hFd M hM G' hGc _ _ pullback.condition
      · exact (glue_key n ha F₀ hF₀ G hG m hm hFd M hM G' hGc _ _ pullback.condition.symm).symm
      · exact congrArg (· ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)
          (fst_eq_snd_of_mono_eq _))

theorem affine_nu0 : iA n ≫ nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc =
    aMap n ha F₀ hF₀ G hG m hFd M G' hGc :=
  (cover n).ι_glueMorphisms _ _ false

theorem jS_nu0 : jS n ≫ nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc =
    bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc :=
  (cover n).ι_glueMorphisms _ _ true

end Suzuki.ComponentModel.Nu

#print axioms Suzuki.ComponentModel.Nu.affineEquiv
#print axioms Suzuki.ComponentModel.Nu.beta
#print axioms Suzuki.ComponentModel.Nu.nu0
#print axioms Suzuki.ComponentModel.Nu.affine_nu0
#print axioms Suzuki.ComponentModel.Nu.jS_nu0
