/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuScheme
import Suzuki.QuadraticGluedProper
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # Suzuki (ν): `ν₀` is a proper morphism over `K`; finite when injective

* `nu0_structure : ν₀ ≫ asCoverStructure = quadraticGluedCurveStructureMap n`;
* `nu0_isProper` (`IsProper.of_comp`; the leaf is proper over `K`,
  `quadraticGluedCurveStructureMap_isProper`, and `asCover` is separated, `asCoverStructure_proper`);
* `nu0_isFinite_of_injective`: injective ⇒ locally quasi-finite ⇒ finite (Mathlib
  `IsFinite.of_isProper_of_locallyQuasiFinite`), and `nu0_isIntegralHom_of_injective`.
-/
noncomputable section
namespace Suzuki.ComponentModel.Nu
open Suzuki Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits
  AlgebraicGeometry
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

/-- **`ν₀` is a morphism over `K`.** -/
theorem nu0_structure :
    nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc ≫ asCoverStructure K 2 m F₀ hFd M G G' hGc =
      quadraticGluedCurveStructureMap (K := K) n := by
  apply (cover (K := K) n).hom_ext
  rintro (_ | _)
  · change iA n ≫ _ = iA n ≫ _
    rw [← Category.assoc, affine_nu0, quadraticGluedAffineInclusion_over, aMap, Category.assoc,
      asCoverAffineChart_structure, coverAProjection, asAffineStructure, quadraticASCurveStructureMap,
      ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    change alpha n ha F₀ hF₀ G hG (algebraMap _ _ (algebraMap K[X] (asAffineRing K 2 F₀) (C k))) = _
    rw [alpha_of, alpha₁_of, phiPoly_C, LA_C]
    rfl
  · change jS n ≫ _ = jS n ≫ _
    rw [← Category.assoc, jS_nu0, bMap, Category.assoc, asCoverInfinityChart_structure, jS,
      Category.assoc, quadraticGluedInfinityInclusion_over, coverBProjection, asInfinityStructure,
      quadraticInfinityCurveStructureMap, iotaS, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro k
    change beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc
      (algebraMap _ _ (algebraMap K[X] (asInfinityRing K 2 m F₀) (C k))) = _
    rw [beta_of, beta₁_of, eval₂_C]
    exact IsScalarTower.algebraMap_apply K (LB K n) (LBs K n) k

instance nu0_isProper : IsProper (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) := by
  haveI : IsProper (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc ≫
      asCoverStructure K 2 m F₀ hFd M G G' hGc) := by
    rw [nu0_structure]
    exact quadraticGluedCurveStructureMap_isProper n
  exact IsProper.of_comp _ (asCoverStructure K 2 m F₀ hFd M G G' hGc)

theorem nu0_isFinite_of_injective
    (hinj : Function.Injective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc).base) :
    IsFinite (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) := by
  haveI : LocallyQuasiFinite (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
    LocallyQuasiFinite.of_injective hinj
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

theorem nu0_isIntegralHom_of_injective
    (hinj : Function.Injective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc).base) :
    IsIntegralHom (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) := by
  haveI := nu0_isFinite_of_injective n ha F₀ hF₀ G hG m hm hFd M hM G' hGc hinj
  infer_instance

end Suzuki.ComponentModel.Nu

#print axioms Suzuki.ComponentModel.Nu.nu0_structure
#print axioms Suzuki.ComponentModel.Nu.nu0_isProper
#print axioms Suzuki.ComponentModel.Nu.nu0_isFinite_of_injective
#print axioms Suzuki.ComponentModel.Nu.nu0_isIntegralHom_of_injective
