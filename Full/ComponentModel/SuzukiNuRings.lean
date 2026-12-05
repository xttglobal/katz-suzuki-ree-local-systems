/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiCover
import Suzuki.QuadraticCurveGluing
import Suzuki.QuadraticInfinityGeneric

/-! # The Suzuki `ν₀`, ring level: the leaf curve onto the cuspidal Witt model

Fix a field `K` of characteristic two, `a ∈ Kˣ`, and the leaf phase
`(F₀, F₁) = Q_n(aZ) = (aZ, quadraticSecond n (aZ))`. The closed-fibre model is
`T = asCover K 2 m F₀ _ M G G' _` with `G = wittCoverG F₀ F₁`, `G' = wittCoverG' m M F₀ F₁`
(`F₀`, `G`, `G'` are kept as variables with equations, so that the caller can supply its
own presentation of the same data).

The leaf `E = quadraticGluedCurve n` has the affine chart `v² + v = u^{h+1} + u^{2h+1}`
(`LA`) and the chart at infinity `W² + W z^{h+1} = z + z^{h+1}` (`LB`), glued by
`z = 1/u`, `W = v z^{h+1}`.

* Affine chart (an isomorphism `affineEquiv : TA ≃+* LA`):
  `Z ↦ a⁻¹(u² + u)`, `Y₀ ↦ u`, `Y₁ ↦ v + u^{h+1} + u²` (`quadraticASPresentation`).
* Chart at infinity, on `D(1 + z) ⊂ Spec LB` (`LBs`, `σ = (1 + z)⁻¹`):
  `w ↦ a z² σ`, `V₀ ↦ a^m z^{2m−1} σ^m` (`beta₁`), and
  `V₁ ↦ a^M z^{2M−h−1} σ^M (W + 1 + z^{h−1})` (`beta`, in `SuzukiNuCover.lean`).

On `Tr = (LBs)_z` both factor through the overlap rings of `T` (`psi`, `psi₂`); the
second-level equation of `beta` is proved there (`LBs → Tr` is injective).
-/
noncomputable section
namespace Suzuki.ComponentModel.Nu
open Suzuki Polynomial Ladic Katz.ComponentModel
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

section Basic
variable (K : Type) [Field K] [CharP K 2]

theorem two_eq_zero_of_algebra (R : Type*) [CommRing R] [Algebra K R] : (2 : R) = 0 := by
  have h : (2 : K) = 0 := CharTwo.two_eq_zero
  have h2 : algebraMap K R 2 = 2 := map_ofNat _ 2
  rw [← h2, h, map_zero]

variable (n : ℕ)

/-! ## The leaf charts -/

/-- The leaf affine chart `K[u][v]/(v² + v − u^{h+1} − u^{2h+1})`. -/
abbrev LA := ASAlgebra (quadraticASPolynomial (K := K) n)
/-- `u`. -/
abbrev uA : LA K n := algebraMap K[X] (LA K n) X
/-- `v`. -/
abbrev vA : LA K n := AdjoinRoot.root _

theorem vA_eq : vA K n ^ 2 + vA K n -
    algebraMap K[X] (LA K n) (quadraticASPolynomial (K := K) n) = 0 := by
  have hh := AdjoinRoot.eval₂_root (asPolynomial (quadraticASPolynomial (K := K) n))
  rw [asPolynomial_eval₂] at hh
  exact hh

/-- The leaf chart at infinity `K[z][W]/(W² + z^{h+1} W − z − z^{h+1})`. -/
abbrev LB := QuadraticInfinityAlgebra K n
/-- `z`. -/
abbrev zB : LB K n := quadraticInfinityZ n
/-- `W`. -/
abbrev wB : LB K n := quadraticInfinityW n
/-- `D(1 + z)`. -/
abbrev LBs := Localization.Away (1 + zB K n)
/-- `σ = (1 + z)⁻¹`. -/
abbrev σs : LBs K n := IsLocalization.Away.invSelf (1 + zB K n)
/-- `z` in `LBs`. -/
abbrev zs : LBs K n := algebraMap (LB K n) (LBs K n) (zB K n)
/-- `W` in `LBs`. -/
abbrev ws : LBs K n := algebraMap (LB K n) (LBs K n) (wB K n)

theorem σs_spec : (1 + zs K n) * σs K n = 1 := by
  have h := IsLocalization.Away.mul_invSelf (S := LBs K n) (1 + zB K n)
  simpa only [map_add, map_one] using h

theorem ws_eq : ws K n ^ 2 + ws K n * zs K n ^ (h n + 1) = zs K n + zs K n ^ (h n + 1) := by
  have h := congrArg (algebraMap (LB K n) (LBs K n)) (quadraticInfinity_equation (K := K) n)
  simpa only [map_add, map_mul, map_pow] using h

/-! ## Polynomial identities -/

variable {K} (a : K)

/-- `X ↦ a⁻¹ (X² + X)`. -/
def phiPoly : K[X] →+* K[X] := (aeval (C a⁻¹ * (X ^ 2 + X) : K[X])).toRingHom

variable {a}

theorem phiPoly_C (k : K) : phiPoly a (C k) = C k := by
  simp [phiPoly]

theorem phiPoly_X : phiPoly a X = C a⁻¹ * (X ^ 2 + X) := by
  simp [phiPoly]

theorem phiPoly_F₀ (ha : a ≠ 0) : phiPoly a (C a * X) = X ^ 2 + X := by
  rw [map_mul, phiPoly_C, phiPoly_X, ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]

theorem map_quadraticSecond {R S : Type*} [CommRing R] [CommRing S] [CharP R 2] [CharP S 2]
    (f : R →+* S) (x : R) : f (quadraticSecond n x) = quadraticSecond n (f x) :=
  congrArg (fun w => w.coeff 1) (map_Q f n x)

theorem phiPoly_F₁ (ha : a ≠ 0) :
    phiPoly a (quadraticSecond n (C a * X)) = quadraticSecond n (X ^ 2 + X : K[X]) := by
  rw [map_quadraticSecond, phiPoly_F₀ ha]

/-- `quadraticSecond n (X² + X) − X² − X³ = P + c² + c`. -/
theorem intermediate_eq :
    quadraticSecond n (X ^ 2 + X : K[X]) - X ^ 2 - X ^ 3 =
      quadraticASPolynomial (K := K) n + quadraticASCorrection n ^ 2 + quadraticASCorrection n := by
  rw [← quadraticASIntermediate_eq]
  rfl

end Basic

/-! ## The affine chart: `TA ≃ LA` -/

section Affine
variable {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
  (F₀ : K[X]) (hF₀ : F₀ = C a * X)

/-- Level one of the affine chart map: `Z ↦ a⁻¹(u² + u)`, `Y₀ ↦ u`. -/
def alpha₁ : asAffineRing K 2 F₀ →+* LA K n :=
  AdjoinRoot.lift ((algebraMap K[X] (LA K n)).comp (phiPoly a)) (uA K n) (by
    subst hF₀
    rw [primeASPolynomial_eval₂, RingHom.comp_apply, phiPoly_F₀ ha, map_add, map_pow]
    linear_combination (-(uA K n)) * two_eq_zero_of_algebra K (LA K n))

include hF₀ in
theorem alpha₁_of (q : K[X]) :
    alpha₁ n ha F₀ hF₀ (algebraMap K[X] _ q) = algebraMap K[X] (LA K n) (phiPoly a q) :=
  AdjoinRoot.lift_of _

include hF₀ in
theorem alpha₁_root : alpha₁ n ha F₀ hF₀ (AdjoinRoot.root _) = uA K n :=
  AdjoinRoot.lift_root _

variable (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))

include hF₀ hG in
theorem alpha₁_G : alpha₁ n ha F₀ hF₀ G =
    algebraMap K[X] (LA K n) (quadraticASPolynomial (K := K) n + quadraticASCorrection n ^ 2 +
      quadraticASCorrection n) := by
  subst hG
  rw [← intermediate_eq, wittCoverG, map_sub, map_sub, map_pow, map_pow, alpha₁_of, alpha₁_root,
    phiPoly_F₁ n ha, map_sub, map_sub, map_pow, map_pow]

/-- The image of `Y₁`: `v + u^{h+1} + u²`. -/
abbrev Y₁A : LA K n := vA K n + algebraMap K[X] (LA K n) (quadraticASCorrection n)

/-- **The affine chart map** `TA = coverARing 2 G → LA`. -/
def alpha : coverARing 2 G →+* LA K n :=
  AdjoinRoot.lift (alpha₁ n ha F₀ hF₀) (Y₁A (K := K) n) (by
    rw [primeASPolynomial_eval₂, alpha₁_G n ha F₀ hF₀ G hG, map_add, map_add, map_pow]
    linear_combination vA_eq K n + (vA K n * algebraMap K[X] (LA K n) (quadraticASCorrection n) -
      vA K n - algebraMap K[X] (LA K n) (quadraticASCorrection n)) *
        two_eq_zero_of_algebra K (LA K n))

theorem alpha_of (x : asAffineRing K 2 F₀) :
    alpha n ha F₀ hF₀ G hG (algebraMap _ _ x) = alpha₁ n ha F₀ hF₀ x :=
  AdjoinRoot.lift_of _

theorem alpha_root : alpha n ha F₀ hF₀ G hG (AdjoinRoot.root _) = Y₁A (K := K) n :=
  AdjoinRoot.lift_root _

/-- `Y₀` in `TA`. -/
abbrev Y₀T : coverARing 2 G := algebraMap (asAffineRing K 2 F₀) (coverARing 2 G) (AdjoinRoot.root _)

/-- `K[X] → TA`, `X ↦ Y₀`. -/
abbrev baseInv : K[X] →+* coverARing 2 G :=
  Polynomial.eval₂RingHom (algebraMap K (coverARing 2 G)) (Y₀T F₀ G)

theorem TA_C (k : K) :
    algebraMap (asAffineRing K 2 F₀) (coverARing 2 G) (algebraMap K[X] _ (C k)) =
      algebraMap K (coverARing 2 G) k := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply K K[X] (asAffineRing K 2 F₀),
    ← IsScalarTower.algebraMap_apply K (asAffineRing K 2 F₀) (coverARing 2 G)]

include ha hF₀ in
theorem baseInv_phi :
    (baseInv F₀ G).comp (phiPoly a) =
      (algebraMap (asAffineRing K 2 F₀) (coverARing 2 G)).comp (algebraMap K[X] _) := by
  apply Polynomial.ringHom_ext
  · intro k
    rw [RingHom.comp_apply, RingHom.comp_apply, phiPoly_C, coe_eval₂RingHom, eval₂_C, TA_C]
  · rw [RingHom.comp_apply, RingHom.comp_apply, phiPoly_X]
    have h0 := AdjoinRoot.eval₂_root (primeASPolynomial 2 F₀)
    rw [primeASPolynomial_eval₂, ← AdjoinRoot.algebraMap_eq] at h0
    have h1 := congrArg (algebraMap (asAffineRing K 2 F₀) (coverARing 2 G)) h0
    rw [map_sub, map_sub, map_pow, map_zero] at h1
    have hF := congrArg (algebraMap K[X] (asAffineRing K 2 F₀)) hF₀
    rw [hF, map_mul, map_mul, TA_C] at h1
    have hc : algebraMap K (coverARing 2 G) a⁻¹ * algebraMap K (coverARing 2 G) a = 1 := by
      rw [← map_mul, inv_mul_cancel₀ ha, map_one]
    simp only [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X]
    linear_combination (algebraMap K (coverARing 2 G) a⁻¹) * h1 +
      (algebraMap (asAffineRing K 2 F₀) (coverARing 2 G) (algebraMap K[X] _ X)) * hc +
      (algebraMap K (coverARing 2 G) a⁻¹ * Y₀T F₀ G) * two_eq_zero_of_algebra K (coverARing 2 G)

/-- **The inverse of the affine chart map**: `u ↦ Y₀`, `v ↦ Y₁ + Y₀^{h+1} + Y₀²`. -/
def alphaInv : LA K n →+* coverARing 2 G :=
  AdjoinRoot.lift (baseInv F₀ G) (AdjoinRoot.root _ + baseInv F₀ G (quadraticASCorrection n)) (by
    rw [asPolynomial_eval₂]
    have h0 := AdjoinRoot.eval₂_root (primeASPolynomial 2 G)
    rw [primeASPolynomial_eval₂, ← AdjoinRoot.algebraMap_eq] at h0
    have e1 : baseInv F₀ G (quadraticSecond n (X ^ 2 + X)) =
        algebraMap (asAffineRing K 2 F₀) (coverARing 2 G)
          (algebraMap K[X] _ (quadraticSecond n (C a * X))) := by
      rw [← phiPoly_F₁ n ha, ← RingHom.comp_apply (baseInv F₀ G), baseInv_phi ha F₀ hF₀ G,
        RingHom.comp_apply]
    have hGv : algebraMap (asAffineRing K 2 F₀) (coverARing 2 G) G =
        baseInv F₀ G (quadraticASPolynomial (K := K) n + quadraticASCorrection n ^ 2 +
          quadraticASCorrection n) := by
      rw [← intermediate_eq, map_sub, map_sub, e1, hG, wittCoverG, map_sub, map_sub, map_pow,
        map_pow, map_pow, map_pow]
      simp only [coe_eval₂RingHom, eval₂_X]
    rw [hGv, map_add, map_add, map_pow] at h0
    linear_combination h0 + (AdjoinRoot.root (primeASPolynomial 2 G) *
      baseInv F₀ G (quadraticASCorrection n) + AdjoinRoot.root (primeASPolynomial 2 G) +
      baseInv F₀ G (quadraticASCorrection n) ^ 2 + baseInv F₀ G (quadraticASCorrection n)) *
        two_eq_zero_of_algebra K (coverARing 2 G))

theorem alphaInv_of (q : K[X]) :
    alphaInv n ha F₀ hF₀ G hG (algebraMap K[X] (LA K n) q) = baseInv F₀ G q := by
  rw [AdjoinRoot.algebraMap_eq]
  exact AdjoinRoot.lift_of _

theorem alphaInv_root : alphaInv n ha F₀ hF₀ G hG (vA K n) =
    AdjoinRoot.root _ + baseInv F₀ G (quadraticASCorrection n) :=
  AdjoinRoot.lift_root _

include hG in
theorem alpha_eq : Y₁A (K := K) n ^ 2 - Y₁A (K := K) n - alpha₁ n ha F₀ hF₀ G = 0 := by
  have h := AdjoinRoot.eval₂_root (primeASPolynomial 2 G)
  have h2 := congrArg (alpha n ha F₀ hF₀ G hG) h
  rw [primeASPolynomial_eval₂, map_sub, map_sub, map_pow, alpha_root, map_zero,
    ← AdjoinRoot.algebraMap_eq, alpha_of] at h2
  exact h2

theorem LA_C (k : K) : algebraMap K[X] (LA K n) (C k) = algebraMap K (LA K n) k := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

theorem alpha_baseInv :
    (alpha n ha F₀ hF₀ G hG).comp (baseInv F₀ G) = algebraMap K[X] (LA K n) := by
  apply Polynomial.ringHom_ext
  · intro k
    rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C, ← TA_C, alpha_of, alpha₁_of, phiPoly_C]
  · rw [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X, alpha_of, alpha₁_root]

theorem alpha_comp_alphaInv :
    (alpha n ha F₀ hF₀ G hG).comp (alphaInv n ha F₀ hF₀ G hG) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro q
    rw [RingHom.comp_apply, RingHom.comp_apply, ← AdjoinRoot.algebraMap_eq, alphaInv_of,
      ← RingHom.comp_apply, alpha_baseInv, RingHom.comp_apply, RingHom.id_apply]
  · change alpha n ha F₀ hF₀ G hG (alphaInv n ha F₀ hF₀ G hG (vA K n)) = vA K n
    rw [alphaInv_root, map_add, alpha_root, ← RingHom.comp_apply, alpha_baseInv]
    linear_combination (algebraMap K[X] (LA K n) (quadraticASCorrection n)) *
      two_eq_zero_of_algebra K (LA K n)

theorem alphaInv_comp_alpha :
    (alphaInv n ha F₀ hF₀ G hG).comp (alpha n ha F₀ hF₀ G hG) = RingHom.id _ := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro q
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, ← AdjoinRoot.algebraMap_eq, alpha_of, alpha₁_of,
        alphaInv_of, ← RingHom.comp_apply (baseInv F₀ G), baseInv_phi ha F₀ hF₀ G,
        RingHom.comp_apply]
    · simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [← AdjoinRoot.algebraMap_eq, alpha_of, alpha₁_root]
      change alphaInv n ha F₀ hF₀ G hG (algebraMap K[X] (LA K n) X) = _
      rw [alphaInv_of, coe_eval₂RingHom, eval₂_X]
  · rw [RingHom.comp_apply, alpha_root, map_add, alphaInv_root, alphaInv_of, RingHom.id_apply]
    linear_combination (baseInv F₀ G (quadraticASCorrection n)) *
      two_eq_zero_of_algebra K (coverARing 2 G)

/-- **The affine chart isomorphism** `TA ≃+* LA`. -/
def affineEquiv : coverARing 2 G ≃+* LA K n :=
  RingEquiv.ofRingHom (alpha n ha F₀ hF₀ G hG) (alphaInv n ha F₀ hF₀ G hG)
    (alpha_comp_alphaInv n ha F₀ hF₀ G hG) (alphaInv_comp_alpha n ha F₀ hF₀ G hG)

theorem affineEquiv_toRingHom :
    (affineEquiv n ha F₀ hF₀ G hG).toRingHom = alpha n ha F₀ hF₀ G hG := rfl

end Affine

/-! ## The triple overlap `Tr = (LBs)_z` -/

section Overlap
variable (K : Type) [Field K] [CharP K 2] (n : ℕ)

/-- `Tr = (LBs)_z`. -/
abbrev Tr := Localization.Away (zs K n)
/-- `z` in `Tr`. -/
abbrev Zt : Tr K n := algebraMap (LBs K n) (Tr K n) (zs K n)
/-- `z⁻¹` in `Tr`. -/
abbrev Zi : Tr K n := IsLocalization.Away.invSelf (zs K n)
/-- `σ` in `Tr`. -/
abbrev St : Tr K n := algebraMap (LBs K n) (Tr K n) (σs K n)
/-- `W` in `Tr`. -/
abbrev Wt : Tr K n := algebraMap (LBs K n) (Tr K n) (ws K n)

theorem Zt_mul : Zt K n * Zi K n = 1 := IsLocalization.Away.mul_invSelf _

theorem St_spec : (1 + Zt K n) * St K n = 1 := by
  have h := congrArg (algebraMap (LBs K n) (Tr K n)) (σs_spec K n)
  simpa only [map_mul, map_add, map_one] using h

theorem one_add_zB_ne_zero : (1 + zB K n) ≠ 0 := by
  have h : (1 + zB K n) = algebraMap K[X] (LB K n) (1 + X) := by
    rw [map_add, map_one]; rfl
  rw [h, Ne, ← map_zero (algebraMap K[X] (LB K n))]
  intro h'
  have h2 := quadraticInfinityAlgebra_base_injective (K := K) n h'
  have := congrArg (fun q : K[X] => q.coeff 1) h2
  simp [Polynomial.coeff_one] at this

theorem iota_injective : Function.Injective (algebraMap (LBs K n) (Tr K n)) := by
  haveI : IsDomain (LB K n) := quadraticInfinityAlgebra_isDomain n
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors (one_add_zB_ne_zero K n)
  haveI : IsDomain (LBs K n) := IsLocalization.isDomain_localization hle
  have hz : zs K n ≠ 0 := by
    rw [Ne, ← map_zero (algebraMap (LB K n) (LBs K n))]
    intro h'
    have h2 := IsLocalization.injective (LBs K n) hle h'
    have h3 : algebraMap K[X] (LB K n) X = algebraMap K[X] (LB K n) 0 := by
      rw [map_zero]; exact h2
    exact X_ne_zero (quadraticInfinityAlgebra_base_injective (K := K) n h3)
  exact IsLocalization.injective (Tr K n) (powers_le_nonZeroDivisors_of_noZeroDivisors hz)

theorem iota_K (k : K) : algebraMap (LBs K n) (Tr K n) (algebraMap K (LBs K n) k) =
    algebraMap K (Tr K n) k :=
  (IsScalarTower.algebraMap_apply K (LBs K n) (Tr K n) k).symm

/-- The leaf overlap `LB_z` into `Tr`. -/
def ovT : QuadraticInfinityOverlap K n →+* Tr K n :=
  IsLocalization.Away.lift (zB K n) (S := QuadraticInfinityOverlap K n)
    (g := (algebraMap (LBs K n) (Tr K n)).comp (algebraMap (LB K n) (LBs K n)))
    (IsLocalization.Away.algebraMap_isUnit (S := Tr K n) (zs K n))

theorem ovT_of (x : LB K n) :
    ovT K n (algebraMap (LB K n) (QuadraticInfinityOverlap K n) x) =
      algebraMap (LBs K n) (Tr K n) (algebraMap (LB K n) (LBs K n) x) :=
  IsLocalization.lift_eq _ _

theorem ovT_inv : ovT K n (quadraticInfinityOverlapZInv n) = Zi K n := by
  have h1 : Zt K n * ovT K n (quadraticInfinityOverlapZInv n) = 1 := by
    rw [show Zt K n = ovT K n (algebraMap (LB K n) (QuadraticInfinityOverlap K n) (zB K n)) from
      (ovT_of K n _).symm, ← map_mul]
    rw [show algebraMap (LB K n) (QuadraticInfinityOverlap K n) (zB K n) *
      quadraticInfinityOverlapZInv n = 1 from IsLocalization.Away.mul_invSelf _, map_one]
  calc ovT K n (quadraticInfinityOverlapZInv n)
      = (Zt K n * Zi K n) * ovT K n (quadraticInfinityOverlapZInv n) := by
        rw [Zt_mul, one_mul]
    _ = Zi K n * (Zt K n * ovT K n (quadraticInfinityOverlapZInv n)) := by ring
    _ = Zi K n := by rw [h1, mul_one]

/-- The leaf affine chart into `Tr` (through the leaf overlap). -/
def iotaA : LA K n →+* Tr K n :=
  (ovT K n).comp ((quadraticOverlapEquiv (K := K) n).toAlgHom.toRingHom.comp
    (algebraMap (LA K n) (QuadraticAffineOverlap K n)))

theorem iotaA_u : iotaA K n (uA K n) = Zi K n := by
  change ovT K n (quadraticOverlapEquiv n (quadraticAffineOverlapU n)) = _
  rw [quadraticOverlapEquiv_U, ovT_inv]

theorem iotaA_v : iotaA K n (vA K n) = Wt K n * Zi K n ^ (h n + 1) := by
  change ovT K n (quadraticOverlapEquiv n (quadraticAffineOverlapV n)) = _
  rw [quadraticOverlapEquiv_V, map_mul, map_pow, ovT_inv]
  change ovT K n (algebraMap (LB K n) (QuadraticInfinityOverlap K n) (wB K n)) * _ = _
  rw [ovT_of]

theorem iotaA_K (k : K) : iotaA K n (algebraMap K (LA K n) k) = algebraMap K (Tr K n) k := by
  change ovT K n (quadraticOverlapEquiv n (algebraMap (LA K n) (QuadraticAffineOverlap K n)
    (algebraMap K (LA K n) k))) = _
  rw [← IsScalarTower.algebraMap_apply, AlgEquiv.commutes,
    IsScalarTower.algebraMap_apply K (LB K n) (QuadraticInfinityOverlap K n), ovT_of,
    ← IsScalarTower.algebraMap_apply K (LB K n) (LBs K n), iota_K]

theorem iotaA_poly (q : K[X]) : iotaA K n (algebraMap K[X] (LA K n) q) =
    q.eval₂ (algebraMap K (Tr K n)) (Zi K n) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, eval₂_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, LA_C, iotaA_K, iotaA_u,
      eval₂_mul, eval₂_C, eval₂_X_pow]

variable {K} {a : K} (ha : a ≠ 0)

/-- `w = a z² σ` as a unit of `Tr`. -/
def wTunit : (Tr K n)ˣ where
  val := algebraMap K (Tr K n) a * Zt K n ^ 2 * St K n
  inv := algebraMap K (Tr K n) a⁻¹ * Zi K n ^ 2 * (1 + Zt K n)
  val_inv := by
    have hA : algebraMap K (Tr K n) a * algebraMap K (Tr K n) a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rw [show algebraMap K (Tr K n) a * Zt K n ^ 2 * St K n *
        (algebraMap K (Tr K n) a⁻¹ * Zi K n ^ 2 * (1 + Zt K n)) =
        (algebraMap K (Tr K n) a * algebraMap K (Tr K n) a⁻¹) * (Zt K n * Zi K n) ^ 2 *
          ((1 + Zt K n) * St K n) by ring, hA, Zt_mul, St_spec]
    ring
  inv_val := by
    have hA : algebraMap K (Tr K n) a * algebraMap K (Tr K n) a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    rw [show algebraMap K (Tr K n) a⁻¹ * Zi K n ^ 2 * (1 + Zt K n) *
        (algebraMap K (Tr K n) a * Zt K n ^ 2 * St K n) =
        (algebraMap K (Tr K n) a * algebraMap K (Tr K n) a⁻¹) * (Zt K n * Zi K n) ^ 2 *
          ((1 + Zt K n) * St K n) by ring, hA, Zt_mul, St_spec]
    ring

variable (F₀ : K[X]) (hF₀ : F₀ = C a * X)

/-- **The overlap map** `asOverlapRing K 2 F₀ → Tr`: `T ↦ a z² σ`, `W ↦ z⁻¹`. -/
def psi : asOverlapRing K 2 F₀ →+* Tr K n :=
  AdjoinRoot.lift (LaurentPolynomial.eval₂ (algebraMap K (Tr K n)) (wTunit n ha)) (Zi K n) (by
    subst hF₀
    rw [primeASPolynomial_eval₂]
    simp only [asOpposite, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X, map_mul,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, zpow_neg_one]
    change Zi K n ^ 2 - Zi K n - algebraMap K (Tr K n) a *
      (algebraMap K (Tr K n) a⁻¹ * Zi K n ^ 2 * (1 + Zt K n)) = 0
    have hA : algebraMap K (Tr K n) a * algebraMap K (Tr K n) a⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ ha, map_one]
    linear_combination (-(Zi K n ^ 2 * (1 + Zt K n))) * hA + (-(Zi K n)) * Zt_mul K n +
      (-(Zi K n)) * two_eq_zero_of_algebra K (Tr K n))

theorem psi_laurent :
    (psi n ha F₀ hF₀).comp (algebraMap K[T;T⁻¹] (asOverlapRing K 2 F₀)) =
      LaurentPolynomial.eval₂ (algebraMap K (Tr K n)) (wTunit n ha) := by
  refine RingHom.ext fun x => ?_
  simp only [RingHom.comp_apply, AdjoinRoot.algebraMap_eq, psi, AdjoinRoot.lift_of]

theorem psi_root : psi n ha F₀ hF₀ (AdjoinRoot.root _) = Zi K n :=
  AdjoinRoot.lift_root _

/-- **Affine half of the level-one gluing identity.** -/
theorem psi_affine :
    (psi n ha F₀ hF₀).comp (asAffineOverlap (O := K) (p := 2) (F := F₀)) =
      (iotaA K n).comp (alpha₁ n ha F₀ hF₀) := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, asAffineOverlap_base,
      ← RingHom.comp_assoc, psi_laurent]
    apply Polynomial.ringHom_ext
    · intro k
      simp only [RingHom.comp_apply, asOpposite, coe_eval₂RingHom, eval₂_C,
        LaurentPolynomial.eval₂_C]
      rw [alpha₁_of, phiPoly_C, LA_C, iotaA_K]
    · simp only [RingHom.comp_apply, asOpposite, coe_eval₂RingHom, eval₂_X]
      rw [LaurentPolynomial.eval₂_T, zpow_neg_one, alpha₁_of,
        phiPoly_X, iotaA_poly]
      simp only [eval₂_mul, eval₂_C, eval₂_add, eval₂_pow, eval₂_X]
      change algebraMap K (Tr K n) a⁻¹ * Zi K n ^ 2 * (1 + Zt K n) = _
      linear_combination (algebraMap K (Tr K n) a⁻¹ * Zi K n) * Zt_mul K n
  · rw [RingHom.comp_apply, RingHom.comp_apply, asAffineOverlap_root, psi_root, alpha₁_root,
      iotaA_u]

/-! ### Level one at infinity -/

variable (m : ℕ) (hm : 1 ≤ m)

/-- `w ↦ a z² σ`. -/
abbrev wS : LBs K n := algebraMap K (LBs K n) a * zs K n ^ 2 * σs K n
/-- `V₀ ↦ a^m z^{2m−1} σ^m`. -/
abbrev V0S : LBs K n := algebraMap K (LBs K n) a ^ m * zs K n ^ (2 * m - 1) * σs K n ^ m

/-- **Level one of the chart at infinity**: `w ↦ a z² σ`, `V₀ ↦ a^m z^{2m−1} σ^m`. -/
def beta₁ : asInfinityRing K 2 m F₀ →+* LBs K n :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom (algebraMap K (LBs K n)) (wS n (a := a)))
    (V0S n (a := a) m) (by
    subst hF₀
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [asInfinityPolynomial, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C,
      eval₂_X, asReflect, show (C a * X : K[X]) = C a * X ^ 1 by rw [pow_one],
      reflect_C_mul_X_pow, revAt_le (by omega)]
    simp only [coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X_pow]
    have e1 : (2 - 1) * (m' + 1) = m' + 1 := by omega
    have e2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
    simp only [V0S, wS, e1, e2]
    linear_combination (algebraMap K (LBs K n) a ^ (2 * m' + 2) * zs K n ^ (4 * m' + 2) *
        σs K n ^ (2 * m' + 1)) * σs_spec K n +
      (-(algebraMap K (LBs K n) a ^ (2 * m' + 2) * zs K n ^ (4 * m' + 2) *
        σs K n ^ (2 * m' + 1) * zs K n * σs K n)) * two_eq_zero_of_algebra K (LBs K n))

theorem beta₁_of (q : K[X]) : beta₁ n F₀ hF₀ m hm (algebraMap K[X] _ q) =
    q.eval₂ (algebraMap K (LBs K n)) (wS n (a := a)) :=
  AdjoinRoot.lift_of _

theorem beta₁_root : beta₁ n F₀ hF₀ m hm (AdjoinRoot.root _) = V0S n (a := a) m :=
  AdjoinRoot.lift_root _

theorem iota_wS : algebraMap (LBs K n) (Tr K n) (wS n (a := a)) = (wTunit n ha : Tr K n) := by
  rw [map_mul, map_mul, map_pow, iota_K]
  rfl

variable (hFd : F₀.natDegree ≤ 2 * m)

/-- **Infinity half of the level-one gluing identity.** -/
theorem psi_infinity :
    (psi n ha F₀ hF₀).comp (asInfinityOverlap hFd) =
      (algebraMap (LBs K n) (Tr K n)).comp (beta₁ n F₀ hF₀ m hm) := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, asInfinityOverlap_base,
      ← RingHom.comp_assoc, psi_laurent]
    apply Polynomial.ringHom_ext
    · intro k
      simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_C,
        LaurentPolynomial.eval₂_C]
      rw [beta₁_of, eval₂_C, iota_K]
    · simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_X]
      rw [LaurentPolynomial.eval₂_T, zpow_one, beta₁_of, eval₂_X,
        iota_wS]
  · rw [RingHom.comp_apply, RingHom.comp_apply, asInfinityOverlap_root, map_mul,
      primeASGenerator, psi_root, ← RingHom.comp_apply (psi n ha F₀ hF₀), psi_laurent,
      beta₁_root]
    change Zi K n * LaurentPolynomial.eval₂ _ _ (LaurentPolynomial.T (m : ℤ)) = _
    rw [LaurentPolynomial.eval₂_T_n]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e2 : 2 * (m' + 1) - 1 = 2 * m' + 1 := by omega
    rw [map_mul, map_mul, map_pow, map_pow, map_pow, iota_K, e2]
    change Zi K n * (algebraMap K (Tr K n) a * Zt K n ^ 2 * St K n) ^ (m' + 1) = _
    linear_combination (algebraMap K (Tr K n) a ^ (m' + 1) * Zt K n ^ (2 * m' + 1) *
      St K n ^ (m' + 1)) * Zt_mul K n

end Overlap

end Suzuki.ComponentModel.Nu
