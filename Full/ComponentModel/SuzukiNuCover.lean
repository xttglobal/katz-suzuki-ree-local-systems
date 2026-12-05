/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuRings

/-! # The Suzuki `ν₀`, ring level, second Witt level

The second-level chart maps of `ν₀`:

* `beta : coverBRing 2 w M G' → LBs`, `V₁ ↦ a^M z^{2M−h−1} σ^M (W + 1 + z^{h−1})`; its
  equation is checked on `Tr` (`iota_injective`) from the overlap identity `hGc`;
* `psi₂ : coverCRing … → Tr` with `psi₂ ∘ coverAOverlap = iotaA ∘ alpha` and
  `psi₂ ∘ coverBOverlap = ι ∘ beta` (the gluing identities of `ν₀`).
-/
noncomputable section
namespace Suzuki.ComponentModel.Nu
open Suzuki Polynomial Ladic Katz.ComponentModel
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

/-- `a^M z^N σ^M (W + 1 + z^H) = (a z² σ)^M (W z^{-(H+2)} + z^{-(H+2)} + z^{-2})`. -/
theorem key_abs {R : Type*} [CommRing R] (A Z Zi S W : R) (M N H : ℕ)
    (hMN : 2 * M = N + (H + 2)) (hZ : Z * Zi = 1) :
    A ^ M * Z ^ N * S ^ M * (W + 1 + Z ^ H) =
      (A * Z ^ 2 * S) ^ M * (W * Zi ^ (H + 2) + (Zi ^ (H + 2) + Zi ^ 2)) := by
  have e : (A * Z ^ 2 * S) ^ M = A ^ M * S ^ M * Z ^ N * Z ^ (H + 2) := by
    rw [mul_pow, mul_pow, ← pow_mul, hMN, pow_add]
    ring
  rw [e]
  have h1 : (Z * Zi) ^ (H + 2) = 1 := by rw [hZ, one_pow]
  have h2 : (Z * Zi) ^ 2 = 1 := by rw [hZ, one_pow]
  linear_combination (-(A ^ M * S ^ M * Z ^ N * (W + 1))) * h1 +
    (-(A ^ M * S ^ M * Z ^ N * Z ^ H)) * h2

section Roots
variable {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Nontrivial A] [Nontrivial L]
  (u : A →+* L) (v : B →+* L) (p : ℕ) [Fact p.Prime] (s : B) (hs : IsUnit (v s)) (M : ℕ)
  (G : A) (G' : B) (hG : v G' = v s ^ (p * M) * u G)

theorem nu_coverAOverlap_root :
    coverAOverlap u p G (AdjoinRoot.root (primeASPolynomial p G)) = AdjoinRoot.root _ := by
  letI := u.toAlgebra
  exact primeASTensorForward_generator p (B := L) G

theorem nu_coverBOverlap_root :
    coverBOverlap u v p s hs M G G' hG (AdjoinRoot.root (coverPoly p s M G')) =
      primeASGenerator p (u G) * algebraMap L _ ((hs.unit ^ M : Lˣ) : L) := by
  letI := v.toAlgebra
  change scaledASForward p (u G) (hs.unit ^ M)
    (AdjoinRoot.algEquivOfEq _ _ _ (coverPoly_map u v p s hs M G G' hG)
      (Ree.InfinityChart.rootBaseChange (B := L) (coverPoly p s M G')
        (TensorProduct.tmul B 1 (AdjoinRoot.root _)))) = _
  rw [Ree.InfinityChart.rootBaseChange_root]
  exact (congrArg (scaledASForward p (u G) (hs.unit ^ M))
    (AdjoinRoot.algEquivOfEq_root _ _ _)).trans (scaledASForward_root _ _ _)

end Roots

section Cover
variable {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
  (F₀ : K[X]) (hF₀ : F₀ = C a * X)
  (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))
  (m : ℕ) (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ 2 * m) (M : ℕ) (hM : h n + 1 ≤ 2 * M)
  (G' : asInfinityRing K 2 m F₀)
  (hGc : asInfinityOverlap hFd G' =
    asInfinityOverlap hFd (asInfinityCoordinate K 2 m F₀) ^ (2 * M) * asAffineOverlap G)

/-- `V₁ ↦ a^M z^{2M−h−1} σ^M (W + 1 + z^{h−1})`. -/
abbrev V1S : LBs K n :=
  algebraMap K (LBs K n) a ^ M * zs K n ^ (2 * M - (h n + 1)) * σs K n ^ M *
    (ws K n + 1 + zs K n ^ (h n - 1))

include hM in
theorem iota_V1S :
    algebraMap (LBs K n) (Tr K n) (V1S n (a := a) M) =
      (wTunit n ha : Tr K n) ^ M * iotaA K n (Y₁A (K := K) n) := by
  have hh : 1 ≤ h n := Nat.one_le_two_pow
  obtain ⟨H, hH⟩ : ∃ H, h n = H + 1 := ⟨h n - 1, by omega⟩
  rw [map_add, iotaA_v, iotaA_poly, quadraticASCorrection]
  simp only [eval₂_add, eval₂_X_pow]
  rw [map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, iota_K, map_add, map_add, map_one,
    map_pow, show h n - 1 = H by omega, show h n + 1 = H + 2 by omega]
  have hMN : 2 * M = (2 * M - (H + 2)) + (H + 2) := by omega
  exact key_abs _ _ _ _ _ M _ H hMN (Zt_mul K n)

include ha hF₀ hm hG hM hGc in
theorem beta_equation :
    (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G').eval₂ (beta₁ n F₀ hF₀ m hm)
      (V1S n (a := a) M) = 0 := by
  apply iota_injective K n
  rw [map_zero, coverPoly, eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C,
    eval₂_X, map_sub, map_sub, map_mul, map_pow, map_pow]
  have hs : beta₁ n F₀ hF₀ m hm (asInfinityCoordinate K 2 m F₀) = wS n (a := a) := by
    rw [asInfinityCoordinate, beta₁_of, eval₂_X]
  have hG' : algebraMap (LBs K n) (Tr K n) (beta₁ n F₀ hF₀ m hm G') =
      (wTunit n ha : Tr K n) ^ (2 * M) * iotaA K n (alpha₁ n ha F₀ hF₀ G) := by
    rw [← RingHom.comp_apply, ← psi_infinity n ha F₀ hF₀ m hm hFd, RingHom.comp_apply, hGc,
      map_mul, map_pow, ← RingHom.comp_apply (psi n ha F₀ hF₀) (asInfinityOverlap hFd),
      psi_infinity n ha F₀ hF₀ m hm hFd, RingHom.comp_apply, hs, iota_wS n ha,
      ← RingHom.comp_apply (psi n ha F₀ hF₀), psi_affine, RingHom.comp_apply]
  have hY := congrArg (iotaA K n) (alpha_eq n ha F₀ hF₀ G hG)
  rw [map_sub, map_sub, map_pow, map_zero] at hY
  rw [map_pow, hs, iota_wS n ha, hG', iota_V1S n ha M hM, show (2 - 1) * M = M by omega]
  linear_combination (-((wTunit n ha : Tr K n) ^ (2 * M))) * hY +
    ((wTunit n ha : Tr K n) ^ (2 * M) * (iotaA K n (Y₁A (K := K) n) ^ 2 -
      iotaA K n (Y₁A (K := K) n) - iotaA K n (alpha₁ n ha F₀ hF₀ G))) *
        two_eq_zero_of_algebra K (Tr K n)

/-- **The chart at infinity of `ν₀`** `coverBRing 2 w M G' → LBs`. -/
def beta : coverBRing 2 (asInfinityCoordinate K 2 m F₀) M G' →+* LBs K n :=
  AdjoinRoot.lift (beta₁ n F₀ hF₀ m hm) (V1S n (a := a) M)
    (beta_equation n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)

theorem beta_of (x : asInfinityRing K 2 m F₀) :
    beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc (algebraMap _ _ x) = beta₁ n F₀ hF₀ m hm x :=
  AdjoinRoot.lift_of _

theorem beta_root :
    beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc (AdjoinRoot.root _) = V1S n (a := a) M :=
  AdjoinRoot.lift_root _

/-- **The second-level overlap map** `coverCRing → Tr`, `Y ↦ iotaA (v + u^{h+1} + u²)`. -/
def psi₂ : coverCRing (asAffineOverlap (O := K) (p := 2) (F := F₀)) 2 G →+* Tr K n :=
  AdjoinRoot.lift (psi n ha F₀ hF₀) (iotaA K n (Y₁A (K := K) n)) (by
    rw [primeASPolynomial_eval₂, ← RingHom.comp_apply (psi n ha F₀ hF₀), psi_affine,
      RingHom.comp_apply]
    have hY := congrArg (iotaA K n) (alpha_eq n ha F₀ hF₀ G hG)
    rw [map_sub, map_sub, map_pow, map_zero] at hY
    exact hY)

theorem psi₂_affine :
    (psi₂ n ha F₀ hF₀ G hG).comp (coverAOverlap (asAffineOverlap (O := K) (p := 2) (F := F₀)) 2 G) =
      (iotaA K n).comp (alpha n ha F₀ hF₀ G hG) := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, coverAOverlap_base, ← RingHom.comp_assoc]
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      AdjoinRoot.algebraMap_eq]
    change psi₂ n ha F₀ hF₀ G hG (AdjoinRoot.of _ _) = _
    rw [psi₂, AdjoinRoot.lift_of, alpha_of, ← RingHom.comp_apply,
      psi_affine, RingHom.comp_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nu_coverAOverlap_root, psi₂,
      AdjoinRoot.lift_root, alpha_root]

theorem psi₂_infinity :
    (psi₂ n ha F₀ hF₀ G hG).comp (coverBOverlap (asAffineOverlap (O := K) (p := 2) (F := F₀))
      (asInfinityOverlap hFd) 2 (asInfinityCoordinate K 2 m F₀) (asInfinityCoordinate_isUnit hFd)
        M G G' hGc) =
      (algebraMap (LBs K n) (Tr K n)).comp (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) := by
  apply AdjoinRoot.ringHom_ext
  · rw [RingHom.comp_assoc, ← AdjoinRoot.algebraMap_eq, coverBOverlap_base, ← RingHom.comp_assoc]
    apply RingHom.ext
    intro x
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
      AdjoinRoot.algebraMap_eq]
    change psi₂ n ha F₀ hF₀ G hG (AdjoinRoot.of _ _) = _
    rw [psi₂, AdjoinRoot.lift_of, beta_of, ← RingHom.comp_apply,
      psi_infinity n ha F₀ hF₀ m hm hFd, RingHom.comp_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, nu_coverBOverlap_root, map_mul, psi₂,
      primeASGenerator, AdjoinRoot.lift_root, beta_root, iota_V1S n ha M hM,
      AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, Units.val_pow_eq_pow_val, map_pow,
      IsUnit.unit_spec, ← RingHom.comp_apply (psi n ha F₀ hF₀) (asInfinityOverlap hFd),
      psi_infinity n ha F₀ hF₀ m hm hFd, RingHom.comp_apply, asInfinityCoordinate, beta₁_of,
      eval₂_X, iota_wS n ha, mul_comm]

end Cover

end Suzuki.ComponentModel.Nu
