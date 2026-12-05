/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiCover

/-! # Maps from the Witt infinity chart into a domain that kill the coordinate

`R = coverBRing 2 s M (wittCoverG' m M F₀ F₁)` over `B = asInfinityRing O 2 m F₀`.
If `deg F₀ < 2m` and `deg F₁ < 2M`, every ring map `R → D` into a domain that kills the
coordinate `s` also kills `V₀` and `V₁` (`cuspV₀_zero`, `cuspV₁_zero`): their squares vanish.
Hence (`cusp_ext`) two such maps agreeing on the constants `O` are equal. -/
noncomputable section
namespace Katz.ComponentModel
open Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

variable {O : Type} [CommRing O] [Nontrivial O] {m M : ℕ} {F₀ F₁ : O[X]}
  {D : Type} [CommRing D] [IsDomain D]

/-- A ring map out of `O[X]` that kills `X` factors through the constant term. -/
theorem ringHom_of_X_zero (f : O[X] →+* D) (hX : f X = 0) (q : O[X]) :
    f q = f (C (q.coeff 0)) := by
  obtain ⟨r, hr⟩ := Polynomial.X_dvd_sub_C (p := q)
  have hq : q = C (q.coeff 0) + X * r := by rw [← hr]; ring
  conv_lhs => rw [hq]
  rw [map_add, map_mul, hX, zero_mul, add_zero]

theorem reflect_coeff_zero (F : O[X]) (N : ℕ) (h : F.natDegree < N) : (F.reflect N).coeff 0 = 0 := by
  rw [coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero, coeff_eq_zero_of_natDegree_lt h]

local notation "B" => asInfinityRing O 2 m F₀
local notation "R" => coverBRing 2 (asInfinityCoordinate O 2 m F₀) M (wittCoverG' m M F₀ F₁)

theorem cuspV₀_zero (φ : B →+* D) (hs : φ (asInfinityCoordinate O 2 m F₀) = 0)
    (hd : F₀.natDegree < 2 * m) :
    φ (AdjoinRoot.root (asInfinityPolynomial O 2 m F₀)) = 0 := by
  have hm : (2 - 1) * m ≠ 0 := by omega
  have h0 := congrArg φ (AdjoinRoot.eval₂_root (asInfinityPolynomial O 2 m F₀))
  rw [map_zero, Polynomial.hom_eval₂] at h0
  set f := φ.comp (AdjoinRoot.of (asInfinityPolynomial O 2 m F₀)) with hf
  set x := φ (AdjoinRoot.root (asInfinityPolynomial O 2 m F₀)) with hx
  have hX : f X = 0 := hs
  have hR : f (asReflect O 2 m F₀) = 0 := by
    rw [ringHom_of_X_zero f hX, asReflect, reflect_coeff_zero _ _ hd, map_zero, map_zero]
  simp only [asInfinityPolynomial, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X] at h0
  rw [map_pow, hX, zero_pow hm, zero_mul, sub_zero, hR, sub_zero] at h0
  exact pow_eq_zero_iff two_ne_zero |>.mp h0

theorem cuspV₁_zero (ψ : R →+* D)
    (hs : ψ (algebraMap B R (asInfinityCoordinate O 2 m F₀)) = 0)
    (hd₀ : F₀.natDegree < 2 * m) (hd₁ : F₁.natDegree < 2 * M) :
    ψ (AdjoinRoot.root (coverPoly 2 (asInfinityCoordinate O 2 m F₀) M (wittCoverG' m M F₀ F₁))) = 0 := by
  have hM : (2 - 1) * M ≠ 0 := by omega
  set g := ψ.comp (algebraMap B R) with hg
  have hs' : g (asInfinityCoordinate O 2 m F₀) = 0 := hs
  have hV₀ := cuspV₀_zero g hs' hd₀
  have hX : (g.comp (algebraMap O[X] B)) X = 0 := hs
  have hG : g (wittCoverG' m M F₀ F₁) = 0 := by
    simp only [wittCoverG', map_sub, map_mul, map_pow, hV₀, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, sub_zero]
    rw [← RingHom.comp_apply g, ringHom_of_X_zero _ hX, reflect_coeff_zero _ _ hd₁, map_zero, map_zero]
  have h0 := congrArg ψ (AdjoinRoot.eval₂_root
    (coverPoly 2 (asInfinityCoordinate O 2 m F₀) M (wittCoverG' m M F₀ F₁)))
  rw [map_zero, Polynomial.hom_eval₂] at h0
  set f := ψ.comp (AdjoinRoot.of
    (coverPoly 2 (asInfinityCoordinate O 2 m F₀) M (wittCoverG' m M F₀ F₁))) with hf
  have hfs : f (asInfinityCoordinate O 2 m F₀) = 0 := hs
  have hfG : f (wittCoverG' m M F₀ F₁) = 0 := hG
  set y := ψ (AdjoinRoot.root
    (coverPoly 2 (asInfinityCoordinate O 2 m F₀) M (wittCoverG' m M F₀ F₁))) with hy
  simp only [coverPoly, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X] at h0
  rw [map_pow f (asInfinityCoordinate O 2 m F₀), hfs, zero_pow hM, zero_mul, sub_zero, hfG, sub_zero] at h0
  exact pow_eq_zero_iff two_ne_zero |>.mp h0

/-- **Uniqueness of the cusp**: two maps `R → D` into a domain that kill `s` and agree on the
constants agree. -/
theorem cusp_ext (φ ψ : R →+* D)
    (hO : φ.comp ((algebraMap B R).comp ((algebraMap O[X] B).comp C)) =
      ψ.comp ((algebraMap B R).comp ((algebraMap O[X] B).comp C)))
    (hφ : φ (algebraMap B R (asInfinityCoordinate O 2 m F₀)) = 0)
    (hψ : ψ (algebraMap B R (asInfinityCoordinate O 2 m F₀)) = 0)
    (hd₀ : F₀.natDegree < 2 * m) (hd₁ : F₁.natDegree < 2 * M) : φ = ψ := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply Polynomial.ringHom_ext
      · intro a
        exact RingHom.congr_fun hO a
      · change φ (algebraMap B R (asInfinityCoordinate O 2 m F₀)) =
          ψ (algebraMap B R (asInfinityCoordinate O 2 m F₀))
        rw [hφ, hψ]
    · have h1 := cuspV₀_zero (φ.comp (algebraMap B R)) hφ hd₀
      have h2 := cuspV₀_zero (ψ.comp (algebraMap B R)) hψ hd₀
      exact h1.trans h2.symm
  · rw [cuspV₁_zero φ hφ hd₀ hd₁, cuspV₁_zero ψ hψ hd₀ hd₁]

end Katz.ComponentModel

#print axioms Katz.ComponentModel.cusp_ext
