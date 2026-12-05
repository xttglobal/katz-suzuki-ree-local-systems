/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASCoverModel
import Full.ComponentModel.ASClosedFibreRings

/-! # The Witt second level as an `asCover`

For a Witt phase `(F₀, F₁)` over `O[Z]`, the length-two Witt cover of `ℙ¹_O` is
`asCover O 2 m F₀ hF M G G' hG` with

* `G = F₁ − Y₀² − Y₀³` on the affine chart (`Y₀` the level-one root), which is
  the Witt equation `Y₁² + Y₁ + Y₀² + Y₀³ = F₁` in characteristic two;
* `G' = F₁♯ − w^{2M−2m} V₀² − w^{2M−3m} V₀³` on the infinity chart, where
  `F₁♯ = reflect (2M) F₁` and `V₀ = w^m Y₀`;
* `hG` (`wittCover_compat`): `G' = w^{2M} G` on the overlap, assuming
  `natDegree F₁ ≤ 2M` and `3m ≤ 2M`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {O : Type} [CommRing O] [Nontrivial O] (m M : ℕ) (F₀ F₁ : O[X])

/-- The second-level parameter on the affine chart. -/
def wittCoverG : asAffineRing O 2 F₀ :=
  algebraMap O[X] (asAffineRing O 2 F₀) F₁ - AdjoinRoot.root (primeASPolynomial 2 F₀) ^ 2 -
    AdjoinRoot.root (primeASPolynomial 2 F₀) ^ 3

/-- The second-level parameter on the infinity chart. -/
def wittCoverG' : asInfinityRing O 2 m F₀ :=
  algebraMap O[X] (asInfinityRing O 2 m F₀) (F₁.reflect (2 * M)) -
    algebraMap O[X] (asInfinityRing O 2 m F₀) (X ^ (2 * M - 2 * m)) *
      AdjoinRoot.root (asInfinityPolynomial O 2 m F₀) ^ 2 -
    algebraMap O[X] (asInfinityRing O 2 m F₀) (X ^ (2 * M - 3 * m)) *
      AdjoinRoot.root (asInfinityPolynomial O 2 m F₀) ^ 3

theorem wittCover_compat (hF : F₀.natDegree ≤ 2 * m) (hF₁ : F₁.natDegree ≤ 2 * M)
    (hm : 3 * m ≤ 2 * M) :
    asInfinityOverlap hF (wittCoverG' m M F₀ F₁) =
      asInfinityOverlap hF (asInfinityCoordinate O 2 m F₀) ^ (2 * M) *
        asAffineOverlap (wittCoverG F₀ F₁) := by
  have hbI := RingHom.congr_fun (asInfinityOverlap_base hF)
  have hbA := RingHom.congr_fun (asAffineOverlap_base (O := O) (p := 2) (F := F₀))
  simp only [RingHom.comp_apply] at hbI hbA
  let t : asOverlapRing O 2 F₀ := algebraMap O[T;T⁻¹] _ (LaurentPolynomial.T 1)
  let W := primeASGenerator 2 (asOpposite O F₀)
  have hX : ∀ k : ℕ, asInfinityOverlap hF (algebraMap O[X] _ (X ^ k)) = t ^ k := by
    intro k
    rw [hbI, map_pow, map_pow]
    simp [asLaurent, t]
  have hroot : asInfinityOverlap hF (AdjoinRoot.root (asInfinityPolynomial O 2 m F₀)) = W * t ^ m := by
    rw [asInfinityOverlap_root]
    congr 1
    change algebraMap O[T;T⁻¹] _ (LaurentPolynomial.T (m : ℤ)) = _
    rw [← map_pow]
    congr 1
    rw [LaurentPolynomial.T_pow, mul_one]
  have hcoord : asInfinityOverlap hF (asInfinityCoordinate O 2 m F₀) = t := by
    have := hX 1
    rwa [pow_one, pow_one] at this
  have hrefl : asInfinityOverlap hF (algebraMap O[X] _ (F₁.reflect (2 * M))) =
      t ^ (2 * M) * algebraMap O[T;T⁻¹] _ (asOpposite O F₁) := by
    rw [hbI]
    have h := asReflect_laurent (O := O) (p := 2) (m := M) (F := F₁) hF₁
    change asLaurent O (F₁.reflect (2 * M)) = _ at h
    rw [h, map_mul]
    congr 1
    change _ = (algebraMap O[T;T⁻¹] _ (LaurentPolynomial.T 1)) ^ (2 * M)
    rw [← map_pow, LaurentPolynomial.T_pow, mul_one]
  have hA : asAffineOverlap (wittCoverG F₀ F₁) =
      algebraMap O[T;T⁻¹] _ (asOpposite O F₁) - W ^ 2 - W ^ 3 := by
    rw [wittCoverG, map_sub, map_sub, map_pow, map_pow, hbA, asAffineOverlap_root]
    rfl
  rw [wittCoverG', map_sub, map_sub, map_mul, map_mul, hX, hX,
    map_pow (asInfinityOverlap hF) (AdjoinRoot.root _) 2,
    map_pow (asInfinityOverlap hF) (AdjoinRoot.root _) 3, hroot, hrefl, hcoord, hA]
  have h2 : t ^ (2 * M - 2 * m) * t ^ (2 * m) = t ^ (2 * M) := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h3 : t ^ (2 * M - 3 * m) * t ^ (3 * m) = t ^ (2 * M) := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have e2 : (W * t ^ m) ^ 2 = W ^ 2 * t ^ (2 * m) := by ring
  have e3 : (W * t ^ m) ^ 3 = W ^ 3 * t ^ (3 * m) := by ring
  rw [e2, e3]
  linear_combination (-(W ^ 2)) * h2 - W ^ 3 * h3

end Katz.ComponentModel

#print axioms Katz.ComponentModel.wittCover_compat
