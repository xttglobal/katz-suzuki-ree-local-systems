/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalEquationGalois
public import Ree.RationalEquationCompletion

@[expose] public section

/-! The rational Borel action extends to the completion with the same
group labels. Its extension agrees with the abstract completion
extension and is unique even among continuous maps. -/

namespace Ree.LaurentTower

open scoped WithZero

theorem automorphism_uniformContinuous (n : ℕ)
    (σ : Extension n ≃ₐ[Base n] Extension n) : UniformContinuous σ := by
  letI : (Valued.v : Valuation (Base n) ℤᵐ⁰).RankOne := base_rankOne n
  letI := Valued.toNontriviallyNormedField (Base n) ℤᵐ⁰
  exact uniformContinuous_of_continuousAt_zero σ
    σ.toLinearMap.continuous_of_finiteDimensional.continuousAt

end Ree.LaurentTower

namespace Ree.RationalEquationField

/-- The unique Laurent-base extension of a rational-base automorphism. -/
noncomputable def completionAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n :=
  (restrictionEquiv n).symm τ

theorem completionAutomorphism_commutes (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) (x : embeddedField n) :
    completionAutomorphism n τ (x : LaurentTower.Extension n) =
      (τ x : LaurentTower.Extension n) := by
  have he : restriction n (completionAutomorphism n τ) = τ :=
    (restrictionEquiv n).apply_symm_apply τ
  rw [← restriction_commutes, he]

theorem automorphism_uniformContinuous (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) : UniformContinuous τ := by
  apply isUniformEmbedding_subtype_val.isUniformInducing.uniformContinuous_iff.mpr
  change UniformContinuous (fun x : embeddedField n => (τ x : LaurentTower.Extension n))
  have he : (fun x : embeddedField n => (τ x : LaurentTower.Extension n)) =
      (fun x : embeddedField n => completionAutomorphism n τ (x : LaurentTower.Extension n)) :=
    funext (fun x => (completionAutomorphism_commutes n τ x).symm)
  rw [he]
  exact (LaurentTower.automorphism_uniformContinuous n (completionAutomorphism n τ)).comp
    uniformContinuous_subtype_val

/-- This is the extension supplied by the universal property of completion. -/
theorem completion_extend_eq (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (completion n).extend (fun x : embeddedField n => (τ x : LaurentTower.Extension n)) =
      (completionAutomorphism n τ : LaurentTower.Extension n → LaurentTower.Extension n) := by
  apply (completion n).extend_unique
    (uniformContinuous_subtype_val.comp (automorphism_uniformContinuous n τ))
    (LaurentTower.automorphism_uniformContinuous n (completionAutomorphism n τ))
  intro x
  exact (completionAutomorphism_commutes n τ x).symm

/-- Agreement on the rational field determines any continuous extension. -/
theorem completion_extension_unique (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n)
    (f : LaurentTower.Extension n → LaurentTower.Extension n) (hf : Continuous f)
    (he : ∀ x : embeddedField n, f (x : LaurentTower.Extension n) =
      (τ x : LaurentTower.Extension n)) :
    f = completionAutomorphism n τ := by
  apply (completion n).funext hf
    (LaurentTower.automorphism_uniformContinuous n (completionAutomorphism n τ)).continuous
  intro x
  exact (he x).trans (completionAutomorphism_commutes n τ x).symm

theorem completion_borel_action (n : ℕ) (g : CoordinateBorelGroup n) :
    completionAutomorphism n (borelGaloisEquiv n g) = LaurentTower.borelGaloisEquiv n g :=
  (restrictionEquiv n).symm_apply_apply (LaurentTower.borelGaloisEquiv n g)

end Ree.RationalEquationField
