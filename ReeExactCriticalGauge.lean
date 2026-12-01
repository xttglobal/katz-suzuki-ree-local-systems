/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalTransitionScalars

/-! Fix the Kummer root and full Artin–Schreier scalar in each exact
critical Gaussian chart. This choice retains the central trace. -/

noncomputable section
namespace Ree.LaurentTower

open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)

abbrev ReeCriticalLabel (n : ℕ) := (FiniteConstants n)ˣ × FiniteConstants n

variable (i : ReeCriticalLabel n)
local notation "s" => tower (originalClusterS n)
local notation "c" => embeddedCriticalCentre hn tower i
local notation "b" => (geometryCriticalScales hn v constants tower ht i : L)
local notation "i₀" => tower (originalQuadraticChartSqrtMinusOne n : Extension n)

/-- The Kummer square root chosen with the same sign as the normalized
transverse scale. -/
def originalEmbeddedCriticalKummer : L :=
  i₀ * b * s^((3 * h n + 3)/2) * c^((m n - 1)/2)

theorem originalEmbeddedCriticalKummer_square :
    (originalEmbeddedCriticalKummer hn v constants tower ht i)^2 = s*c := by
  have hI : i₀^2 = -1 := by
    let φ : firstField n →+* L := tower.comp (firstField n).subtype
    change (φ (originalQuadraticChartSqrtMinusOne n))^2 = -1
    rw [← map_pow, originalQuadraticChartSqrtMinusOne_square, map_neg, map_one]
  exact quadraticKummerScale_square s c b i₀ _ _ _ _
    (quadraticChartKummer_exponents n).1 (quadraticChartKummer_exponents n).2 hI
    (geometryCriticalScale_normalized hn v constants tower ht i)

include v constants ht in
private theorem actualCriticalNormalFactor_ne_zero :
    s^(3 * h n + 2) * c^(m n - 2) ≠ 0 := by
  intro hz
  have hk := geometryCriticalScale_normalized hn v constants tower ht i
  change s^(3 * h n + 2) * c^(m n - 2) * b^2 = -1 at hk
  rw [hz, zero_mul] at hk
  exact (neg_ne_zero.mpr one_ne_zero) hk.symm

/-- For a stabilizer fixing the pole, centre and fourth root of unity, the
transverse coordinate and the Kummer root change by the same sign. -/
theorem originalEmbeddedCriticalStabilizerSigns
    (σ : L ≃+* L) (hs : σ s = s) (hc : σ c = c) (hi : σ i₀ = i₀) :
    let z := originalEmbeddedCriticalKummer hn v constants tower ht i
    (σ b = b ∧ σ z = z) ∨ (σ b = -b ∧ σ z = -z) := by
  have he := geometryCriticalScale_normalized hn v constants tower ht i
  change s^(3 * h n + 2) * c^(m n - 2) * b^2 = -1 at he
  have hh := congrArg σ he
  simp only [map_mul, map_pow, hs, hc, map_neg, map_one] at hh
  have eq : (σ b)^2 = b^2 :=
    mul_left_cancel₀ (actualCriticalNormalFactor_ne_zero hn v constants tower ht i) (hh.trans he.symm)
  dsimp only
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with pos | neg
  · exact Or.inl ⟨pos, by
      simp only [originalEmbeddedCriticalKummer, map_mul, map_pow, hi, hs, hc, pos]⟩
  · exact Or.inr ⟨neg, by
      simp only [originalEmbeddedCriticalKummer, map_mul, map_pow, hi, hs, hc, neg, mul_neg, neg_mul]⟩

/-- For the absolute kernel fixing the original Laurent splitting tower,
the transverse coordinate and the two Kummer sheets have the same sign. -/
theorem originalEmbeddedCriticalKernelSignMatch
    (σ : L ≃+* L) (fix : ∀ x : Extension n, σ (tower x) = tower x) :
    let z := originalEmbeddedCriticalKummer hn v constants tower ht i
    (σ b = b ∧ σ z = z) ∨ (σ b = -b ∧ σ z = -z) :=
  originalEmbeddedCriticalStabilizerSigns hn v constants tower ht i σ (fix _) (fix _) (fix _)

/-- The nonzero character coefficient of the exact scalar. -/
def originalEmbeddedCriticalWeight : FiniteConstants n :=
  Classical.choose (originalEmbeddedCriticalScalarTranslation hn i tower)

theorem originalEmbeddedCriticalWeight_ne_zero : originalEmbeddedCriticalWeight hn tower i ≠ 0 :=
  (Classical.choose_spec (originalEmbeddedCriticalScalarTranslation hn i tower)).1

/-- The full scalar is chosen in the unchanged Laurent tower. -/
def originalEmbeddedCriticalOrdinate : Extension n :=
  Classical.choose (Classical.choose_spec (originalEmbeddedCriticalScalarTranslation hn i tower)).2

theorem originalEmbeddedCriticalOrdinate_equation :
    let θ := tower (originalEmbeddedCriticalOrdinate hn tower i)
    θ^3-θ = (descentPhase n s).eval c :=
  (Classical.choose_spec (Classical.choose_spec (originalEmbeddedCriticalScalarTranslation hn i tower)).2).1

theorem originalEmbeddedCriticalOrdinate_translation (B C : FiniteConstants n) (σ : L ≃+* L)
    (hσ : ∀ x : Extension n, σ (tower x) = tower (wildAutomorphism n 0 B C x)) :
    let θ := tower (originalEmbeddedCriticalOrdinate hn tower i)
    σ θ - θ = tower (Ladic.nativeFrobeniusTraceScalar (2 * n + 1)
      (constantEmbedding n (originalEmbeddedCriticalWeight hn tower i *
        (C + 2 * i.2 ^ h n * B)))) :=
  (Classical.choose_spec (Classical.choose_spec (originalEmbeddedCriticalScalarTranslation hn i tower)).2).2
    B C σ hσ

end Ree.LaurentTower
