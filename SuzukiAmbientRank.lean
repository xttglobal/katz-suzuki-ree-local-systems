/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import Ladic.SuzukiActualAiryVariableChange
import Ladic.WittCoverBaseChange
import Suzuki.WittCover
import Mathlib.Algebra.Polynomial.BigOperators

/-! The full compact cohomology of the geometric Suzuki Witt cover.
The external input is the standard rank formula for any reduced length-two
Artin–Schreier–Witt polynomial phase. Its hypotheses are checked on both the
original Airy phase and the descended phase used on the chart cover.

The odd pole of positive order d₀ prevents the first coordinate from being an
Artin–Schreier coboundary. The resulting local torsor character surjects onto
Z/4 since its reduction mod 2 is nonzero. Over the algebraically closed
residue field this gives one totally ramified point above infinity. Obus and
Pries, *Wild tame-by-cyclic extensions*, JPAA 214 (2010), §3.2, Lemma 3.4,
give upper jumps d₀ and u₂ = max(2d₀,d₁). By their §2.4 the lower jumps are
d₀ and 2u₂ − d₀. Hilbert's different formula gives d₀ + 2u₂ + 3. The cover is
étale on the affine line, so degree-four Riemann–Hurwitz gives 2g = d₀ + 2u₂ − 3.
Localization at the unique missing point identifies H_c¹ with proper H¹
because the connected curve's H⁰ maps isomorphically to the point's H⁰.

[Obus–Pries, primary source](https://www.math.colostate.edu/~pries/Preprints/10pries_obus409_JPPA.pdf)
[Riemann–Hurwitz](https://stacks.math.columbia.edu/tag/0C1B)
[Bhatt–Scholze, §6.7, compact supports](https://www.math.uni-bonn.de/people/scholze/proetale.pdf)
-/

noncomputable section
namespace Suzuki
open Polynomial CategoryTheory AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization
open scoped Padic
open scoped TensorProduct

def OddPolynomial {F : Type} [Field F] (f : F[X]) : Prop :=
  ∀ i, f.coeff i ≠ 0 → Odd i

/-- Obus–Pries, *Wild tame-by-cyclic extensions*, §3.2 and Lemma 3.4,
followed by the different formula and Riemann–Hurwitz. A nonconstant first
reduced coordinate gives a connected cyclic-four cover, totally ramified
over infinity. Its upper jumps are d₀ and max(2d₀,d₁), so the unique
missing point gives dim H_c¹ = 2g = d₀ + 2 max(2d₀,d₁) − 3.
The chosen proper model is used via compact-support independence. -/
def ReducedWittCompactRank (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {F : Type} [Field F] [CharP F 2] [IsAlgClosed F], ℓ ≠ 2 →
    (f : W₂ (F[X])) → OddPolynomial (f.coeff 0) → OddPolynomial (f.coeff 1) →
    0 < (f.coeff 0).natDegree →
    {A : Type} → [CommRing A] → [Algebra F[X] A] →
    (A ≃ₐ[F[X]] WittAlgebra f) →
    {P : Scheme} → (j : Spec (.of A) ⟶ P) → [IsOpenImmersion j] →
    (p : P ⟶ Spec (.of F)) → [IsProper p] →
    j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] A).comp Polynomial.C)) →
    FiniteDimensional E (CompactHOne E j) ∧ Module.finrank E (CompactHOne E j) =
      (f.coeff 0).natDegree + 2 * max (2 * (f.coeff 0).natDegree) (f.coeff 1).natDegree - 3

variable {F : Type} [Field F]

private theorem odd_xPow (c : F) {m : ℕ} (hm : Odd m) : OddPolynomial (C c * X ^ m) := by
  intro i hi
  by_cases h : m = i
  · simpa [← h] using hm
  · simp [Ne.symm h] at hi

private theorem odd_add {f g : F[X]} (hf : OddPolynomial f) (hg : OddPolynomial g) :
    OddPolynomial (f + g) := by
  intro i hi
  by_contra h
  have hf' : f.coeff i = 0 := by by_contra hn; exact h (hf i hn)
  have hg' : g.coeff i = 0 := by by_contra hn; exact h (hg i hn)
  exact hi (by simp [hf', hg'])

private theorem odd_sum {ι : Type} (s : Finset ι) (f : ι → F[X])
    (hf : ∀ i ∈ s, OddPolynomial (f i)) : OddPolynomial (∑ i ∈ s, f i) := by
  intro i hi
  by_contra h
  apply hi
  rw [finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j hj
  by_contra hn
  exact h (hf j hj i hn)

variable [CharP F 2]

private def phase (n : ℕ) (c a : F) : W₂ (F[X]) :=
  Q n (C c * X ^ e n) + W₂.pair 0 (C a * X)

private theorem phase_zero (n : ℕ) (c a : F) :
    (phase n c a).coeff 0 = C c * X ^ e n := by
  simp [phase, Q, W₂.pair_add_charTwo]

private theorem phase_one (n : ℕ) (c a : F) :
    (phase n c a).coeff 1 =
      (∑ j ∈ Finset.range n, C (c ^ (1 + 2 ^ (j + 1))) * X ^ (e n * (1 + 2 ^ (j + 1)))) +
        C a * X := by
  simp [phase, Q, W₂.pair_add_charTwo, quadraticSecond_eq_sum, mul_pow, ← map_pow, pow_mul]

private theorem odd_term (n j : ℕ) : Odd (e n * (1 + 2 ^ (j + 1))) := by
  apply (e_odd n).mul
  exact ⟨2 ^ j, by rw [pow_succ]; omega⟩

private theorem e_ge_five (n : ℕ) (hn : 1 ≤ n) : 5 ≤ e n := by
  have hh := h_ge_two hn
  rw [e_eq]
  have hm := Nat.mul_le_mul (show 4 ≤ 2 * h n by omega) (show 1 ≤ h n - 1 by omega)
  omega

private theorem phase_one_degree (n : ℕ) (hn : 1 ≤ n) (c a : F) (hc : c ≠ 0) :
    ((phase n c a).coeff 1).natDegree = D n + 1 := by
  rw [phase_one]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ]
  let p := (∑ j ∈ Finset.range m,
    C (c ^ (1 + 2 ^ (j + 1))) * X ^ (e (m + 1) * (1 + 2 ^ (j + 1))))
  let t := C (c ^ (1 + 2 ^ (m + 1))) * X ^ (e (m + 1) * (1 + 2 ^ (m + 1)))
  change ((p + t) + C a * X).natDegree = D (m + 1) + 1
  have ht : t.natDegree = D (m + 1) + 1 := by
    dsimp only [t]
    rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hc), ← descent_exponent]
    simp only [h, Nat.add_comm]
  have hsmall : p.natDegree < D (m + 1) + 1 := by
    let B := e (m + 1) * (1 + 2 ^ m)
    have hB : p.natDegree ≤ B := by
      apply natDegree_sum_le_of_forall_le
      intro j hj
      rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero _ hc)]
      have hj' : j + 1 ≤ m := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      have hp : (2 : ℕ) ^ (j + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hj'
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_left hp _)
    refine hB.trans_lt ?_
    rw [← descent_exponent]
    apply Nat.mul_lt_mul_of_pos_left _ (e_pos _)
    unfold h
    rw [pow_succ]
    have := pow_pos (by decide : 0 < (2 : ℕ)) m
    omega
  have ha : (C a * X).natDegree < D (m + 1) + 1 := by
    have hb : (C a * X).natDegree ≤ 1 := by
      simpa only [pow_one] using natDegree_C_mul_X_pow_le a 1
    have he := e_ge_five (m + 1) (by omega)
    have hd := descent_exponent (m + 1)
    have hp := Nat.mul_le_mul_left (e (m + 1)) (show 1 ≤ h (m + 1) + 1 by omega)
    omega
  rw [show p + t + C a * X = t + (p + C a * X) by ac_rfl]
  have hlow : (p + C a * X).natDegree < t.natDegree := by
    rw [ht]
    exact (natDegree_add_le _ _).trans_lt (max_lt hsmall ha)
  exact (natDegree_add_eq_left_of_natDegree_lt hlow).trans ht

private theorem phase_rank (n : ℕ) (hn : 1 ≤ n) (c a : F) (hc : c ≠ 0)
    [IsAlgClosed F] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (rank : ReducedWittCompactRank ℓ E)
    {A : Type} [CommRing A] [Algebra F[X] A] (model : A ≃ₐ[F[X]] WittAlgebra (phase n c a))
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of F)) [IsProper p]
    (overField : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] A).comp Polynomial.C))) :
    FiniteDimensional E (CompactHOne E j) ∧
      Module.finrank E (CompactHOne E j) = 2 * D n + (e n - 1) ∧
      Module.finrank E (CompactHOne E j) < 3 * D n := by
  have h₀ : OddPolynomial ((phase n c a).coeff 0) := by
    rw [phase_zero]
    exact odd_xPow c (e_odd n)
  have h₁ : OddPolynomial ((phase n c a).coeff 1) := by
    rw [phase_one]
    apply odd_add
    · exact odd_sum _ _ fun i _ => odd_xPow _ (odd_term n i)
    · simpa only [pow_one] using odd_xPow a (show Odd (1 : ℕ) by decide)
  have hd₀ : ((phase n c a).coeff 0).natDegree = e n := by
    rw [phase_zero, natDegree_C_mul_X_pow _ _ hc]
  have hp : 0 < ((phase n c a).coeff 0).natDegree := by
    rw [hd₀]
    exact e_pos n
  obtain ⟨finite, formula⟩ := rank hℓ (phase n c a) h₀ h₁ hp model j p overField
  rw [hd₀, phase_one_degree n hn c a hc] at formula
  have hd := descent_exponent n
  have hh := h_ge_two hn
  have he := e_ge_five n hn
  have hm := Nat.mul_le_mul_left (e n) (show 3 ≤ h n + 1 by omega)
  rw [max_eq_right (show 2 * e n ≤ D n + 1 by omega)] at formula
  exact ⟨finite, by omega, by omega⟩

/-- Ambient compact cohomology of the precise descended phase used by the
Suzuki charts. `model` may be the checked scalar-extension equivalence on
the polynomial tensor chart or the identity on the geometric cover. -/
theorem descendedAmbientRank [IsAlgClosed F] (n : ℕ) (hn : 1 ≤ n) (t : Fˣ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (rank : ReducedWittCompactRank ℓ E)
    {A : Type} [CommRing A] [Algebra F[X] A]
    (model : A ≃ₐ[F[X]] WittAlgebra (actualDescendedParameterPhase n t))
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of F)) [IsProper p]
    (overField : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] A).comp Polynomial.C))) :
    FiniteDimensional E (CompactHOne E j) ∧
      Module.finrank E (CompactHOne E j) = 2 * D n + (e n - 1) ∧
      Module.finrank E (CompactHOne E j) < 3 * D n := by
  have hm : actualDescendedParameterPhase n t = phase n (↑t⁻¹ : F) (1 : F) := by
    simp [actualDescendedParameterPhase, phase]
  rw [hm] at model
  exact phase_rank n hn _ _ (Units.ne_zero t⁻¹) ℓ hℓ E rank model j p overField

/-- The polynomial tensor chart over the local parameter field has the
same bound. The equivalence with the geometric Witt algebra is canonical. -/
theorem descendedTensorAmbientRank [IsAlgClosed F]
    {M : Type} [Field M] [CharP M 2] [Algebra M F] (n : ℕ) (hn : 1 ≤ n) (t : Mˣ)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (rank : ReducedWittCompactRank ℓ E) :
    letI : Algebra M[X] F[X] := (Polynomial.mapRingHom (algebraMap M F)).toAlgebra
    let A := F[X] ⊗[M[X]] WittAlgebra (actualDescendedParameterPhase n t)
    ∀ {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j]
      (p : P ⟶ Spec (.of F)) [IsProper p],
      j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] A).comp Polynomial.C)) →
      FiniteDimensional E (CompactHOne E j) ∧
        Module.finrank E (CompactHOne E j) = 2 * D n + (e n - 1) ∧
        Module.finrank E (CompactHOne E j) < 3 * D n := by
  let φ := Polynomial.mapRingHom (algebraMap M F)
  letI : Algebra M[X] F[X] := φ.toAlgebra
  let tF := Units.map (algebraMap M F).toMonoidHom t
  have phase_map : W₂.map φ (actualDescendedParameterPhase n t) = actualDescendedParameterPhase n tF := by
    simp only [tF, actualDescendedParameterPhase, map_add, W₂.map_pair, map_Q,
      Polynomial.coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      Polynomial.map_pow, map_zero, Units.coe_map_inv, φ]
    rfl
  let model : (F[X] ⊗[M[X]] WittAlgebra (actualDescendedParameterPhase n t)) ≃ₐ[F[X]]
      WittAlgebra (actualDescendedParameterPhase n tF) := by
    rw [← phase_map]
    exact wittBaseChangeEquiv (B := F[X]) (actualDescendedParameterPhase n t)
  dsimp only
  intro P j _ p _ overField
  exact descendedAmbientRank n hn tF ℓ hℓ E rank model j p overField

/-- The same formula in the original undescended Fourier coordinate. -/
theorem originalAiryAmbientRank [IsAlgClosed F] (n : ℕ) (hn : 1 ≤ n) (a : F)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 2) (E : Type) [NormedField E]
    [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] (rank : ReducedWittCompactRank ℓ E)
    {A : Type} [CommRing A] [Algebra F[X] A]
    (model : A ≃ₐ[F[X]] WittAlgebra (actualAiryParameterPhase n a))
    {P : Scheme} (j : Spec (.of A) ⟶ P) [IsOpenImmersion j] (p : P ⟶ Spec (.of F)) [IsProper p]
    (overField : j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap F[X] A).comp Polynomial.C))) :
    FiniteDimensional E (CompactHOne E j) ∧
      Module.finrank E (CompactHOne E j) = 2 * D n + (e n - 1) ∧
      Module.finrank E (CompactHOne E j) < 3 * D n := by
  have hm : actualAiryParameterPhase n a = phase n (1 : F) a := by
    simp [actualAiryParameterPhase, phase]
  rw [hm] at model
  exact phase_rank n hn _ _ one_ne_zero ℓ hℓ E rank model j p overField

end Suzuki
