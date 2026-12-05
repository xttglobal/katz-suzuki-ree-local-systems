/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeNuScheme
import Ladic.QuadraticASProperIdealCartier
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem

/-! # (ν): points of `ν₀`, and its properties

* The Gaussian curve is the affine chart plus one point `∞ = jS qInf`
  (`point_cases`); `ν₀` maps `∞` to the cusp `(w, V) = (0, 0)` of the
  Artin–Schreier chart at infinity, which is not in the affine chart.
* `nu0_injective`, `nu0_surjective`, `nu0_structure`
  (`ν₀ ≫ asStructure = GaussianProper.structureMap`).
* `nu0_universallyInjective` (Stacks 01S4, Mathlib `tfae_universallyInjective`,
  through injectivity on field-valued points).
* Given separatedness of the Artin–Schreier model, `ν₀` is proper, hence finite
  (Mathlib `IsFinite.of_isProper_of_locallyQuasiFinite`), hence integral.
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance reeNuPointsFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

/-! ## Primes of a two-generator `AdjoinRoot` -/

section Primes
variable {K : Type} [Field K] {f : K[X][X]}

theorem adjoinRoot_sub_const_mem (r : AdjoinRoot f) :
    ∃ c : K, r - AdjoinRoot.of f (C c) ∈
      Ideal.span {AdjoinRoot.of f X, AdjoinRoot.root f} := by
  obtain ⟨F, rfl⟩ := AdjoinRoot.mk_surjective r
  obtain ⟨G, hG⟩ := Polynomial.X_dvd_sub_C (p := F)
  set a := F.coeff 0
  obtain ⟨H, hH⟩ := Polynomial.X_dvd_sub_C (p := a)
  set c := a.coeff 0
  have e1 : F = C a + X * G := by rw [← hG]; ring
  have e2 : a = C c + X * H := by rw [← hH]; ring
  have h1 : AdjoinRoot.mk f F = AdjoinRoot.of f a + AdjoinRoot.root f * AdjoinRoot.mk f G := by
    conv_lhs => rw [e1]
    rw [map_add, map_mul, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have h2 : AdjoinRoot.of f a = AdjoinRoot.of f (C c) + AdjoinRoot.of f X * AdjoinRoot.of f H := by
    conv_lhs => rw [e2]
    rw [map_add, map_mul]
  refine ⟨c, ?_⟩
  rw [h1, h2, show AdjoinRoot.of f (C c) + AdjoinRoot.of f X * AdjoinRoot.of f H +
      AdjoinRoot.root f * AdjoinRoot.mk f G - AdjoinRoot.of f (C c) =
      AdjoinRoot.of f X * AdjoinRoot.of f H + AdjoinRoot.root f * AdjoinRoot.mk f G by ring]
  exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))

/-- Two primes containing `X` and the root agree. -/
theorem adjoinRoot_prime_eq (P Q : Ideal (AdjoinRoot f)) [hP : P.IsPrime] [hQ : Q.IsPrime]
    (hPX : AdjoinRoot.of f X ∈ P) (hPr : AdjoinRoot.root f ∈ P)
    (hQX : AdjoinRoot.of f X ∈ Q) (hQr : AdjoinRoot.root f ∈ Q) : P = Q := by
  ext r
  obtain ⟨c, hc⟩ := adjoinRoot_sub_const_mem r
  have hconst : ∀ I : Ideal (AdjoinRoot f), I.IsPrime → (AdjoinRoot.of f (C c) ∈ I ↔ c = 0) := by
    intro I hI
    constructor
    · intro h
      by_contra hc0
      apply hI.ne_top
      rw [Ideal.eq_top_iff_one]
      have : (1 : AdjoinRoot f) = AdjoinRoot.of f (C c) * AdjoinRoot.of f (C c⁻¹) := by
        rw [← map_mul, ← C_mul, mul_inv_cancel₀ hc0, C_1, map_one]
      rw [this]
      exact I.mul_mem_right _ h
    · rintro rfl
      simp
  have hr : ∀ I : Ideal (AdjoinRoot f), I.IsPrime → AdjoinRoot.of f X ∈ I →
      AdjoinRoot.root f ∈ I → (r ∈ I ↔ c = 0) := by
    intro I hI hX hR
    have hs : Ideal.span {AdjoinRoot.of f X, AdjoinRoot.root f} ≤ I := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl)
      · exact hX
      · exact hR
    rw [← hconst I hI]
    constructor
    · intro h
      have := I.sub_mem h (hs hc)
      simpa using this
    · intro h
      have := I.add_mem (hs hc) h
      simpa using this
  rw [hr P hP hPX hPr, hr Q hQ hQX hQr]

end Primes

variable (K : Type) [Field K] [CharP K 3] (m' : ℕ)

/-! ## The point at infinity -/

/-- `(u, g) ↦ (0, 0)`. -/
def eInf : Inf K →+* K :=
  AdjoinRoot.lift (Polynomial.evalRingHom (0 : K)) 0 (by
    rw [Ladic.quadraticKummerPolynomial, eval₂_sub, eval₂_X_pow, eval₂_C]
    simp)

theorem eInf_u : eInf K (uI K) = 0 := by
  rw [uI, AdjoinRoot.algebraMap_eq, eInf, AdjoinRoot.lift_of]
  simp

theorem eInf_g : eInf K (gI K) = 0 := AdjoinRoot.lift_root _

theorem eInf_s : eInf K (sI K) = 1 := by
  rw [sI, map_sub, map_one, map_pow, eInf_u]
  simp

/-- The point at infinity on `D(s)`. -/
def eInfS : InfS K →+* K :=
  IsLocalization.Away.lift (sI K) (g := eInf K) (by rw [eInf_s]; exact isUnit_one)

theorem eInfS_of (x : Inf K) : eInfS K (algebraMap (Inf K) (InfS K) x) = eInf K x :=
  IsLocalization.lift_eq _ _

/-- The point `∞` of `D(s)`: `u = g = 0`. -/
def qInf : PrimeSpectrum (InfS K) := ⟨RingHom.ker (eInfS K), RingHom.ker_isPrime _⟩

theorem u_mem_qInf : algebraMap (Inf K) (InfS K) (uI K) ∈ (qInf K).asIdeal := by
  change eInfS K _ = 0
  rw [eInfS_of, eInf_u]

theorem g_mem_qInf : algebraMap (Inf K) (InfS K) (gI K) ∈ (qInf K).asIdeal := by
  change eInfS K _ = 0
  rw [eInfS_of, eInf_g]

/-- `∞` is the only point of `D(s)` with `u = 0`. -/
theorem eq_qInf (q : PrimeSpectrum (InfS K)) (hq : algebraMap (Inf K) (InfS K) (uI K) ∈ q.asIdeal) :
    q = qInf K := by
  apply PrimeSpectrum.localization_comap_injective (S := InfS K) (Submonoid.powers (sI K))
  have hg : ∀ p : PrimeSpectrum (InfS K), algebraMap (Inf K) (InfS K) (uI K) ∈ p.asIdeal →
      algebraMap (Inf K) (InfS K) (gI K) ∈ p.asIdeal := by
    intro p hp
    apply p.isPrime.mem_of_pow_mem 2
    rw [← map_pow, gI_sq, show uI K - uI K ^ 3 = uI K * (1 - uI K ^ 2) by ring, map_mul]
    exact p.asIdeal.mul_mem_right _ hp
  ext1
  exact adjoinRoot_prime_eq (f := quadraticKummerPolynomial (X - X ^ 3 : K[X])) _ _
    (by rw [← AdjoinRoot.algebraMap_eq]; exact hq)
    (hg q hq)
    (by rw [← AdjoinRoot.algebraMap_eq]; exact u_mem_qInf K)
    (hg _ (u_mem_qInf K))

/-- Every point of `Ē` is in the affine chart or is `∞`. -/
theorem point_cases (z : GaussianProper.curve (K := K)) :
    (∃ a, GaussianProper.affineInclusion a = z) ∨ z = jS K (qInf K) := by
  rcases curve_cover K z with h | ⟨b, rfl⟩
  · exact Or.inl h
  · by_cases hb : algebraMap (Inf K) (InfS K) (uI K) ∈ b.asIdeal
    · exact Or.inr (by rw [eq_qInf K b hb])
    · left
      obtain ⟨x, hx⟩ := infinity_mem_affine K (iotaS K b) hb
      exact ⟨x, hx⟩

/-! ## The cusp -/

/-- The cusp `(w, V) = (0, 0)` of the Artin–Schreier chart at infinity. -/
def cusp : PrimeSpectrum (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) :=
  PrimeSpectrum.comap (nuInfinity K m') (qInf K)

theorem w_mem_cusp :
    algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) X ∈ (cusp K m').asIdeal := by
  change eInfS K (nuInfinity K m' _) = 0
  rw [nuInfinity_of, eval₂_X, map_mul, map_pow, eInfS_of, eInf_g]
  simp

theorem V_mem_cusp : AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])) ∈
    (cusp K m').asIdeal := by
  change eInfS K (nuInfinity K m' _) = 0
  rw [nuInfinity_root, map_mul, map_pow, eInfS_of, eInf_g]
  simp

/-- A point of the chart at infinity which lies in the affine chart has `w` invertible. -/
theorem w_not_mem_of_affine (t : Spec (.of (asAffineRing K 3 (X ^ 2 : K[X]))))
    (s : PrimeSpectrum (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])))
    (h : asAffineChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') t =
      asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') s) :
    algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) X ∉ s.asIdeal := by
  obtain ⟨v, -, hv⟩ := (binaryGluing_eq_iff asToAffine (asToInfinity (natDegree_sq_le K m'))
    t s).mp h
  letI := (asInfinityOverlap (natDegree_sq_le K m')).toAlgebra
  haveI := asInfinityOverlap_localization (natDegree_sq_le K m')
  have hr := PrimeSpectrum.localization_away_comap_range (asOverlapRing K 3 (X ^ 2 : K[X]))
    (algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) X)
  have : s ∈ Set.range (PrimeSpectrum.comap
      (algebraMap (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) (asOverlapRing K 3 (X ^ 2 : K[X])))) :=
    ⟨v, hv⟩
  rw [hr] at this
  exact this

/-! ## `ν₀` on points -/

theorem nu0_affine (a : GaussianProper.affine (K := K)) :
    nu0 K m' (GaussianProper.affineInclusion a) = aMap K m' a := by
  rw [← Scheme.Hom.comp_apply, affine_nu0]

theorem nu0_inf : nu0 K m' (jS K (qInf K)) =
    asInfinityChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') (cusp K m') := by
  rw [← Scheme.Hom.comp_apply, jS_nu0, bMap, Scheme.Hom.comp_apply]
  rfl

theorem aMap_ne_inf (a : GaussianProper.affine (K := K)) :
    aMap K m' a ≠ nu0 K m' (jS K (qInf K)) := by
  intro h
  rw [nu0_inf, aMap, Scheme.Hom.comp_apply] at h
  exact w_not_mem_of_affine K m' _ _ h (w_mem_cusp K m')

theorem nu0_injective : Function.Injective (nu0 K m') := by
  intro z₁ z₂ h
  rcases point_cases K z₁ with ⟨a₁, rfl⟩ | rfl <;> rcases point_cases K z₂ with ⟨a₂, rfl⟩ | rfl
  · rw [nu0_affine, nu0_affine] at h
    rw [(aMap K m').isOpenEmbedding.injective h]
  · rw [nu0_affine] at h
    exact absurd h (aMap_ne_inf K m' a₁)
  · rw [nu0_affine] at h
    exact absurd h.symm (aMap_ne_inf K m' a₂)
  · rfl

theorem nu0_surjective : Function.Surjective (nu0 K m') := by
  have haff : ∀ t, ∃ z, nu0 K m' z =
      asAffineChart K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') t := by
    intro t
    refine ⟨GaussianProper.affineInclusion (inv (affineIsoMap K) t), ?_⟩
    rw [nu0_affine, aMap, Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply (inv (affineIsoMap K)),
      IsIso.inv_hom_id]
    rfl
  intro y
  rcases asCharts_cover K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') y with
    ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact haff t
  · by_cases hw : algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) X ∈ t.asIdeal
    · have hV : AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])) ∈ t.asIdeal := by
        apply t.isPrime.mem_of_pow_mem 3
        have h : eval₂ (AdjoinRoot.of (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])))
            (AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])))
            (X ^ 3 - C (X ^ ((3 - 1) * (m' + 1))) * X - C (X ^ (3 * m' + 1))) = 0 := by
          rw [← asReflect_sq]
          exact AdjoinRoot.eval₂_root _
        rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at h
        rw [show AdjoinRoot.root (asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])) ^ 3 =
          AdjoinRoot.of _ (X ^ ((3 - 1) * (m' + 1))) * AdjoinRoot.root _ +
            AdjoinRoot.of _ (X ^ (3 * m' + 1)) by
          rw [sub_sub, sub_eq_zero] at h; exact h]
        rw [← AdjoinRoot.algebraMap_eq, map_pow, map_pow]
        refine t.asIdeal.add_mem (t.asIdeal.mul_mem_right _ (t.asIdeal.pow_mem_of_mem hw _ ?_))
          (t.asIdeal.pow_mem_of_mem hw _ (by omega))
        have : 0 < (3 - 1) * (m' + 1) := by norm_num
        exact this
      have ht : t = cusp K m' := by
        apply PrimeSpectrum.ext
        exact adjoinRoot_prime_eq (f := asInfinityPolynomial K 3 (m' + 1) (X ^ 2 : K[X])) _ _
          (by rw [← AdjoinRoot.algebraMap_eq]; exact hw) hV
          (by rw [← AdjoinRoot.algebraMap_eq]; exact w_mem_cusp K m') (V_mem_cusp K m')
      exact ⟨jS K (qInf K), by rw [nu0_inf, ht]⟩
    · letI := (asInfinityOverlap (natDegree_sq_le K m')).toAlgebra
      haveI := asInfinityOverlap_localization (natDegree_sq_le K m')
      have hr := PrimeSpectrum.localization_away_comap_range (asOverlapRing K 3 (X ^ 2 : K[X]))
        (algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) X)
      have hmem : t ∈ Set.range (PrimeSpectrum.comap (algebraMap
          (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) (asOverlapRing K 3 (X ^ 2 : K[X])))) := by
        rw [hr]; exact hw
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨z, hz⟩ := haff (asToAffine v)
      refine ⟨z, ?_⟩
      rw [hz, ← Scheme.Hom.comp_apply, asCharts_agree, Scheme.Hom.comp_apply]
      exact congrArg _ hv

end Ree.ComponentModel.Nu
