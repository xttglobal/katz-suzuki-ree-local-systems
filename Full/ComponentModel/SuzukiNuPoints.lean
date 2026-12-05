/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiNuScheme
import Full.ComponentModel.ReeNuPoints
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective

/-! # (ν) for Suzuki: points of `ν₀`; injective, surjective, universally injective

* The leaf is its affine chart plus one point `∞ = jS qInf` (`point_cases`); `qInf` is the
  kernel of `LBs → K`, `z, W ↦ 0`, `σ ↦ 1` (`eq_qInf`, via `adjoinRoot_prime_eq`).
* `ν₀ ∞` is the point `cusp = beta⁻¹ qInf` of the chart at infinity of the Witt model, which
  is not in the affine chart (`w_not_mem_of_affine`), and the only point there with `w = 0`
  (`eq_cusp`). The latter is a Frobenius argument (`frob_prime_eq`): every element `x` of the
  chart ring has `x^{2^N} ≡ k (mod w)` for some `k ∈ K`.
* `nu0_injective`, `nu0_surjective`, `nu0_universallyInjective` (Mathlib
  `tfae_universallyInjective`, injectivity on field-valued points).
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

/-! ## A Frobenius criterion for primes -/

section Frob
variable (K : Type) [Field K] [CharP K 2] {R : Type*} [CommRing R] [Algebra K R] (J : Ideal R)

theorem sq_add_of_two (h2 : (2 : R) = 0) (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  linear_combination (x * y) * h2

theorem pow_two_pow_add (h2 : (2 : R) = 0) (N : ℕ) (x y : R) :
    (x + y) ^ (2 ^ N) = x ^ (2 ^ N) + y ^ (2 ^ N) := by
  induction N with
  | zero => simp
  | succ N ih => rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, sq_add_of_two h2]

variable {K J} in
theorem frob_lift {x : R} {N : ℕ} {k : K} (hx : x ^ (2 ^ N) - algebraMap K R k ∈ J) (t : ℕ) :
    x ^ (2 ^ (N + t)) - algebraMap K R (k ^ (2 ^ t)) ∈ J := by
  induction t with
  | zero => simpa using hx
  | succ t ih =>
    have e : x ^ (2 ^ (N + (t + 1))) - algebraMap K R (k ^ (2 ^ (t + 1))) =
        (x ^ (2 ^ (N + t)) - algebraMap K R (k ^ (2 ^ t))) *
          (x ^ (2 ^ (N + t)) + algebraMap K R (k ^ (2 ^ t))) := by
      rw [show N + (t + 1) = (N + t) + 1 by omega, pow_succ 2 (N + t), pow_mul, pow_succ 2 t,
        pow_mul, map_pow]
      ring
    rw [e]
    exact J.mul_mem_right _ ih

/-- The elements with a `2^N`-th power congruent to a constant modulo `J`. -/
def frobSub : Subring R where
  carrier := {x | ∃ N : ℕ, ∃ k : K, x ^ (2 ^ N) - algebraMap K R k ∈ J}
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨0, 1, by simp⟩
  add_mem' := by
    rintro x y ⟨N₁, k₁, h₁⟩ ⟨N₂, k₂, h₂⟩
    refine ⟨N₁ + N₂, k₁ ^ (2 ^ N₂) + k₂ ^ (2 ^ N₁), ?_⟩
    have a1 := frob_lift h₁ N₂
    have a2 := frob_lift h₂ N₁
    rw [Nat.add_comm N₂ N₁] at a2
    rw [pow_two_pow_add (two_eq_zero_of_algebra K R), map_add]
    have := J.add_mem a1 a2
    convert this using 1
    ring
  mul_mem' := by
    rintro x y ⟨N₁, k₁, h₁⟩ ⟨N₂, k₂, h₂⟩
    refine ⟨N₁ + N₂, k₁ ^ (2 ^ N₂) * k₂ ^ (2 ^ N₁), ?_⟩
    have a1 := frob_lift h₁ N₂
    have a2 := frob_lift h₂ N₁
    rw [Nat.add_comm N₂ N₁] at a2
    rw [mul_pow, map_mul]
    have e : x ^ (2 ^ (N₁ + N₂)) * y ^ (2 ^ (N₁ + N₂)) -
        algebraMap K R (k₁ ^ (2 ^ N₂)) * algebraMap K R (k₂ ^ (2 ^ N₁)) =
        (x ^ (2 ^ (N₁ + N₂)) - algebraMap K R (k₁ ^ (2 ^ N₂))) * y ^ (2 ^ (N₁ + N₂)) +
          algebraMap K R (k₁ ^ (2 ^ N₂)) *
            (y ^ (2 ^ (N₁ + N₂)) - algebraMap K R (k₂ ^ (2 ^ N₁))) := by ring
    rw [e]
    exact J.add_mem (J.mul_mem_right _ a1) (J.mul_mem_left _ a2)
  neg_mem' := by
    rintro x ⟨N, k, hx⟩
    have hneg : -x = x := by linear_combination (-x) * two_eq_zero_of_algebra K R
    exact ⟨N, k, by rw [hneg]; exact hx⟩

theorem mem_frobSub {x : R} (N : ℕ) (k : K) (hx : x ^ (2 ^ N) - algebraMap K R k ∈ J) :
    x ∈ frobSub K J := ⟨N, k, hx⟩

/-- **Frobenius criterion**: if every element has a `2^N`-th power congruent to a constant
modulo `J`, there is at most one prime containing `J`. -/
theorem frob_prime_eq (hall : ∀ x : R, x ∈ frobSub K J) (P Q : Ideal R) [hP : P.IsPrime]
    [hQ : Q.IsPrime] (hJP : J ≤ P) (hJQ : J ≤ Q) : P = Q := by
  have key : ∀ I : Ideal R, I.IsPrime → J ≤ I → ∀ x : R, ∀ N : ℕ, ∀ k : K,
      x ^ (2 ^ N) - algebraMap K R k ∈ J → (x ∈ I ↔ k = 0) := by
    intro I hI hJ x N k hx
    have hk : algebraMap K R k ∈ I ↔ k = 0 := by
      constructor
      · intro h
        by_contra hk0
        apply hI.ne_top
        rw [Ideal.eq_top_iff_one]
        have : (1 : R) = algebraMap K R k * algebraMap K R k⁻¹ := by
          rw [← map_mul, mul_inv_cancel₀ hk0, map_one]
        rw [this]
        exact I.mul_mem_right _ h
      · rintro rfl
        simp
    rw [← hk]
    constructor
    · intro h
      have h1 : x ^ (2 ^ N) ∈ I := I.pow_mem_of_mem h _ (by positivity)
      have := I.sub_mem h1 (hJ hx)
      simpa using this
    · intro h
      apply hI.mem_of_pow_mem (2 ^ N)
      have := I.add_mem (hJ hx) h
      simpa using this
  ext x
  obtain ⟨N, k, hx⟩ := hall x
  rw [key P hP hJP x N k hx, key Q hQ hJQ x N k hx]

end Frob

/-- Generation of `AdjoinRoot` by the base and the root, inside a subring. -/
theorem adjoinRoot_mem {A : Type*} [CommRing A] {f : A[X]} {R : Type*} [CommRing R]
    (g : AdjoinRoot f →+* R) (S : Subring R) (hA : ∀ c, g (AdjoinRoot.of f c) ∈ S)
    (hr : g (AdjoinRoot.root f) ∈ S) (x : AdjoinRoot f) : g x ∈ S := by
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add]; exact S.add_mem hp hq
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X, map_mul,
      map_pow]
    exact S.mul_mem (hA c) (S.pow_mem hr k)

/-- Generation of a polynomial ring by constants and `X`, inside a subring. -/
theorem poly_mem {A : Type*} [CommRing A] {R : Type*} [CommRing R] (g : A[X] →+* R)
    (S : Subring R) (hC : ∀ c, g (C c) ∈ S) (hX : g X ∈ S) (q : A[X]) : g q ∈ S := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact S.add_mem hp hq
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    exact S.mul_mem (hC c) (S.pow_mem hX k)

/-! ## The point at infinity of the leaf -/

section Leaf
variable (K : Type) [Field K] [CharP K 2] (n : ℕ)

/-- `(z, W) ↦ (0, 0)`. -/
def eInf : LB K n →+* K := (quadraticInfinityOrigin (K := K) n).toRingHom

theorem eInf_z : eInf K n (zB K n) = 0 := quadraticInfinityOrigin_Z n

theorem eInf_W : eInf K n (wB K n) = 0 := quadraticInfinityOrigin_W n

theorem eInf_s : eInf K n (1 + zB K n) = 1 := by rw [map_add, map_one, eInf_z, add_zero]

/-- The point at infinity on `D(1 + z)`. -/
def eInfS : LBs K n →+* K :=
  IsLocalization.Away.lift (1 + zB K n) (g := eInf K n) (by rw [eInf_s]; exact isUnit_one)

theorem eInfS_of (x : LB K n) : eInfS K n (algebraMap (LB K n) (LBs K n) x) = eInf K n x :=
  IsLocalization.lift_eq _ _

/-- The point `∞` of `D(1 + z)`: `z = W = 0`. -/
def qInf : PrimeSpectrum (LBs K n) := ⟨RingHom.ker (eInfS K n), RingHom.ker_isPrime _⟩

theorem z_mem_qInf : zs K n ∈ (qInf K n).asIdeal := by
  change eInfS K n _ = 0
  rw [eInfS_of, eInf_z]

theorem W_mem_qInf : ws K n ∈ (qInf K n).asIdeal := by
  change eInfS K n _ = 0
  rw [eInfS_of, eInf_W]

theorem eInfS_σ : eInfS K n (σs K n) = 1 := by
  have h := congrArg (eInfS K n) (σs_spec K n)
  rw [map_mul, map_add, map_one, show eInfS K n (zs K n) = 0 from z_mem_qInf K n, add_zero,
    one_mul] at h
  exact h

/-- `∞` is the only point of `D(1 + z)` with `z = 0`. -/
theorem eq_qInf (q : PrimeSpectrum (LBs K n)) (hq : zs K n ∈ q.asIdeal) : q = qInf K n := by
  apply PrimeSpectrum.localization_comap_injective (S := LBs K n)
    (Submonoid.powers (1 + zB K n))
  have hW : ∀ p : PrimeSpectrum (LBs K n), zs K n ∈ p.asIdeal → ws K n ∈ p.asIdeal := by
    intro p hp
    apply p.isPrime.mem_of_pow_mem 2
    have e : ws K n ^ 2 = zs K n * (1 + zs K n ^ (h n) - ws K n * zs K n ^ (h n)) := by
      linear_combination ws_eq K n
    rw [e]
    exact p.asIdeal.mul_mem_right _ hp
  ext1
  exact Ree.ComponentModel.Nu.adjoinRoot_prime_eq (f := quadraticInfinityPolynomial (K := K) n)
    _ _ (by rw [← AdjoinRoot.algebraMap_eq]; exact hq) (hW q hq)
    (by rw [← AdjoinRoot.algebraMap_eq]; exact z_mem_qInf K n) (hW _ (z_mem_qInf K n))

/-- Every point of the leaf is in the affine chart or is `∞`. -/
theorem point_cases (x : E (K := K) n) :
    (∃ y, iA n y = x) ∨ x = jS n (qInf K n) := by
  rcases curve_cover n x with h | ⟨b, rfl⟩
  · exact Or.inl h
  · by_cases hb : zs K n ∈ b.asIdeal
    · exact Or.inr (by rw [eq_qInf K n b hb])
    · left
      obtain ⟨y, hy⟩ := infinity_mem_affine n (iotaS n b) hb
      exact ⟨y, hy⟩

end Leaf

/-! ## The cusp of the Witt model -/

section Cusp
variable {K : Type} [Field K] [CharP K 2] (n : ℕ) {a : K} (ha : a ≠ 0)
  (F₀ : K[X]) (hF₀ : F₀ = C a * X)
  (G : asAffineRing K 2 F₀) (hG : G = wittCoverG F₀ (quadraticSecond n (C a * X)))
  (m : ℕ) (hm : 1 ≤ m) (hFd : F₀.natDegree ≤ 2 * m) (M : ℕ) (hM : h n + 1 ≤ 2 * M)
  (G' : asInfinityRing K 2 m F₀)
  (hGc : asInfinityOverlap hFd G' =
    asInfinityOverlap hFd (asInfinityCoordinate K 2 m F₀) ^ (2 * M) * asAffineOverlap G)

/-- The chart ring at infinity of the Witt model. -/
abbrev TB := coverBRing 2 (asInfinityCoordinate K 2 m F₀) M G'

/-- `w` in `TB`. -/
abbrev wT : TB F₀ m M G' :=
  algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G') (asInfinityCoordinate K 2 m F₀)

/-- The cusp: the image of `∞`. -/
def cusp : PrimeSpectrum (TB F₀ m M G') :=
  PrimeSpectrum.comap (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) (qInf K n)

theorem w_mem_cusp : wT F₀ m M G' ∈ (cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc).asIdeal := by
  change eInfS K n (beta n ha F₀ hF₀ G hG m hm hFd M hM G' hGc _) = 0
  rw [beta_of, asInfinityCoordinate, beta₁_of, eval₂_X, map_mul, map_mul, map_pow,
    show eInfS K n (zs K n) = 0 from z_mem_qInf K n]
  simp

theorem TB_C (k : K) :
    algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')
      (AdjoinRoot.of _ (C k)) = algebraMap K (TB F₀ m M G') k := by
  rw [← AdjoinRoot.algebraMap_eq, ← Polynomial.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply K K[X] (asInfinityRing K 2 m F₀),
    ← IsScalarTower.algebraMap_apply K (asInfinityRing K 2 m F₀) (TB F₀ m M G')]

include hF₀ hm hM in
/-- Every element of `TB` has a `2^N`-th power congruent to a constant modulo `w`. -/
theorem TB_frob (x : TB F₀ m M G') :
    x ∈ frobSub K (Ideal.span {wT F₀ m M G'}) := by
  set J := Ideal.span {wT F₀ m M G'}
  have hw : wT F₀ m M G' ∈ J := Ideal.subset_span rfl
  have hwX : algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')
      (AdjoinRoot.of _ X) = wT F₀ m M G' := by
    rw [← AdjoinRoot.algebraMap_eq]; rfl
  have hbase : ∀ y : asInfinityRing K 2 m F₀,
      algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G') y ∈ frobSub K J := by
    intro y
    refine adjoinRoot_mem (algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')) (frobSub K J)
      ?_ ?_ y
    · intro c
      refine poly_mem ((algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')).comp
        (AdjoinRoot.of _)) (frobSub K J) ?_ ?_ c
      · intro k
        refine mem_frobSub K J 0 k ?_
        rw [RingHom.comp_apply, TB_C, pow_zero, pow_one, sub_self]
        exact J.zero_mem
      · refine mem_frobSub K J 1 0 ?_
        rw [RingHom.comp_apply, hwX, map_zero, sub_zero, pow_one]
        exact J.pow_mem_of_mem hw 2 (by norm_num)
    · refine mem_frobSub K J 1 0 ?_
      have hr : asReflect K 2 m F₀ = C a * X ^ (2 * m - 1) := by
        rw [asReflect, hF₀, show (C a * X : K[X]) = C a * X ^ 1 by rw [pow_one],
          reflect_C_mul_X_pow, revAt_le (by omega)]
      have h0 : eval₂ (AdjoinRoot.of (asInfinityPolynomial K 2 m F₀))
          (AdjoinRoot.root (asInfinityPolynomial K 2 m F₀))
          (X ^ 2 - C (X ^ ((2 - 1) * m)) * X - C (C a * X ^ (2 * m - 1))) = 0 := by
        rw [← hr]
        exact AdjoinRoot.eval₂_root (asInfinityPolynomial K 2 m F₀)
      rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X] at h0
      have h1 := congrArg (algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')) h0
      simp only [map_sub, map_mul, map_pow, map_zero, hwX] at h1
      rw [map_zero, sub_zero, pow_one, show (algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G'))
          (AdjoinRoot.root (asInfinityPolynomial K 2 m F₀)) ^ 2 =
        wT F₀ m M G' ^ ((2 - 1) * m) * (algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G'))
          (AdjoinRoot.root (asInfinityPolynomial K 2 m F₀)) +
          algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G') (AdjoinRoot.of _ (C a)) *
            wT F₀ m M G' ^ (2 * m - 1) by linear_combination h1]
      exact J.add_mem (J.mul_mem_right _ (J.pow_mem_of_mem hw _ (by omega)))
        (J.mul_mem_left _ (J.pow_mem_of_mem hw _ (by omega)))
  have hroot : AdjoinRoot.root (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G') ∈
      frobSub K J := by
    obtain ⟨N, k, hk⟩ := hbase G'
    refine mem_frobSub K J (N + 1) k ?_
    have h0 : eval₂ (AdjoinRoot.of (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G'))
        (AdjoinRoot.root (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G'))
        (X ^ 2 - C (asInfinityCoordinate K 2 m F₀ ^ ((2 - 1) * M)) * X - C G') = 0 :=
      AdjoinRoot.eval₂_root (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G')
    rw [eval₂_sub, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_C, eval₂_X,
      ← AdjoinRoot.algebraMap_eq, map_pow] at h0
    set V := AdjoinRoot.root (coverPoly 2 (asInfinityCoordinate K 2 m F₀) M G')
    have hV : V ^ 2 = wT F₀ m M G' ^ ((2 - 1) * M) * V +
        algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G') G' := by
      linear_combination h0
    have hh : 1 ≤ h n := Nat.one_le_two_pow
    rw [pow_succ', pow_mul, hV, pow_two_pow_add (two_eq_zero_of_algebra K (TB F₀ m M G')),
      add_sub_assoc, mul_pow, ← pow_mul]
    exact J.add_mem (J.mul_mem_right _ (J.pow_mem_of_mem hw _
      (Nat.mul_pos (by omega) (by positivity)))) hk
  exact adjoinRoot_mem (RingHom.id _) (frobSub K J)
    (fun c => by rw [RingHom.id_apply, ← AdjoinRoot.algebraMap_eq]; exact hbase c) hroot x

/-- The cusp is the only point of the chart at infinity with `w = 0`. -/
theorem eq_cusp (t : PrimeSpectrum (TB F₀ m M G')) (hw : wT F₀ m M G' ∈ t.asIdeal) :
    t = cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc := by
  apply PrimeSpectrum.ext
  refine frob_prime_eq K (Ideal.span {wT F₀ m M G'}) (TB_frob n F₀ hF₀ m hm M hM G') _ _ ?_ ?_
  · rw [Ideal.span_le, Set.singleton_subset_iff]; exact hw
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact w_mem_cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc

/-- The second-level overlap map into the chart at infinity. -/
abbrev cBO := coverBOverlap (asAffineOverlap (O := K) (p := 2) (F := F₀))
  (asInfinityOverlap hFd) 2 (asInfinityCoordinate K 2 m F₀) (asInfinityCoordinate_isUnit hFd)
  M G G' hGc

/-- A point of the chart at infinity which lies in the affine chart has `w` invertible. -/
theorem w_not_mem_of_affine (t : Spec (.of (coverARing 2 G))) (s : PrimeSpectrum (TB F₀ m M G'))
    (hts : asCoverAffineChart K 2 m F₀ hFd M G G' hGc t =
      asCoverInfinityChart K 2 m F₀ hFd M G G' hGc s) :
    wT F₀ m M G' ∉ s.asIdeal := by
  haveI := coverToA_open (asAffineOverlap (O := K) (p := 2) (F := F₀))
    (asAffineCoordinate K 2 F₀) asAffineOverlap_localization 2 G
  haveI := coverToB_open (asAffineOverlap (O := K) (p := 2) (F := F₀)) (asInfinityOverlap hFd)
    (asInfinityCoordinate K 2 m F₀) (asInfinityOverlap_localization hFd) 2
    (asInfinityCoordinate K 2 m F₀) (asInfinityCoordinate_isUnit hFd) M G G' hGc
  obtain ⟨v, -, hv⟩ := (binaryGluing_eq_iff (asCoverToAffine K 2 F₀ G)
    (asCoverToInfinity K 2 m F₀ hFd M G G' hGc) t s).mp hts
  intro hw
  rw [← hv] at hw
  change cBO F₀ G m hFd M G' hGc (wT F₀ m M G') ∈ v.asIdeal at hw
  have hu : IsUnit (cBO F₀ G m hFd M G' hGc (wT F₀ m M G')) := by
    rw [← RingHom.comp_apply, coverBOverlap_base, RingHom.comp_apply]
    exact (asInfinityCoordinate_isUnit hFd).map _
  exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hw hu)

local notation "ν" => nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc

theorem nu0_affine (y : quadraticASCurve (K := K) n) :
    ν (iA n y) = aMap n ha F₀ hF₀ G hG m hFd M G' hGc y := by
  rw [← Scheme.Hom.comp_apply, affine_nu0]

theorem nu0_inf : ν (jS n (qInf K n)) =
    asCoverInfinityChart K 2 m F₀ hFd M G G' hGc (cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) := by
  rw [← Scheme.Hom.comp_apply, jS_nu0, bMap, Scheme.Hom.comp_apply]
  rfl

theorem aMap_ne_inf (y : quadraticASCurve (K := K) n) :
    aMap n ha F₀ hF₀ G hG m hFd M G' hGc y ≠ ν (jS n (qInf K n)) := by
  intro hy
  rw [nu0_inf, aMap, Scheme.Hom.comp_apply] at hy
  exact w_not_mem_of_affine F₀ G m hFd M G' hGc _ _ hy
    (w_mem_cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc)

theorem nu0_injective_points : Function.Injective ν := by
  intro z₁ z₂ hz
  rcases point_cases K n z₁ with ⟨a₁, rfl⟩ | rfl <;>
    rcases point_cases K n z₂ with ⟨a₂, rfl⟩ | rfl
  · rw [nu0_affine, nu0_affine] at hz
    rw [(aMap n ha F₀ hF₀ G hG m hFd M G' hGc).isOpenEmbedding.injective hz]
  · rw [nu0_affine] at hz
    exact absurd hz (aMap_ne_inf n ha F₀ hF₀ G hG m hm hFd M hM G' hGc a₁)
  · rw [nu0_affine] at hz
    exact absurd hz.symm (aMap_ne_inf n ha F₀ hF₀ G hG m hm hFd M hM G' hGc a₂)
  · rfl

/-- **`ν₀` is injective on points.** -/
theorem nu0_injective : Function.Injective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc).base :=
  nu0_injective_points n ha F₀ hF₀ G hG m hm hFd M hM G' hGc

theorem nu0_surjective_points : Function.Surjective ν := by
  have haff : ∀ t, ∃ z, ν z = asCoverAffineChart K 2 m F₀ hFd M G G' hGc t := by
    intro t
    refine ⟨iA n (inv (Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG))) t), ?_⟩
    have hinv : Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG))
        (inv (Spec.map (CommRingCat.ofHom (alpha n ha F₀ hF₀ G hG))) t) = t := by
      rw [← Scheme.Hom.comp_apply, IsIso.inv_hom_id]
      rfl
    rw [nu0_affine, aMap, Scheme.Hom.comp_apply]
    exact congrArg _ hinv
  intro y
  rcases asCoverCharts_cover K 2 m F₀ hFd M G G' hGc y with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact haff t
  · by_cases hw : wT F₀ m M G' ∈ t.asIdeal
    · refine ⟨jS n (qInf K n), ?_⟩
      rw [nu0_inf, eq_cusp n ha F₀ hF₀ G hG m hm hFd M hM G' hGc t hw]
    · letI := (cBO F₀ G m hFd M G' hGc).toAlgebra
      haveI := coverBOverlap_localization (asAffineOverlap (O := K) (p := 2) (F := F₀))
        (asInfinityOverlap hFd) (asInfinityCoordinate K 2 m F₀)
        (asInfinityOverlap_localization hFd) 2 (asInfinityCoordinate K 2 m F₀)
        (asInfinityCoordinate_isUnit hFd) M G G' hGc
      have hr := PrimeSpectrum.localization_away_comap_range
        (coverCRing (asAffineOverlap (O := K) (p := 2) (F := F₀)) 2 G) (wT F₀ m M G')
      have hmem : t ∈ Set.range (PrimeSpectrum.comap (algebraMap (TB F₀ m M G')
          (coverCRing (asAffineOverlap (O := K) (p := 2) (F := F₀)) 2 G))) := by
        rw [hr]; exact hw
      obtain ⟨v, hv⟩ := hmem
      obtain ⟨z, hz⟩ := haff (asCoverToAffine K 2 F₀ G v)
      refine ⟨z, ?_⟩
      rw [hz, ← Scheme.Hom.comp_apply, asCoverCharts_agree, Scheme.Hom.comp_apply]
      exact congrArg _ hv

/-- **`ν₀` is surjective.** -/
instance nu0_surjective : Surjective (nu0 n ha F₀ hF₀ G hG m hm hFd M hM G' hGc) :=
  ⟨nu0_surjective_points n ha F₀ hF₀ G hG m hm hFd M hM G' hGc⟩

/-- **`ν₀` is universally injective** (injective on field-valued points). -/
theorem nu0_universallyInjective : UniversallyInjective ν := by
  refine ((tfae_universallyInjective ν).out 0 1).mpr ?_
  intro K' _ g₁ g₂ hg
  replace hg : g₁ ≫ ν = g₂ ≫ ν := hg
  have hsub : ∀ z w : Spec (.of K'), z = w := fun z w =>
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
  let pt : Spec (.of K') := IsLocalRing.closedPoint K'
  have hx : g₁ pt = g₂ pt := nu0_injective_points n ha F₀ hF₀ G hG m hm hFd M hM G' hGc (by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply])
  have hrange : ∀ (g : Spec (.of K') ⟶ E (K := K) n) {Y : Scheme.{0}}
      (j : Y ⟶ E (K := K) n) (y : Y), j y = g pt → Set.range g ⊆ Set.range j := by
    rintro g Y j y hy _ ⟨z, rfl⟩
    exact ⟨y, by rw [hy, hsub z pt]⟩
  rcases point_cases K n (g₁ pt) with ⟨y, hy⟩ | hinf
  · have r1 := hrange g₁ _ y hy
    have r2 := hrange g₂ _ y (hy.trans hx)
    have e1 := IsOpenImmersion.lift_fac _ _ r1
    have e2 := IsOpenImmersion.lift_fac _ _ r2
    have : IsOpenImmersion.lift _ _ r1 = IsOpenImmersion.lift _ _ r2 := by
      rw [← cancel_mono (aMap n ha F₀ hF₀ G hG m hFd M G' hGc), ← affine_nu0, ← Category.assoc,
        ← Category.assoc, e1, e2, hg]
    rw [← e1, ← e2, this]
  · have r1 := hrange g₁ (jS n) (qInf K n) hinf.symm
    have r2 := hrange g₂ (jS n) (qInf K n) (hinf.symm.trans hx)
    set l₁ := IsOpenImmersion.lift _ _ r1
    set l₂ := IsOpenImmersion.lift _ _ r2
    have e1 : l₁ ≫ jS n = g₁ := IsOpenImmersion.lift_fac _ _ _
    have e2 : l₂ ≫ jS n = g₂ := IsOpenImmersion.lift_fac _ _ _
    have p1 : l₁ pt = qInf K n := (jS (K := K) n).isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, e1, hinf])
    have p2 : l₂ pt = qInf K n := (jS (K := K) n).isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, e2, ← hx, hinf])
    have hb : l₁ ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc =
        l₂ ≫ bMap n ha F₀ hF₀ G hG m hm hFd M hM G' hGc := by
      rw [← jS_nu0, ← Category.assoc, ← Category.assoc, e1, e2, hg]
    rw [bMap, ← Category.assoc, ← Category.assoc, cancel_mono] at hb
    rw [← Spec.map_preimage l₁, ← Spec.map_preimage l₂, ← Spec.map_comp, ← Spec.map_comp] at hb
    have hφ := Spec.map_injective hb
    have kill : ∀ φ : CommRingCat.of (LBs K n) ⟶ CommRingCat.of K', Spec.map φ pt = qInf K n →
        ∀ x ∈ (qInf K n).asIdeal, φ.hom x = 0 := by
      intro φ hφpt x hx'
      rw [← hφpt] at hx'
      have h' : φ.hom x ∈ pt.asIdeal := hx'
      rwa [Ideal.eq_bot_of_prime pt.asIdeal, Ideal.mem_bot] at h'
    have k1 := kill (Spec.preimage l₁) (by rw [Spec.map_preimage]; exact p1)
    have k2 := kill (Spec.preimage l₂) (by rw [Spec.map_preimage]; exact p2)
    have heq : Spec.preimage l₁ = Spec.preimage l₂ := by
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers (1 + zB K n))
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro c
          have hh := congrArg (fun φ : CommRingCat.of (TB F₀ m M G') ⟶ CommRingCat.of K' =>
            φ.hom (algebraMap (asInfinityRing K 2 m F₀) (TB F₀ m M G')
              (algebraMap K[X] (asInfinityRing K 2 m F₀) (C c)))) hφ
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
            beta_of, beta₁_of, eval₂_C] at hh
          have hc : algebraMap (LB K n) (LBs K n) (AdjoinRoot.of _ (C c)) =
              algebraMap K (LBs K n) c := by
            rw [IsScalarTower.algebraMap_apply K (LB K n) (LBs K n),
              IsScalarTower.algebraMap_apply K K[X] (LB K n), Polynomial.algebraMap_eq,
              AdjoinRoot.algebraMap_eq]
          simp only [RingHom.comp_apply]
          rw [hc]
          exact hh
        · simp only [RingHom.comp_apply]
          exact (k1 (zs K n) (z_mem_qInf K n)).trans (k2 (zs K n) (z_mem_qInf K n)).symm
      · simp only [RingHom.comp_apply]
        exact (k1 _ (W_mem_qInf K n)).trans (k2 _ (W_mem_qInf K n)).symm
    rw [← e1, ← e2, ← Spec.map_preimage l₁, ← Spec.map_preimage l₂, heq]

end Cusp

end Suzuki.ComponentModel.Nu

#print axioms Suzuki.ComponentModel.Nu.nu0_injective
#print axioms Suzuki.ComponentModel.Nu.nu0_surjective
#print axioms Suzuki.ComponentModel.Nu.nu0_universallyInjective
