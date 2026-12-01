/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.PrincipalRoot
import Suzuki.BorelExtension
import Mathlib.RingTheory.Valuation.Extension

/-! Bounded quotient-coordinate changes in the completed Suzuki Borel cover. -/

namespace Suzuki.CoordinateComparison

variable {K Γ : Type*} [Field K] [CharP K 2] [LinearOrderedCommGroupWithZero Γ]

/-- The equations for a point of the Borel cover over the quotient coordinate (t). -/
def IsSolution (n : ℕ) (t s r z : K) : Prop :=
  s ^ (q n - 1) = t ∧ r ^ q n + r = s ∧ z ^ q n + z = r ^ h n * s

private theorem correction_degree_bound {n : ℕ} (hn : 1 ≤ n) : h n < q n - 2 := by
  have := h_ge_two hn
  have := twice_h_le_q n
  have := q_ge_eight hn
  omega

omit [CharP K 2] in
private theorem quotient_error_bound (v : Valuation K Γ) (n : ℕ) (s E : K)
    (hE : v E ≤ 1) : v (E / s ^ (q n - 1)) ≤ (v s ^ (q n - 1))⁻¹ := by
  rw [v.map_div, map_pow, div_eq_mul_inv]
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hE
    (show 0 ≤ (v s ^ (q n - 1))⁻¹ from zero_le)

private theorem quotient_root (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    (n : ℕ) (s E : K) (hs : 1 < v s) (hE : v E ≤ 1) :
    ∃ s' : K, s' ^ (q n - 1) = s ^ (q n - 1) + E ∧
      v (s' - s) ≤ (v s ^ (q n - 2))⁻¹ := by
  have hbound := quotient_error_bound v n s E hE
  have hq := q_gt_one n
  have hb : v (E / s ^ (q n - 1)) < 1 :=
    hbound.trans_lt ((inv_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
      (one_lt_pow₀ hs (by omega)))
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨u, hu, _, hval⟩ :=
    Ladic.valued_principal_root_exists v 2 (2 * n + 1) hq (E / s ^ (q n - 1)) hb
  change u ^ (q n - 1) = 1 + E / s ^ (q n - 1) at hu
  have hsv : v s ≠ 0 := (zero_lt_one.trans hs).ne'
  have hs₀ : s ≠ 0 := v.ne_zero_iff.mp hsv
  refine ⟨s * u, ?_, ?_⟩
  · rw [mul_pow, hu, mul_add, mul_one, mul_div_cancel₀ E (pow_ne_zero _ hs₀)]
  · rw [show s * u - s = s * (u - 1) by ring, map_mul, hval]
    apply (mul_le_mul_of_nonneg_left hbound zero_le).trans_eq
    rw [show q n - 1 = (q n - 2) + 1 by omega, pow_succ, mul_inv_rev, ← mul_assoc,
      mul_inv_cancel₀ hsv, one_mul]

/-- A bounded change of the quotient coordinate can be absorbed within the same henselian
valued field. The corrections to the tower coordinates lie in the maximal ideal. -/
theorem perturb (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    {n : ℕ} (hn : 1 ≤ n) {t E s r z : K} (x : IsSolution n t s r z)
    (ht : 1 < v t) (hE : v E ≤ 1) :
    ∃ s' r' z' : K, IsSolution n (t + E) s' r' z' ∧
      v (s' - s) ≤ (v s ^ (q n - 2))⁻¹ ∧ v (r' - r) < 1 ∧ v (z' - z) < 1 := by
  obtain ⟨hst, hr, hz⟩ := x
  have hq := q_gt_one n
  have hs : 1 < v s := by
    rw [← hst, map_pow] at ht
    by_contra! hs
    exact (not_lt_of_ge (pow_le_one₀ zero_le hs)) ht
  obtain ⟨s', hs', hδ⟩ := quotient_root v n s E hs hE
  have hdegree := correction_degree_bound hn
  have hε : (v s ^ (q n - 2))⁻¹ < 1 :=
    (inv_lt_one₀ (pow_pos (zero_lt_one.trans hs) _)).mpr
      (one_lt_pow₀ hs (by omega))
  obtain ⟨α, hα, hαpos, hαval⟩ :=
    Ladic.valued_lang_exists v (q n) hq (s' - s) (hδ.trans_lt hε)
  have hrval := Ladic.valuation_lang_root_le v (q n) hq
    (by rwa [CharTwo.sub_eq_add]) hs
  have hr'val : v (r + α) ≤ v s := v.map_add_le hrval (hαpos.le.trans hs.le)
  have hαbound : v ((r + α) - r) ≤ (v s ^ (q n - 2))⁻¹ := by
    simpa only [add_sub_cancel_left, hαval] using hδ
  have hb : v ((r + α) ^ h n * s' - r ^ h n * s) < 1 :=
    Ladic.valuation_monomial_difference_lt_one v (h n) (q n - 2) hdegree
      (r + α) r s' s (v s) hs hr'val hrval le_rfl hαbound hδ
  obtain ⟨β, hβ, hβpos, _⟩ := Ladic.valued_lang_exists v (q n) hq _ hb
  have hadd (a b : K) : (a + b) ^ q n + (a + b) = (a ^ q n + a) + (b ^ q n + b) := by
    rw [add_pow_q]
    ring
  rw [CharTwo.sub_eq_add _ α] at hα
  rw [CharTwo.sub_eq_add _ β] at hβ
  refine ⟨s', r + α, z + β, ⟨hst ▸ hs', ?_, ?_⟩, hδ, ?_, ?_⟩
  · rw [hadd, hr, hα]
    ring
  · rw [hadd, hz, hβ]
    ring
  · simpa only [add_sub_cancel_left] using hαpos
  · simpa only [add_sub_cancel_left] using hβpos

/-- Solvability at the two quotient coordinates is equivalent in every henselian valued
field that contains both parameters. -/
theorem solvable_iff (v : Valuation K Γ) [HenselianLocalRing v.valuationSubring]
    {n : ℕ} (hn : 1 ≤ n) {t E : K} (ht : 1 < v t) (hE : v E ≤ 1) :
    (∃ s r z : K, IsSolution n t s r z) ↔ (∃ s r z : K, IsSolution n (t + E) s r z) := by
  constructor
  · rintro ⟨s, r, z, hx⟩
    obtain ⟨s', r', z', hx', _⟩ := perturb v hn hx ht hE
    exact ⟨s', r', z', hx'⟩
  · rintro ⟨s, r, z, hx⟩
    have ht' : 1 < v (t + E) := by
      rwa [v.map_add_eq_of_lt_left (hE.trans_lt ht)]
    obtain ⟨s', r', z', hx', _⟩ :=
      perturb (E := -E) v hn hx ht' (by simpa only [v.map_neg] using hE)
    exact ⟨s', r', z', by simpa only [add_neg_cancel_right] using hx'⟩

private theorem fixed_of_equal_lang (n : ℕ) {x y : K}
    (hxy : x ^ q n + x = y ^ q n + y) : (x - y) ^ q n = x - y := by
  apply CharTwo.add_eq_zero.mp
  rw [CharTwo.sub_eq_add, add_pow_q]
  calc
    _ = (x ^ q n + x) + (y ^ q n + y) := by ring
    _ = 0 := by rw [hxy, CharTwo.add_self_eq_zero]

/-- Two solutions over the same nonzero parameter differ by finite-constant Borel
coordinates. -/
theorem solutions_differ_by_constants {n : ℕ} {t s r z S R Z : K}
    (ht : t ≠ 0) (x : IsSolution n t s r z) (y : IsSolution n t S R Z) :
    ∃ η a b : K, η ^ q n = η ∧ a ^ q n = a ∧ b ^ q n = b ∧
      S = η * s ∧ R = η * r + a ∧ Z = η ^ (h n + 1) * z + a ^ h n * (η * r) + b := by
  obtain ⟨hs, hr, hz⟩ := x
  obtain ⟨hS, hR, hZ⟩ := y
  have hs₀ : s ≠ 0 := by
    intro hs₀
    apply ht
    rw [← hs, hs₀, zero_pow (by have := q_gt_one n; omega)]
  let η := S / s
  have hη₁ : η ^ (q n - 1) = 1 := by
    dsimp [η]
    rw [div_pow, hs, hS, div_self ht]
  have hη : η ^ q n = η := by
    rw [show q n = (q n - 1) + 1 by have := q_gt_one n; omega, pow_succ, hη₁, one_mul]
  have hηs : S = η * s := (div_mul_cancel₀ S hs₀).symm
  have hr' : (η * r) ^ q n + η * r = S := by
    rw [mul_pow, hη, ← mul_add, hr, ← hηs]
  let a := R - η * r
  have ha : a ^ q n = a := fixed_of_equal_lang n (hR.trans hr'.symm)
  have haR : R = η * r + a := by dsimp [a]; ring
  let z₀ := η ^ (h n + 1) * z
  have hz₀ : z₀ ^ q n + z₀ = (η * r) ^ h n * S := by
    have hηpow : (η ^ (h n + 1)) ^ q n = η ^ (h n + 1) := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hη]
    dsimp [z₀]
    rw [mul_pow, hηpow, ← mul_add, hz, hηs, mul_pow, pow_succ]
    ring
  have hz' := second_equation_translate n (η * r) z₀ S a 0 hr' hz₀ ha
    (zero_pow (q_gt_one n).ne_zero)
  rw [add_zero, ← haR] at hz'
  let b := Z - (z₀ + a ^ h n * (η * r))
  refine ⟨η, a, b, hη, ha, fixed_of_equal_lang n (hZ.trans hz'.symm), hηs, haR, ?_⟩
  dsimp [b, z₀]
  ring

section Embedded

variable {F : Type*} [Field F] [Algebra F K]

omit [CharP K 2] in
private theorem fixed_mem {n : ℕ} (c : SuzukiField n →+* F)
    (L : IntermediateField F K) {x : K} (hx : x ^ q n = x) : x ∈ L := by
  obtain ⟨a, ha⟩ := fixed_q_mem_constants n ((algebraMap F K).comp c) x hx
  rw [← ha]
  exact L.algebraMap_mem (c a)

/-- Once an intermediate field contains one solution, it contains every solution over
the same nonzero quotient parameter. -/
theorem solution_mem {n : ℕ} (c : SuzukiField n →+* F)
    (L : IntermediateField F K) {t s r z S R Z : K}
    (ht : t ≠ 0) (x : IsSolution n t s r z) (y : IsSolution n t S R Z)
    (hs : s ∈ L) (hr : r ∈ L) (hz : z ∈ L) :
    S ∈ L ∧ R ∈ L ∧ Z ∈ L := by
  obtain ⟨η, a, b, hη, ha, hb, rfl, rfl, rfl⟩ := solutions_differ_by_constants ht x y
  have hηL := fixed_mem c L hη
  have haL := fixed_mem c L ha
  have hbL := fixed_mem c L hb
  refine ⟨L.mul_mem hηL hs, L.add_mem (L.mul_mem hηL hr) haL, ?_⟩
  exact L.add_mem (L.add_mem (L.mul_mem (pow_mem hηL (h n + 1)) hz)
    (L.mul_mem (pow_mem haL (h n)) (L.mul_mem hηL hr))) hbL

private theorem adjoin_solution_le {n : ℕ} (c : SuzukiField n →+* F)
    (v : Valuation K Γ) (L : IntermediateField F K)
    [HenselianLocalRing (v.comap L.val.toRingHom).valuationSubring]
    (hn : 1 ≤ n) {t E : F} {s r z S R Z : K}
    (x : IsSolution n (algebraMap F K t) s r z)
    (y : IsSolution n (algebraMap F K (t + E)) S R Z)
    (ht : 1 < v (algebraMap F K t)) (hE : v (algebraMap F K E) ≤ 1)
    (hs : s ∈ L) (hr : r ∈ L) (hz : z ∈ L) :
    IntermediateField.adjoin F ({S, R, Z} : Set K) ≤ L := by
  letI : CharP L 2 := L.val.toRingHom.charP L.val.toRingHom.injective 2
  have hx : IsSolution n (algebraMap F L t) ⟨s, hs⟩ ⟨r, hr⟩ ⟨z, hz⟩ :=
    ⟨Subtype.ext x.1, Subtype.ext x.2.1, Subtype.ext x.2.2⟩
  obtain ⟨s', r', z', hx', _⟩ := perturb (v.comap L.val.toRingHom) hn
    (E := algebraMap F L E) hx ht hE
  have hx'' : IsSolution n (algebraMap F K (t + E)) (s' : K) (r' : K) (z' : K) := by
    rw [map_add]
    exact ⟨congrArg Subtype.val hx'.1, congrArg Subtype.val hx'.2.1,
      congrArg Subtype.val hx'.2.2⟩
  have ht' : 1 < v (algebraMap F K (t + E)) := by
    rwa [map_add, v.map_add_eq_of_lt_left (hE.trans_lt ht)]
  have hne := v.ne_zero_iff.mp (zero_lt_one.trans ht').ne'
  obtain ⟨hS, hR, hZ⟩ := solution_mem c L hne hx'' y s'.property r'.property z'.property
  rw [IntermediateField.adjoin_le_iff]
  simpa [Set.insert_subset_iff, Set.singleton_subset_iff] using And.intro hS (And.intro hR hZ)

/-- In a common valued overfield, the tower fields for (t) and (t+E) are the same
embedded extension of the base. The henselian hypotheses are on the two restricted
valuations, as for finite extensions of a complete discretely valued field. -/
theorem adjoin_eq_of_bounded_change {n : ℕ} (c : SuzukiField n →+* F)
    (v : Valuation K Γ) (hn : 1 ≤ n) {t E : F} {s r z S R Z : K}
    (x : IsSolution n (algebraMap F K t) s r z)
    (y : IsSolution n (algebraMap F K (t + E)) S R Z)
    (ht : 1 < v (algebraMap F K t)) (hE : v (algebraMap F K E) ≤ 1)
    [HenselianLocalRing (v.comap (IntermediateField.adjoin F
      ({s, r, z} : Set K)).val.toRingHom).valuationSubring]
    [HenselianLocalRing (v.comap (IntermediateField.adjoin F
      ({S, R, Z} : Set K)).val.toRingHom).valuationSubring] :
    IntermediateField.adjoin F ({s, r, z} : Set K) =
      IntermediateField.adjoin F ({S, R, Z} : Set K) := by
  have ht' : 1 < v (algebraMap F K (t + E)) := by
    rwa [map_add, v.map_add_eq_of_lt_left (hE.trans_lt ht)]
  have hneg : v (algebraMap F K (-E)) ≤ 1 := by
    simpa only [map_neg, v.map_neg] using hE
  apply le_antisymm
  · apply adjoin_solution_le c v _ hn y
      (show IsSolution n (algebraMap F K (t + E + -E)) s r z by simpa using x) ht' hneg
    all_goals exact IntermediateField.subset_adjoin _ _ (by simp)
  · apply adjoin_solution_le c v _ hn x y ht hE
    all_goals exact IntermediateField.subset_adjoin _ _ (by simp)

end Embedded
section ArchivedTower

variable (k : Type*) [Field k] [CharP k 2] (n : ℕ) (c : SuzukiField n →+* k)

open IntermediateField

theorem secondExtension_solution :
    IsSolution n (algebraMap (TameBaseField k n c) (SecondExtension k n)
      (tameQuotientS k n c)) (secondS k n) (secondR k n) (secondZ k n) := by
  refine ⟨?_, secondR_equation k n, secondZ_equation k n⟩
  change secondS k n ^ (q n - 1) =
    algebraMap (LaurentSeries k) (SecondExtension k n) (tameQuotientS k n c : LaurentSeries k)
  rw [tameQuotientS_coe, map_pow]
  rfl

/-- The three coordinates generate the Borel extension over its tame fixed field. -/
theorem secondExtension_adjoin :
    IntermediateField.adjoin (TameBaseField k n c)
      ({secondS k n, secondR k n, secondZ k n} : Set (SecondExtension k n)) = ⊤ := by
  let L := IntermediateField.adjoin (TameBaseField k n c)
    ({secondS k n, secondR k n, secondZ k n} : Set (SecondExtension k n))
  change L = ⊤
  rw [← IsGalois.fixedField_fixingSubgroup L, ← fixedField_bot]
  congr 1
  apply le_antisymm _ bot_le
  intro f hf
  have fixes := (mem_fixingSubgroup_iff L f).mp hf
  obtain ⟨g, rfl⟩ := (secondBorelGaloisEquiv k n c).surjective f
  have hs := fixes (secondS k n) (subset_adjoin _ _ (by simp))
  have hr := fixes (secondR k n) (subset_adjoin _ _ (by simp))
  have hz := fixes (secondZ k n) (subset_adjoin _ _ (by simp))
  simp only [Subgroup.mem_bot]
  have hs₀ : secondS k n ≠ 0 := (_root_.map_ne_zero _).mpr (localS_ne_zero k)
  have hS : secondConstants k n c (↑g.right⁻¹ : SuzukiField n) * secondS k n =
      secondS k n := by
    rw [secondS, secondBorelGaloisEquiv_base, tameBase_S, map_mul] at hs
    exact hs
  have hη : g.right⁻¹ = 1 := Units.ext ((secondConstants k n c).injective (by
    rw [Units.val_one, map_one]
    exact mul_right_cancel₀ hs₀ (hS.trans (one_mul _).symm)))
  rw [secondBorelGaloisEquiv_R, hη, Units.val_one, map_one, one_mul] at hr
  have ha : g.left.a = 0 := (secondConstants k n c).injective (by
    rw [map_zero]
    exact add_left_cancel (hr.trans (add_zero _).symm))
  have hb : g.left.b = 0 := (secondConstants k n c).injective (by
    rw [secondBorelGaloisEquiv_Z, hη, ha] at hz
    simp only [Units.val_one, map_one, one_pow, one_mul, map_zero,
      zero_pow (h_pos n).ne', zero_mul, add_zero] at hz ⊢
    exact add_left_cancel (hz.trans (add_zero _).symm))
  have hg : g = 1 := SemidirectProduct.ext (TwoGroup.ext ha hb) (inv_eq_one.mp hη)
  rw [hg, map_one]

omit [CharP K 2] in
theorem secondExtension_fieldRange [Algebra (TameBaseField k n c) K]
    (i : SecondExtension k n →ₐ[TameBaseField k n c] K) :
    i.fieldRange = IntermediateField.adjoin (TameBaseField k n c)
      ({i (secondS k n), i (secondR k n), i (secondZ k n)} : Set K) := by
  rw [AlgHom.fieldRange_eq_map, ← secondExtension_adjoin k n c, IntermediateField.adjoin_map]
  simp only [Set.image_insert_eq, Set.image_singleton]

/-- Compare the local extension with a second tower embedded over the same base,
once its global quotient parameter has been scaled to have bounded difference. -/
theorem secondExtension_comparison [Algebra (TameBaseField k n c) K]
    (i : SecondExtension k n →ₐ[TameBaseField k n c] K)
    (v : Valuation K Γ) (hn : 1 ≤ n) {E : TameBaseField k n c} {S R Z : K}
    (y : IsSolution n (algebraMap (TameBaseField k n c) K (tameQuotientS k n c + E)) S R Z)
    (ht : 1 < v (algebraMap (TameBaseField k n c) K (tameQuotientS k n c)))
    (hE : v (algebraMap (TameBaseField k n c) K E) ≤ 1)
    [HenselianLocalRing (v.comap i.fieldRange.val.toRingHom).valuationSubring]
    [HenselianLocalRing (v.comap (IntermediateField.adjoin (TameBaseField k n c)
      ({S, R, Z} : Set K)).val.toRingHom).valuationSubring] :
    i.fieldRange = IntermediateField.adjoin (TameBaseField k n c) ({S, R, Z} : Set K) := by
  have x := secondExtension_solution k n c
  have hx : IsSolution n (algebraMap (TameBaseField k n c) K (tameQuotientS k n c))
      (i (secondS k n)) (i (secondR k n)) (i (secondZ k n)) := by
    refine ⟨?_, ?_, ?_⟩
    · simpa only [map_pow, AlgHom.commutes] using congrArg i x.1
    · simpa only [map_add, map_pow] using congrArg i x.2.1
    · simpa only [map_add, map_mul, map_pow] using congrArg i x.2.2
  let constants := (algebraMap k (TameBaseField k n c)).comp c
  letI : HenselianLocalRing (v.comap (IntermediateField.adjoin (TameBaseField k n c)
      ({i (secondS k n), i (secondR k n), i (secondZ k n)} : Set K)).val.toRingHom).valuationSubring := by
    rw [← secondExtension_fieldRange k n c i]
    infer_instance
  rw [secondExtension_fieldRange k n c i]
  exact adjoin_eq_of_bounded_change constants v hn hx y ht hE

end ArchivedTower

section SimplePoles

variable {k : Type*} [Field k]

omit [CharP K 2] in
/-- The plane coordinate has pole order q at the Suzuki point at infinity, while
the completion over Gross's quotient has ramification index q²(q−1). These two
inputs give a simple pole in the marked base for the descended Borel coordinate. -/
theorem gross_quotient_simple_pole [Algebra (LaurentSeries k) K]
    (v : Valuation K (WithZero (Multiplicative ℤ))) (n : ℕ)
    (R : K) (U : LaurentSeries k)
    (hR : v R = WithZero.exp (q n : ℤ))
    (hU : algebraMap (LaurentSeries k) K U = (R ^ q n + R) ^ (q n - 1))
    (hindex : v (algebraMap (LaurentSeries k) K U) = Valued.v U ^ (q n ^ 2 * (q n - 1))) :
    Valued.v U = WithZero.exp (1 : ℤ) := by
  have hq := q_gt_one n
  have hRgt : 1 < v R := by
    rw [hR, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hRpow : v R = WithZero.exp (1 : ℤ) ^ q n := by
    rw [hR, ← WithZero.exp_nsmul]
    simp
  have hindex₀ : q n ^ 2 * (q n - 1) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by omega)) (by omega)
  apply (pow_left_inj₀ zero_le zero_le hindex₀).mp
  rw [← hindex, hU, map_pow, v.map_add_eq_of_lt_left, map_pow, hRpow,
    ← pow_mul, ← pow_mul, pow_two, Nat.mul_assoc]
  rw [map_pow]
  exact lt_self_pow₀ hRgt hq

private theorem simple_pole_coeff {f : LaurentSeries k}
    (hf : Valued.v f = WithZero.exp (1 : ℤ)) :
    f.coeff (-1) ≠ 0 ∧ ∀ j : ℤ, j < -1 → f.coeff j = 0 := by
  have hbelow := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := -1) (f := f)).mp
    (le_of_eq (by simpa only [neg_neg] using hf))
  refine ⟨?_, hbelow⟩
  intro hz
  have hv := (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0) (f := f)).mpr
    (fun j hj => by
      by_cases he : j = -1
      · simpa only [he] using hz
      · exact hbelow j (by omega))
  rw [hf, neg_zero, WithZero.exp_le_exp] at hv
  omega

/-- Two Laurent series with simple poles differ by a bounded term after one nonzero
scalar rescaling. The scalar is the ratio of their leading coefficients. -/
theorem normalize_simple_poles (t U : LaurentSeries k)
    (ht : Valued.v t = WithZero.exp (1 : ℤ)) (hU : Valued.v U = WithZero.exp (1 : ℤ)) :
    ∃ κ : k, κ ≠ 0 ∧ Valued.v (U - κ • t) ≤ 1 := by
  obtain ⟨ht₁, htb⟩ := simple_pole_coeff ht
  obtain ⟨hU₁, hUb⟩ := simple_pole_coeff hU
  refine ⟨U.coeff (-1) / t.coeff (-1), div_ne_zero hU₁ ht₁, ?_⟩
  refine (show Valued.v _ ≤ WithZero.exp (-(0 : ℤ)) from ?_).trans_eq (by simp)
  apply (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero k (D := 0)).mpr
  intro j hj
  rw [HahnSeries.coeff_sub, HahnSeries.coeff_smul, smul_eq_mul]
  by_cases he : j = -1
  · rw [he, div_mul_cancel₀ _ ht₁, sub_self]
  · have hb : j < -1 := by omega
    rw [htb j hb, hUb j hb, mul_zero, sub_zero]

/-- At the common completed base of the Gross and Borel quotients, one scaling of
the global coordinate suffices for equality with every tower at the scaled coordinate.
The second tower comes from the plane model with parameter (U). -/
theorem completed_comparison [Algebra (LaurentSeries k) K]
    {n : ℕ} (hn : 1 ≤ n) (c : SuzukiField n →+* k)
    (v : Valuation K Γ)
    [(Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).HasExtension v]
    (τ U : LaurentSeries k)
    (hτ : Valued.v τ = WithZero.exp (1 : ℤ)) (hU : Valued.v U = WithZero.exp (1 : ℤ))
    {S R Z : K} (y : IsSolution n (algebraMap (LaurentSeries k) K U) S R Z)
    [HenselianLocalRing (v.comap (IntermediateField.adjoin (LaurentSeries k)
      ({S, R, Z} : Set K)).val.toRingHom).valuationSubring] :
    ∃ κ : k, κ ≠ 0 ∧ ∀ {s r z : K},
      IsSolution n (algebraMap (LaurentSeries k) K (κ • τ)) s r z →
      HenselianLocalRing (v.comap (IntermediateField.adjoin (LaurentSeries k)
        ({s, r, z} : Set K)).val.toRingHom).valuationSubring →
      IntermediateField.adjoin (LaurentSeries k) ({s, r, z} : Set K) =
        IntermediateField.adjoin (LaurentSeries k) ({S, R, Z} : Set K) := by
  obtain ⟨κ, hκ, hE⟩ := normalize_simple_poles τ U hτ hU
  let f := algebraMap (LaurentSeries k) K
  let E := U - κ • τ
  have hE' : v (f E) ≤ 1 := (Valuation.HasExtension.val_map_le_one_iff Valued.v v E).mpr hE
  have hUbase : Valued.v (1 : LaurentSeries k) < Valued.v U := by
    rw [hU, map_one, ← WithZero.exp_zero]
    exact WithZero.exp_lt_exp.mpr (by decide)
  have hU' : 1 < v (f U) := by
    simpa only [map_one] using (Valuation.HasExtension.val_map_lt_iff Valued.v v 1 U).mpr hUbase
  have hτ' : 1 < v (f (κ • τ)) := by
    have he : v (f (κ • τ) - f U) < v (f U) := by
      rw [v.map_sub_swap, ← map_sub f]
      exact hE'.trans_lt hU'
    rwa [v.map_eq_of_sub_lt he]
  refine ⟨κ, hκ, fun {s r z} x hL => ?_⟩
  letI := hL
  have hUeq : κ • τ + E = U := by dsimp [E]; abel
  have hy : IsSolution n (f (κ • τ + E)) S R Z := by
    rwa [hUeq]
  exact adjoin_eq_of_bounded_change ((algebraMap k (LaurentSeries k)).comp c) v hn x hy hτ' hE'

end SimplePoles

end Suzuki.CoordinateComparison
