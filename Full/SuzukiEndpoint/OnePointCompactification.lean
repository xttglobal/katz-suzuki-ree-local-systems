/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryReciprocalBaseProper
import Ladic.SchemeBinaryPullback
import Ladic.SchemeBinaryDescent
import Mathlib.AlgebraicGeometry.PullbackCarrier
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # A one-point compactification of a finite free cover of the affine line

Let `A` be a nonzero finite free `K[X]`-algebra. Put `x = X ∈ A`, `A_x = A[1/x]` and
`y = x⁻¹ ∈ A_x`. Choose finitely many `K[X]`-module generators `aᵢ` of `A`; for large
exponents `y^{eᵢ} aᵢ` is integral over `K[y]`, so `C = K[y][y^{eᵢ} aᵢ] ⊆ A_x` is finite over
`K[y]`. The pinched ring `B = K + y C ⊆ C` is again finite over `K[y]`, and `B[1/y] = A_x`.

Gluing `Spec A` and `Spec B` along `Spec A_x` gives a scheme `P` finite over the two-chart
projective line, hence proper over `K`. Every prime of `B ⊗_K Ω` containing `y` contains
`(y c) ⊗ 1` for all `c ∈ C` (because `(y c)² = y · (y c²)`), so it is the kernel of the
augmentation `B ⊗_K Ω → Ω`: each base change of `P` to a field has exactly one point outside
`Spec A`, and that point is rational.
-/

noncomputable section

namespace Suzuki.SuzukiEndpoint

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace OnePoint

/-- A cartesian square of spectra coming from two compatible principal localizations. -/
theorem away_square {R S Rₘ Sₘ : Type} [CommRing R] [CommRing S] [CommRing Rₘ] [CommRing Sₘ]
    (f : R →+* S) (g : R →+* Rₘ) (h : S →+* Sₘ) (k : Rₘ →+* Sₘ)
    (comm : k.comp g = h.comp f) (r : R)
    (hg : @IsLocalization.Away R _ r Rₘ _ g.toAlgebra)
    (hh : @IsLocalization.Away S _ (f r) Sₘ _ h.toAlgebra) :
    IsPullback (Spec.map (CommRingCat.ofHom h)) (Spec.map (CommRingCat.ofHom k))
      (Spec.map (CommRingCat.ofHom f)) (Spec.map (CommRingCat.ofHom g)) ∧
    IsOpenImmersion (Spec.map (CommRingCat.ofHom h)) := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra R Rₘ := g.toAlgebra
  letI : Algebra S Sₘ := h.toAlgebra
  letI : Algebra Rₘ Sₘ := k.toAlgebra
  letI : Algebra R Sₘ := (h.comp f).toAlgebra
  haveI : IsScalarTower R S Sₘ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R Rₘ Sₘ :=
    IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun comm x).symm
  haveI : IsLocalization.Away r Rₘ := hg
  haveI : IsLocalization.Away (algebraMap R S r) Sₘ := hh
  haveI : IsLocalization (Algebra.algebraMapSubmonoid S (Submonoid.powers r)) Sₘ := by
    rw [Algebra.algebraMapSubmonoid_powers]; infer_instance
  haveI : Algebra.IsPushout R S Rₘ Sₘ :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers r) Rₘ).mp inferInstance
  exact ⟨isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout R S Rₘ Sₘ),
    IsOpenImmersion.of_isLocalization (algebraMap R S r)⟩

variable (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K[X] A]
  [Module.Finite K[X] A] [Module.Free K[X] A] [Nontrivial A]

/-- The coordinate `X` inside `A`. -/
def xA : A := algebraMap K[X] A X

/-- `A[1/X]`, carrying the `K[X]`-algebra structure in which `X` acts as `y = X⁻¹`. -/
def YRing : Type := Localization.Away (xA K A)

instance : CommRing (YRing K A) := inferInstanceAs (CommRing (Localization.Away (xA K A)))

instance : Algebra A (YRing K A) := inferInstanceAs (Algebra A (Localization.Away (xA K A)))

instance : IsLocalization.Away (xA K A) (YRing K A) :=
  inferInstanceAs (IsLocalization.Away (xA K A) (Localization.Away (xA K A)))

/-- The original structure map `K[X] → A[1/X]`. -/
def phiX : K[X] →+* YRing K A := (algebraMap A (YRing K A)).comp (algebraMap K[X] A)

instance : Algebra K (YRing K A) := ((phiX K A).comp C).toAlgebra

/-- The image of `X`. -/
def xY : YRing K A := algebraMap A (YRing K A) (xA K A)

/-- The inverse coordinate `y = X⁻¹`. -/
def yY : YRing K A := IsLocalization.Away.invSelf (S := YRing K A) (xA K A)

theorem xY_mul_yY : xY K A * yY K A = 1 := IsLocalization.Away.mul_invSelf _

theorem yY_mul_xY : yY K A * xY K A = 1 := by rw [mul_comm]; exact xY_mul_yY K A

theorem xY_isUnit : IsUnit (xY K A) := IsUnit.of_mul_eq_one _ (xY_mul_yY K A)

theorem yY_isUnit : IsUnit (yY K A) := IsUnit.of_mul_eq_one _ (yY_mul_xY K A)

/-- The inverse-coordinate structure: `X ↦ y`. -/
instance : Algebra K[X] (YRing K A) := (aeval (R := K) (yY K A)).toRingHom.toAlgebra

theorem algebraMap_YRing (f : K[X]) : algebraMap K[X] (YRing K A) f = aeval (yY K A) f := rfl

instance : IsScalarTower K K[X] (YRing K A) :=
  IsScalarTower.of_algebraMap_eq fun k => ((aeval (yY K A)).commutes k).symm

theorem algC (k : K) : algebraMap K[X] (YRing K A) (C k) = algebraMap K (YRing K A) k :=
  aeval_C _ _

theorem yY_eq : algebraMap K[X] (YRing K A) X = yY K A := aeval_X _

theorem phiX_eq (f : K[X]) :
    phiX K A f = eval₂ (algebraMap K (YRing K A)) (xY K A) f := by
  have : phiX K A = (aeval (R := K) (xY K A)).toRingHom := by
    apply Polynomial.ringHom_ext
    · intro k
      change phiX K A (C k) = aeval (xY K A) (C k)
      rw [aeval_C]; rfl
    · change phiX K A X = aeval (xY K A) X
      rw [aeval_X]; rfl
  rw [this]
  exact aeval_def _ _

/-! ### Injectivity -/

theorem phiX_injective : Function.Injective (phiX K A) := by
  have h1 : Function.Injective (algebraMap K[X] A) := FaithfulSMul.algebraMap_injective K[X] A
  have hx : xA K A ∈ nonZeroDivisors A := by
    rw [mem_nonZeroDivisors_iff_right]
    intro a ha
    have : (X : K[X]) • a = 0 := by rw [Algebra.smul_def, mul_comm]; exact ha
    exact (smul_eq_zero.mp this).resolve_left X_ne_zero
  have h2 : Function.Injective (algebraMap A (YRing K A)) :=
    IsLocalization.injective (YRing K A) (M := Submonoid.powers (xA K A))
      ((Submonoid.powers_le).mpr hx)
  exact h2.comp h1

theorem aevalY_injective : Function.Injective (algebraMap K[X] (YRing K A)) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  letI : Invertible (yY K A) := ⟨xY K A, xY_mul_yY K A, yY_mul_xY K A⟩
  have h2 : eval₂ (algebraMap K (YRing K A)) (⅟(yY K A)) (reflect f.natDegree f) = 0 := by
    rw [eval₂_reflect_eq_zero_iff _ _ _ _ le_rfl]
    exact hf
  have h3 : phiX K A (reflect f.natDegree f) = 0 := by rw [phiX_eq]; exact h2
  exact reflect_eq_zero_iff.mp (phiX_injective K A (h3.trans (map_zero _).symm))

/-! ### Integrality at infinity -/

theorem aeval_reflect (N : ℕ) (c : K[X]) (hc : c.natDegree ≤ N) :
    aeval (yY K A) (reflect N c) = phiX K A c * yY K A ^ N := by
  letI : Invertible (xY K A) := ⟨yY K A, yY_mul_xY K A, xY_mul_yY K A⟩
  have h : eval₂ (algebraMap K (YRing K A)) (yY K A) (reflect N c) * xY K A ^ N =
      phiX K A c := by
    rw [phiX_eq]; exact eval₂_reflect_mul_pow _ _ N c hc
  rw [aeval_def]
  calc eval₂ (algebraMap K (YRing K A)) (yY K A) (reflect N c)
      = eval₂ (algebraMap K (YRing K A)) (yY K A) (reflect N c) *
          (xY K A * yY K A) ^ N := by rw [xY_mul_yY, one_pow, mul_one]
    _ = (eval₂ (algebraMap K (YRing K A)) (yY K A) (reflect N c) * xY K A ^ N) *
          yY K A ^ N := by rw [mul_pow, mul_assoc]
    _ = phiX K A c * yY K A ^ N := by rw [h]

theorem exists_integral (a : A) :
    ∃ E : ℕ, IsIntegral K[X] (yY K A ^ E * algebraMap A (YRing K A) a) := by
  obtain ⟨p, hpm, hp⟩ := Algebra.IsIntegral.isIntegral (R := K[X]) a
  set n := p.natDegree with hn
  set E := (Finset.range (n + 1)).sup (fun i => (p.coeff i).natDegree) with hE
  have hEle : ∀ i ∈ Finset.range (n + 1), (p.coeff i).natDegree ≤ E := fun i hi =>
    Finset.le_sup (f := fun i => (p.coeff i).natDegree) hi
  set a' := algebraMap A (YRing K A) a with ha'
  let q : (K[X])[X] := ∑ i ∈ Finset.range (n + 1), C (reflect E (p.coeff i)) * X ^ i
  have hqn : q.coeff n = X ^ E := by
    simp only [q, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_ite_eq]
    rw [if_pos (Finset.self_mem_range_succ n), hn, hpm.coeff_natDegree, ← C_1, reflect_C,
      C_1, one_mul]
  have hqle : q.natDegree ≤ n :=
    natDegree_sum_le_of_forall_le (Finset.range (n + 1)) _ fun i hi =>
      (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hqdeg : q.natDegree = n :=
    natDegree_eq_of_le_of_coeff_ne_zero hqle (by rw [hqn]; exact pow_ne_zero _ X_ne_zero)
  have hq : aeval a' q = 0 := by
    have hsum : ∑ i ∈ Finset.range (n + 1), phiX K A (p.coeff i) * a' ^ i = 0 := by
      have := congrArg (algebraMap A (YRing K A)) hp
      rw [eval₂_eq_sum_range, map_sum, map_zero] at this
      simpa only [map_mul, map_pow, phiX, RingHom.comp_apply, ha'] using this
    simp only [q, map_sum, map_mul, aeval_C, aeval_X_pow]
    calc ∑ i ∈ Finset.range (n + 1), algebraMap K[X] (YRing K A) (reflect E (p.coeff i)) * a' ^ i
        = ∑ i ∈ Finset.range (n + 1), yY K A ^ E * (phiX K A (p.coeff i) * a' ^ i) := by
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [algebraMap_YRing, aeval_reflect K A E _ (hEle i hi)]
          ring
      _ = 0 := by rw [← Finset.mul_sum, hsum, mul_zero]
  refine ⟨E, ?_⟩
  have := isIntegral_leadingCoeff_smul q a' hq
  rw [Polynomial.leadingCoeff, hqdeg, hqn, Algebra.smul_def, map_pow, yY_eq] at this
  exact this

/-! ### The chart at infinity -/

/-- A finite set of `K[X]`-module generators of `A`. -/
def gens : Finset A := Classical.choose (Module.Finite.fg_top (R := K[X]) (M := A))

theorem span_gens : Submodule.span K[X] (gens K A : Set A) = ⊤ :=
  Classical.choose_spec (Module.Finite.fg_top (R := K[X]) (M := A))

/-- An exponent making `y^e a` integral over `K[y]`. -/
def expo (a : A) : ℕ := Classical.choose (exists_integral K A a)

theorem expo_spec (a : A) :
    IsIntegral K[X] (yY K A ^ expo K A a * algebraMap A (YRing K A) a) :=
  Classical.choose_spec (exists_integral K A a)

/-- The rescaled generators. -/
def cgens : Set (YRing K A) :=
  (fun a => yY K A ^ expo K A a * algebraMap A (YRing K A) a) '' (gens K A : Set A)

/-- `C = K[y][y^{eᵢ} aᵢ]`. -/
def Csub : Subalgebra K[X] (YRing K A) := Algebra.adjoin K[X] (cgens K A)

instance : Module.Finite K[X] (Csub K A) :=
  Algebra.finite_adjoin_of_finite_of_isIntegral ((gens K A).finite_toSet.image _) (by
    rintro z ⟨a, -, rfl⟩
    exact expo_spec K A a)

theorem cgen_mem_C (a : A) (ha : a ∈ gens K A) :
    yY K A ^ expo K A a * algebraMap A (YRing K A) a ∈ Csub K A :=
  Algebra.subset_adjoin ⟨a, Finset.mem_coe.mpr ha, rfl⟩

theorem yY_mem_C : yY K A ∈ Csub K A := by
  rw [← yY_eq]; exact Subalgebra.algebraMap_mem _ _

theorem algK_mem_C (k : K) : algebraMap K (YRing K A) k ∈ Csub K A := by
  rw [← algC]; exact Subalgebra.algebraMap_mem _ _

/-- The pinched ring `B = K + y C`. -/
def Bsub : Subalgebra K[X] (YRing K A) where
  carrier := {b | ∃ k : K, ∃ c ∈ Csub K A, b = algebraMap K (YRing K A) k + yY K A * c}
  mul_mem' := by
    rintro _ _ ⟨k, c, hc, rfl⟩ ⟨k', c', hc', rfl⟩
    refine ⟨k * k', algebraMap K _ k * c' + algebraMap K _ k' * c + yY K A * c * c', ?_, ?_⟩
    · exact add_mem (add_mem (mul_mem (algK_mem_C K A k) hc') (mul_mem (algK_mem_C K A k') hc))
        (mul_mem (mul_mem (yY_mem_C K A) hc) hc')
    · rw [map_mul]; ring
  add_mem' := by
    rintro _ _ ⟨k, c, hc, rfl⟩ ⟨k', c', hc', rfl⟩
    exact ⟨k + k', c + c', add_mem hc hc', by rw [map_add]; ring⟩
  algebraMap_mem' := by
    intro f
    refine ⟨f.coeff 0, algebraMap K[X] _ f.divX, Subalgebra.algebraMap_mem _ _, ?_⟩
    conv_lhs => rw [← X_mul_divX_add f]
    rw [map_add, map_mul, yY_eq, algC]
    ring
  one_mem' := ⟨1, 0, zero_mem _, by simp⟩
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩

theorem B_le_C : Bsub K A ≤ Csub K A := by
  rintro _ ⟨k, c, hc, rfl⟩
  exact add_mem (algK_mem_C K A k) (mul_mem (yY_mem_C K A) hc)

theorem mul_mem_B {c : YRing K A} (hc : c ∈ Csub K A) : yY K A * c ∈ Bsub K A :=
  ⟨0, c, hc, by simp⟩

theorem yY_mem_B : yY K A ∈ Bsub K A := by
  simpa using mul_mem_B K A (one_mem (Csub K A))

theorem algK_mem_B (k : K) : algebraMap K (YRing K A) k ∈ Bsub K A :=
  ⟨k, 0, zero_mem _, by simp⟩

instance : Module.Finite K[X] (Bsub K A) :=
  Module.Finite.of_injective (Subalgebra.inclusion (B_le_C K A)).toLinearMap
    (Subalgebra.inclusion_injective (B_le_C K A))

/-- The point `y` of the pinched ring. -/
def yB : Bsub K A := ⟨yY K A, yY_mem_B K A⟩

theorem algebraMap_B_X : algebraMap K[X] (Bsub K A) X = yB K A := Subtype.ext (yY_eq K A)

/-! ### Localizations -/

/-- The elements that become elements of `B` after multiplication by a power of `y`. -/
def Good : Subalgebra K (YRing K A) where
  carrier := {s | ∃ n : ℕ, s * yY K A ^ n ∈ Bsub K A}
  mul_mem' := by
    rintro s t ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have := mul_mem hn hm
    convert this using 1
    ring
  add_mem' := by
    rintro s t ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have := add_mem (mul_mem hn (pow_mem (yY_mem_B K A) m))
      (mul_mem hm (pow_mem (yY_mem_B K A) n))
    convert this using 1
    ring
  algebraMap_mem' k := ⟨0, by simpa using algK_mem_B K A k⟩

theorem good_all (s : YRing K A) : s ∈ Good K A := by
  have hB : ∀ b ∈ Bsub K A, b ∈ Good K A := fun b hb => ⟨0, by simpa using hb⟩
  have hx : xY K A ∈ Good K A := ⟨1, by rw [pow_one, xY_mul_yY]; exact one_mem _⟩
  have hphi : ∀ f : K[X], phiX K A f ∈ Good K A := by
    intro f
    rw [phiX_eq, ← aeval_def]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)
      (aeval_mem_adjoin_singleton K (xY K A))
  have hA : ∀ a : A, algebraMap A (YRing K A) a ∈ Good K A := by
    intro a
    have ha : a ∈ Submodule.span K[X] (gens K A : Set A) := by rw [span_gens]; trivial
    induction ha using Submodule.span_induction with
    | mem x hx =>
      refine ⟨expo K A x + 1, ?_⟩
      have := mul_mem_B K A (cgen_mem_C K A x hx)
      convert this using 1
      ring
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul f x _ hx =>
      rw [Algebra.smul_def, map_mul]
      exact mul_mem (hphi f) hx
  obtain ⟨⟨a, m, k, rfl⟩, h⟩ := IsLocalization.surj (Submonoid.powers (xA K A)) s
  obtain ⟨n, hn⟩ := hA a
  refine ⟨n, ?_⟩
  have hs : s = algebraMap A (YRing K A) a * yY K A ^ k := by
    calc s = s * (xY K A * yY K A) ^ k := by rw [xY_mul_yY, one_pow, mul_one]
      _ = (s * algebraMap A (YRing K A) (xA K A ^ k)) * yY K A ^ k := by
          rw [mul_pow, map_pow, ← mul_assoc]; rfl
      _ = _ := by rw [← h]
  rw [hs]
  have := mul_mem hn (pow_mem (yY_mem_B K A) k)
  convert this using 1
  ring

theorem B_localization :
    @IsLocalization.Away (Bsub K A) _ (algebraMap K[X] (Bsub K A) X) (YRing K A) _
      ((Bsub K A).val.toRingHom).toAlgebra := by
  letI : Algebra (Bsub K A) (YRing K A) := ((Bsub K A).val.toRingHom).toAlgebra
  have hX : ((algebraMap K[X] (Bsub K A) X : Bsub K A) : YRing K A) = yY K A := yY_eq K A
  apply IsLocalization.Away.mk
  · change IsUnit ((algebraMap K[X] (Bsub K A) X : Bsub K A) : YRing K A)
    rw [hX]; exact yY_isUnit K A
  · intro s
    obtain ⟨n, hn⟩ := good_all K A s
    refine ⟨n, ⟨_, hn⟩, ?_⟩
    change s * ((algebraMap K[X] (Bsub K A) X : Bsub K A) : YRing K A) ^ n = _
    rw [hX]
    rfl
  · intro a b h
    exact ⟨0, by simpa using Subtype.ext h⟩

theorem A_localization :
    @IsLocalization.Away A _ (algebraMap K[X] A X) (YRing K A) _
      (algebraMap A (YRing K A)).toAlgebra := by
  have e : (algebraMap A (YRing K A)).toAlgebra = (inferInstance : Algebra A (YRing K A)) :=
    Algebra.algebra_ext _ _ fun _ => rfl
  rw [e]
  exact (inferInstance : IsLocalization.Away (xA K A) (YRing K A))

/-- The overlap map `K[T, T⁻¹] → A[1/X]`, `T ↦ X`. -/
def lam : K[T;T⁻¹] →+* YRing K A :=
  IsLocalization.Away.lift (S := K[T;T⁻¹]) (X : K[X]) (g := phiX K A)
    (xY_isUnit K A)

theorem lam_toLaurent (f : K[X]) : lam K A (toLaurent f) = phiX K A f := by
  rw [← LaurentPolynomial.algebraMap_eq_toLaurent]
  exact RingHom.congr_fun (IsLocalization.Away.lift_comp (S := K[T;T⁻¹]) (X : K[X])
    (g := phiX K A) (xY_isUnit K A)) f

theorem lam_T_neg : lam K A (LaurentPolynomial.T (-1)) = yY K A := by
  have h1 : lam K A (LaurentPolynomial.T 1) = xY K A := by
    rw [← Polynomial.toLaurent_X, lam_toLaurent]; rfl
  have h2 : lam K A (LaurentPolynomial.T (-1)) * xY K A = 1 := by
    rw [← h1, ← map_mul, ← LaurentPolynomial.T_add, show (-1 : ℤ) + 1 = 0 by norm_num,
      LaurentPolynomial.T_zero, map_one]
  calc lam K A (LaurentPolynomial.T (-1))
      = lam K A (LaurentPolynomial.T (-1)) * (xY K A * yY K A) := by rw [xY_mul_yY, mul_one]
    _ = yY K A := by rw [← mul_assoc, h2, one_mul]

theorem lam_positive :
    (lam K A).comp OriginalAiryReciprocalBase.laurentCoordinate =
      (algebraMap A (YRing K A)).comp (algebraMap K[X] A) :=
  RingHom.ext fun f => lam_toLaurent K A f

theorem lam_negative :
    (lam K A).comp OriginalAiryReciprocalBase.oppositeCoordinate =
      ((Bsub K A).val.toRingHom).comp (algebraMap K[X] (Bsub K A)) := by
  apply Polynomial.ringHom_ext
  · intro k
    change lam K A (LaurentPolynomial.invert (toLaurent (C k))) =
      algebraMap K[X] (YRing K A) (C k)
    rw [Polynomial.toLaurent_C, LaurentPolynomial.invert_C, ← Polynomial.toLaurent_C,
      lam_toLaurent, algC]
    rfl
  · change lam K A (LaurentPolynomial.invert (toLaurent X)) = algebraMap K[X] (YRing K A) X
    rw [Polynomial.toLaurent_X, LaurentPolynomial.invert_T, lam_T_neg, yY_eq]

/-! ### The glued scheme -/

/-- The overlap `Spec A[1/X]`. -/
abbrev U : Scheme := Spec (.of (YRing K A))

def toB : U K A ⟶ Spec (.of (Bsub K A)) := Spec.map (CommRingCat.ofHom (Bsub K A).val.toRingHom)

def toA : U K A ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A (YRing K A)))

def toL : U K A ⟶ Spec (.of K[T;T⁻¹]) := Spec.map (CommRingCat.ofHom (lam K A))

def coverB : Spec (.of (Bsub K A)) ⟶ Spec (.of K[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap K[X] (Bsub K A)))

def coverA : Spec (.of A) ⟶ Spec (.of K[X]) := Spec.map (CommRingCat.ofHom (algebraMap K[X] A))

theorem squareA : IsPullback (toA K A) (toL K A) (coverA K A)
    (OriginalAiryReciprocalBase.positive (K := K)) ∧ IsOpenImmersion (toA K A) :=
  away_square (algebraMap K[X] A) OriginalAiryReciprocalBase.laurentCoordinate
    (algebraMap A (YRing K A)) (lam K A) (lam_positive K A) X
    OriginalAiryReciprocalBase.laurentCoordinate_localization (A_localization K A)

theorem squareB : IsPullback (toB K A) (toL K A) (coverB K A)
    (OriginalAiryReciprocalBase.negative (K := K)) ∧ IsOpenImmersion (toB K A) :=
  away_square (algebraMap K[X] (Bsub K A)) OriginalAiryReciprocalBase.oppositeCoordinate
    (Bsub K A).val.toRingHom (lam K A) (lam_negative K A) X
    OriginalAiryReciprocalBase.oppositeCoordinate_localization (B_localization K A)

instance : IsOpenImmersion (toA K A) := (squareA K A).2

instance : IsOpenImmersion (toB K A) := (squareB K A).2

/-- The compactification. -/
def P : Scheme := pushout (toB K A) (toA K A)

def jB : Spec (.of (Bsub K A)) ⟶ P K A := pushout.inl _ _

def jA : Spec (.of A) ⟶ P K A := pushout.inr _ _

instance : IsOpenImmersion (jA K A) := (Ladic.binaryGluing_open (toB K A) (toA K A)).2

theorem glue_cond : toB K A ≫ (coverB K A ≫ OriginalAiryReciprocalBase.affine) =
    toA K A ≫ (coverA K A ≫ OriginalAiryReciprocalBase.infinity) := by
  rw [← Category.assoc, (squareB K A).1.w, ← Category.assoc, (squareA K A).1.w]
  simp only [Category.assoc]
  exact congrArg (fun f => toL K A ≫ f)
    (pushout.condition (f := OriginalAiryReciprocalBase.negative (K := K))
      (g := OriginalAiryReciprocalBase.positive))

def piP : P K A ⟶ OriginalAiryReciprocalBase.base (K := K) :=
  pushout.desc _ _ (glue_cond K A)

theorem jB_pi : jB K A ≫ piP K A = coverB K A ≫ OriginalAiryReciprocalBase.affine :=
  pushout.inl_desc _ _ _

theorem jA_pi : jA K A ≫ piP K A = coverA K A ≫ OriginalAiryReciprocalBase.infinity :=
  pushout.inr_desc _ _ _

theorem cartB : IsPullback (jB K A) (coverB K A) (piP K A)
    (OriginalAiryReciprocalBase.affine (K := K)) :=
  Ladic.binaryGluing_pullback_left (toB K A) (toA K A) OriginalAiryReciprocalBase.negative
    OriginalAiryReciprocalBase.positive (coverB K A) (coverA K A) (toL K A) (piP K A)
    (jB_pi K A) (jA_pi K A) (squareA K A).1

theorem cartA : IsPullback (jA K A) (coverA K A) (piP K A)
    (OriginalAiryReciprocalBase.infinity (K := K)) :=
  Ladic.binaryGluing_pullback_right (toB K A) (toA K A) OriginalAiryReciprocalBase.negative
    OriginalAiryReciprocalBase.positive (coverB K A) (coverA K A) (toL K A) (piP K A)
    (jB_pi K A) (jA_pi K A) (squareB K A).1

instance : IsFinite (coverA K A) := by
  unfold coverA
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance : IsFinite (coverB K A) := by
  unfold coverB
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance : IsFinite (piP K A) :=
  Ladic.property_of_binary_pullbacks (@IsFinite) OriginalAiryReciprocalBase.affine
    OriginalAiryReciprocalBase.infinity OriginalAiryReciprocalBase.covered (piP K A)
    (jB K A) (jA K A) (coverB K A) (coverA K A) (cartB K A) (cartA K A)
    inferInstance inferInstance

/-- The structure map of the compactification. -/
def pP : P K A ⟶ Spec (.of K) := piP K A ≫ OriginalAiryReciprocalBase.structureMap

instance : IsProper (pP K A) := by
  unfold pP
  infer_instance

theorem jA_p : jA K A ≫ pP K A =
    Spec.map (CommRingCat.ofHom ((algebraMap K[X] A).comp Polynomial.C)) := by
  rw [pP, ← Category.assoc, jA_pi, Category.assoc,
    OriginalAiryReciprocalBase.infinity_structure, coverA, OriginalAiryReciprocalBase.constants,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]

theorem algB_comp : (algebraMap K[X] (Bsub K A)).comp C = algebraMap K (Bsub K A) :=
  RingHom.ext fun k => Subtype.ext (algC K A k)

theorem jB_p : jB K A ≫ pP K A = Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A))) := by
  rw [pP, ← Category.assoc, jB_pi, Category.assoc,
    OriginalAiryReciprocalBase.affine_structure, coverB, OriginalAiryReciprocalBase.constants,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, algB_comp]

/-! ### The augmentation at infinity -/

theorem yc_mem_prime (I : Ideal (Bsub K A)) [hI : I.IsPrime] (hy : yB K A ∈ I)
    {c : YRing K A} (hc : c ∈ Csub K A) :
    (⟨yY K A * c, mul_mem_B K A hc⟩ : Bsub K A) ∈ I := by
  apply hI.mem_of_pow_mem 2
  have : (⟨yY K A * c, mul_mem_B K A hc⟩ : Bsub K A) ^ 2 =
      yB K A * ⟨yY K A * (c * c), mul_mem_B K A (mul_mem hc hc)⟩ :=
    Subtype.ext (by simp only [SubmonoidClass.coe_pow, MulMemClass.coe_mul, yB]; ring)
  rw [this]
  exact I.mul_mem_right _ hy

theorem ker_le : RingHom.ker (algebraMap K[X] (Bsub K A)) ≤
    RingHom.ker (Polynomial.constantCoeff (R := K)) := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  have : f = 0 := aevalY_injective K A (by
    rw [map_zero]; exact congrArg Subtype.val hf)
  rw [this]; exact zero_mem _

theorem exists_aug : ∃ ε : Bsub K A →ₐ[K] K, ε (yB K A) = 0 ∧
    ∀ (I : Ideal (Bsub K A)), I.IsPrime → yB K A ∈ I →
      ∀ b : Bsub K A, b - algebraMap K (Bsub K A) (ε b) ∈ I := by
  haveI : (RingHom.ker (Polynomial.constantCoeff (R := K))).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun k => ⟨C k, coeff_C_zero⟩
  obtain ⟨M, hM, hMc⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := Bsub K A)
    (RingHom.ker (Polynomial.constantCoeff (R := K))) (ker_le K A)
  have hyM : yB K A ∈ M := by
    have hX : (X : K[X]) ∈ M.comap (algebraMap K[X] (Bsub K A)) := by
      rw [hMc, RingHom.mem_ker, constantCoeff_apply, coeff_X_zero]
    rw [← algebraMap_B_X]; exact hX
  have hdec : ∀ b : Bsub K A, ∃ k : K, ∃ c, ∃ hc : c ∈ Csub K A,
      b = algebraMap K (Bsub K A) k + ⟨yY K A * c, mul_mem_B K A hc⟩ := by
    rintro ⟨b, k, c, hc, rfl⟩
    exact ⟨k, c, hc, rfl⟩
  haveI : Nontrivial (Bsub K A ⧸ M) := Ideal.Quotient.nontrivial_iff.mpr hM.ne_top
  have hsurj : Function.Surjective (Algebra.ofId K (Bsub K A ⧸ M)) := by
    intro q
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨k, c, hc, rfl⟩ := hdec b
    refine ⟨k, ?_⟩
    rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr (yc_mem_prime K A M hyM hc), add_zero,
      Algebra.ofId_apply, Ideal.Quotient.mk_algebraMap]
  let e : K ≃ₐ[K] Bsub K A ⧸ M :=
    AlgEquiv.ofBijective (Algebra.ofId K (Bsub K A ⧸ M))
      ⟨(algebraMap K (Bsub K A ⧸ M)).injective, hsurj⟩
  let ε : Bsub K A →ₐ[K] K := (e.symm : Bsub K A ⧸ M →ₐ[K] K).comp (Ideal.Quotient.mkₐ K M)
  have hε0 : ∀ b ∈ M, ε b = 0 := by
    intro b hb
    simp only [ε, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero]
  refine ⟨ε, hε0 _ hyM, ?_⟩
  intro I hI hyI b
  obtain ⟨k, c, hc, rfl⟩ := hdec b
  rw [map_add, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
    hε0 _ (yc_mem_prime K A M hyM hc), add_zero, add_sub_cancel_left]
  exact yc_mem_prime K A I hyI hc

/-- The augmentation of `B ⊗_K Ω` onto `Ω`. -/
def mu (Ω : Type) [Field Ω] [Algebra K Ω] (ε : Bsub K A →ₐ[K] K) : Bsub K A ⊗[K] Ω →ₐ[K] Ω :=
  Algebra.TensorProduct.lift ((Algebra.ofId K Ω).comp ε) (AlgHom.id K Ω)
    (fun _ _ => Commute.all _ _)

theorem mu_tmul (Ω : Type) [Field Ω] [Algebra K Ω] (ε : Bsub K A →ₐ[K] K)
    (b : Bsub K A) (w : Ω) : mu K A Ω ε (b ⊗ₜ w) = algebraMap K Ω (ε b) * w := by
  simp [mu]

theorem tensor_ker_le (Ω : Type) [Field Ω] [Algebra K Ω] (ε : Bsub K A →ₐ[K] K)
    (hε : ∀ (I : Ideal (Bsub K A)), I.IsPrime → yB K A ∈ I →
      ∀ b : Bsub K A, b - algebraMap K (Bsub K A) (ε b) ∈ I)
    (Q : Ideal (Bsub K A ⊗[K] Ω)) [hQp : Q.IsPrime] (hQ : yB K A ⊗ₜ[K] (1 : Ω) ∈ Q) :
    RingHom.ker (mu K A Ω ε).toRingHom ≤ Q := by
  let I : Ideal (Bsub K A) := Q.comap (Algebra.TensorProduct.includeLeftRingHom)
  haveI : I.IsPrime := Ideal.comap_isPrime _ _
  have hyI : yB K A ∈ I := hQ
  let π := Ideal.Quotient.mkₐ K (A := Bsub K A ⊗[K] Ω) Q
  have key : π = (π.comp Algebra.TensorProduct.includeRight).comp (mu K A Ω ε) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    simp only [AlgHom.comp_apply, mu_tmul, Algebra.TensorProduct.includeRight_apply, π,
      Ideal.Quotient.mkₐ_eq_mk]
    rw [Ideal.Quotient.eq]
    have h : a ⊗ₜ[K] b - (1 : Bsub K A) ⊗ₜ[K] (algebraMap K Ω (ε a) * b) =
        ((a - algebraMap K (Bsub K A) (ε a)) ⊗ₜ[K] (1 : Ω)) * ((1 : Bsub K A) ⊗ₜ[K] b) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.sub_tmul,
        Algebra.algebraMap_eq_smul_one (A := Bsub K A), TensorProduct.smul_tmul,
        ← Algebra.smul_def]
    rw [h]
    exact Q.mul_mem_right _ (hε I inferInstance hyI a)
  intro t ht
  rw [RingHom.mem_ker] at ht
  have h1 : π t = π (Algebra.TensorProduct.includeRight (mu K A Ω ε t)) := by
    conv_lhs => rw [key]
    rfl
  have h2 : (mu K A Ω ε) t = 0 := ht
  rw [h2, map_zero, map_zero] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.mp h1

/-! ### The geometric fibre at infinity -/

theorem geometric (ε : Bsub K A →ₐ[K] K) (hεy : ε (yB K A) = 0)
    (hε : ∀ (I : Ideal (Bsub K A)), I.IsPrime → yB K A ∈ I →
      ∀ b : Bsub K A, b - algebraMap K (Bsub K A) (ε b) ∈ I)
    (Ω : Type) [Field Ω] [Algebra K Ω] :
    ∃ z : Spec (.of Ω) ⟶ pullback (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))),
      z ≫ pullback.snd _ _ = 𝟙 _ ∧
      Set.range z = (pullback.fst (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⁻¹'
        Set.range (jA K A))ᶜ := by
  let ε' : Bsub K A →ₐ[K] Ω := (Algebra.ofId K Ω).comp ε
  let μ : Bsub K A ⊗[K] Ω →+* Ω := (mu K A Ω ε).toRingHom
  have e₁ : Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A))) ≫ 𝟙 _ = jB K A ≫ pP K A := by
    rw [Category.comp_id, jB_p]
  have e₂ : (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ≫ 𝟙 _ = 𝟙 _ ≫ (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := by simp
  let φ := pullback.map _ _ (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) (jB K A) (𝟙 _) (𝟙 _) e₁ e₂
  let iso := pullbackSpecIso K (Bsub K A) Ω
  let z : Spec (.of Ω) ⟶ pullback (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) := Spec.map (CommRingCat.ofHom μ) ≫ iso.inv ≫ φ
  have hφfst : φ ≫ pullback.fst (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) = pullback.fst _ _ ≫ jB K A :=
    pullback.lift_fst _ _ _
  have hφsnd : φ ≫ pullback.snd (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) = pullback.snd _ _ := by
    simp only [φ, pullback.lift_snd, Category.comp_id]
  have hμL : μ.comp Algebra.TensorProduct.includeLeftRingHom = (ε' : Bsub K A →+* Ω) := by
    ext b
    simp [μ, ε', Algebra.TensorProduct.includeLeftRingHom_apply, mu_tmul]
  have hμR : μ.comp (Algebra.TensorProduct.includeRight : Ω →ₐ[K] Bsub K A ⊗[K] Ω) =
      RingHom.id Ω := by
    ext w
    simp [μ, mu_tmul]
  have hzfst : z ≫ pullback.fst (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) =
      Spec.map (CommRingCat.ofHom (ε' : Bsub K A →+* Ω)) ≫ jB K A := by
    simp only [z, Category.assoc, hφfst, iso, pullbackSpecIso_inv_fst_assoc]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hμL]
  have hzsnd : z ≫ pullback.snd (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) = 𝟙 _ := by
    simp only [z, Category.assoc, hφsnd, iso, pullbackSpecIso_inv_snd]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hμR, CommRingCat.ofHom_id, Spec.map_id]
  refine ⟨z, hzsnd, ?_⟩
  have yunit : IsUnit (yY K A) := yY_isUnit K A
  ext w
  simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩ ⟨a, ha⟩
    have hzt := congrArg (fun m => m t) hzfst
    simp only [Scheme.Hom.comp_apply] at hzt
    rw [hzt] at ha
    obtain ⟨u, hu, -⟩ := (Ladic.binaryGluing_eq_iff (toB K A) (toA K A) _ a).mp ha.symm
    have h2 : yY K A ∈ (u : PrimeSpectrum (YRing K A)).asIdeal := by
      change yB K A ∈ (PrimeSpectrum.asIdeal (R := Bsub K A) (toB K A u))
      rw [hu]
      change ε' (yB K A) ∈ PrimeSpectrum.asIdeal (R := Ω) t
      simp [ε', hεy]
    exact (u : PrimeSpectrum (YRing K A)).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 yunit)
  · intro hw
    have hmem : pullback.fst (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w ∈ Set.range (jB K A) := by
      rcases Ladic.binaryGluing_jointly_surjective (toB K A) (toA K A)
          (pullback.fst (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w) with ⟨b, hb⟩ | ⟨a, ha⟩
      · exact ⟨b, hb⟩
      · exact (hw ⟨a, ha⟩).elim
    have hwφ : w ∈ Set.range φ := by
      rw [Scheme.Pullback.range_map]
      exact ⟨hmem, ⟨pullback.snd (pP K A) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w, rfl⟩⟩
    obtain ⟨w', rfl⟩ := hwφ
    have hnot : ∀ u, toB K A u ≠ pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A)))) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w' := by
      intro u hu
      apply hw
      refine ⟨toA K A u, ?_⟩
      have e1 := congrArg (fun m => m w') hφfst
      simp only [Scheme.Hom.comp_apply] at e1
      rw [e1, ← hu]
      have e2 := congrArg (fun m => m u) (pushout.condition (f := toB K A) (g := toA K A))
      simp only [Scheme.Hom.comp_apply] at e2
      exact e2.symm
    set Q := iso.hom w' with hQdef
    have hfst : pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A)))) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w' =
        Spec.map (CommRingCat.ofHom Algebra.TensorProduct.includeLeftRingHom) Q := by
      rw [hQdef, ← Scheme.Hom.comp_apply]
      exact congrArg (fun m => m w') (pullbackSpecIso_hom_fst K (Bsub K A) Ω).symm
    have hyQ : yB K A ⊗ₜ[K] (1 : Ω) ∈ (Q : PrimeSpectrum (Bsub K A ⊗[K] Ω)).asIdeal := by
      by_contra hcon
      letI : Algebra (Bsub K A) (YRing K A) := ((Bsub K A).val.toRingHom).toAlgebra
      haveI := B_localization K A
      have hr := PrimeSpectrum.localization_away_comap_range (YRing K A)
        (algebraMap K[X] (Bsub K A) X)
      have hbo : algebraMap K[X] (Bsub K A) X ∉
          PrimeSpectrum.asIdeal (R := Bsub K A) (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A)))) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w') := by
        rw [hfst, algebraMap_B_X]
        exact hcon
      rw [Set.ext_iff] at hr
      obtain ⟨u, hu⟩ := (hr (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K (Bsub K A)))) (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) w')).mpr hbo
      exact hnot u hu
    have hle := tensor_ker_le K A Ω ε hε (Q : PrimeSpectrum (Bsub K A ⊗[K] Ω)).asIdeal hyQ
    have hmax : (RingHom.ker μ).IsMaximal :=
      RingHom.ker_isMaximal_of_surjective μ fun w =>
        ⟨(1 : Bsub K A) ⊗ₜ[K] w, by simp [μ, mu_tmul]⟩
    have hQ : (Q : PrimeSpectrum (Bsub K A ⊗[K] Ω)).asIdeal = RingHom.ker μ :=
      (hmax.eq_of_le (Q : PrimeSpectrum (Bsub K A ⊗[K] Ω)).isPrime.ne_top hle).symm
    refine ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Ω), ?_⟩
    have hpt : Spec.map (CommRingCat.ofHom μ) (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum Ω) = Q := by
      apply PrimeSpectrum.ext
      change Ideal.comap μ ⊥ = _
      rw [← RingHom.ker_eq_comap_bot, hQ]
    change (Spec.map (CommRingCat.ofHom μ) ≫ iso.inv ≫ φ) _ = φ w'
    have hinv : iso.inv (iso.hom w') = w' := by
      have := congrArg (fun m => m w') iso.hom_inv_id
      simp only [Scheme.Hom.comp_apply] at this
      exact this
    rw [Scheme.Hom.comp_apply, hpt, Scheme.Hom.comp_apply, hQdef, hinv]

end OnePoint

open OnePoint in
/-- A proper compactification of `Spec A`, for `A` finite free over `K[X]`, with exactly one
geometric point at infinity in every geometric fibre; that point is a section. -/
theorem exists_onePointCompactification {K : Type} [Field K] (A : Type) [CommRing A]
    [Algebra K[X] A] [Module.Finite K[X] A] [Module.Free K[X] A] [Nontrivial A] :
    ∃ (P : Scheme) (j : Spec (.of A) ⟶ P) (p : P ⟶ Spec (.of K)),
      IsOpenImmersion j ∧ IsProper p ∧
      j ≫ p = Spec.map (CommRingCat.ofHom ((algebraMap K[X] A).comp Polynomial.C)) ∧
      ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] [Algebra K Ω],
        ∃ z : Spec (.of Ω) ⟶ pullback p (Spec.map (CommRingCat.ofHom (algebraMap K Ω))),
          z ≫ pullback.snd _ _ = 𝟙 _ ∧
          Set.range z = (pullback.fst p (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) ⁻¹'
            Set.range j)ᶜ := by
  obtain ⟨ε, hεy, hε⟩ := exists_aug K A
  refine ⟨P K A, jA K A, pP K A, inferInstance, inferInstance, jA_p K A, ?_⟩
  intro Ω _ _ _
  exact geometric K A ε hεy hε Ω

end Suzuki.SuzukiEndpoint

#print axioms Suzuki.SuzukiEndpoint.exists_onePointCompactification
