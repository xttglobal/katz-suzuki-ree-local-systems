/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeLocalComparison
import Ree.OriginalLocalFourierProductCurve
import Ree.OriginalLaurentQuadraticUnitGaussASCover
import Ladic.PrimeASBaseChange
import Mathlib.RingTheory.Polynomial.Quotient
import Mathlib.RingTheory.TensorProduct.Pi

/-! The two sheets in the tensor pullback of the original Ree Fourier cover
to an exact critical disc. -/
noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000

private theorem oppositeRoots_coprime {A : Type*} [CommRing A] [CharP A 3] (r : Aˣ) :
    IsCoprime (X - C (r : A)) (X - C (-(r : A))) := by
  have htwo : (2 : A) = -1 := by
    have ht : (3 : A) = 0 := CharP.cast_eq_zero A 3
    linear_combination ht
  have hr : (-(r : A)) - (r : A) = r := by
    calc
      _ = -(2 : A) * (r : A) := by ring
      _ = r := by rw [htwo, neg_neg, one_mul]
  have hd : X - C (r : A) - (X - C (-(r : A))) = C (r : A) := calc
    _ = C (-(r : A) - r) := by rw [map_sub]; ring
    _ = C (r : A) := congrArg C hr
  refine ⟨C (↑r⁻¹ : A), -C (↑r⁻¹ : A), ?_⟩
  rw [neg_mul, ← sub_eq_add_neg, ← mul_sub, hd, ← map_mul]
  simp

private def oppositeRootsSplit {A : Type*} [CommRing A] [CharP A 3] (r : Aˣ) :
    QuadraticKummerAlgebra ((r : A)^2) ≃ₐ[A] A × A := by
  let I : Ideal A[X] := Ideal.span {X - C (r : A)}
  let J : Ideal A[X] := Ideal.span {X - C (-(r : A))}
  have hc : IsCoprime I J := (Ideal.isCoprime_span_singleton_iff _ _).2 (oppositeRoots_coprime r)
  have hf : (X - C (r : A)) * (X - C (-(r : A))) =
      quadraticKummerPolynomial ((r : A)^2) := by
    rw [map_neg, quadraticKummerPolynomial, map_pow]
    ring
  have hi : Ideal.span {quadraticKummerPolynomial ((r : A)^2)} = I ⊓ J := by
    rw [← Ideal.mul_eq_inf_of_isCoprime hc]
    change _ = Ideal.span {X - C (r : A)} * Ideal.span {X - C (-(r : A))}
    rw [Ideal.span_singleton_mul_span_singleton, hf]
  let e := (Ideal.quotEquivOfEq hi).trans
    ((Ideal.quotientInfEquivQuotientProd I J hc).trans
      ((quotientSpanXSubCAlgEquiv (r : A)).toRingEquiv.prodCongr
        (quotientSpanXSubCAlgEquiv (-(r : A))).toRingEquiv))
  refine { e with commutes' := fun a => ?_ }
  apply Prod.ext
  · change (e (Ideal.Quotient.mk _ (C a))).1 = a
    simp [e, I, J]
  · change (e (Ideal.Quotient.mk _ (C a))).2 = a
    simp [e, I, J]

private theorem oppositeRootsSplit_generator {A : Type*} [CommRing A] [CharP A 3]
    (r : Aˣ) :
    oppositeRootsSplit r (quadraticKummerGenerator ((r : A)^2)) = ((r : A), -(r : A)) := by
  apply Prod.ext
  · exact Polynomial.eval_X
  · exact Polynomial.eval_X

private def quadraticParameterCongr {T : Type*} [CommRing T] {a b : T} (h : a = b) :
    QuadraticKummerAlgebra a ≃ₐ[T] QuadraticKummerAlgebra b := by
  subst b
  exact AlgEquiv.refl

private theorem quadraticParameterCongr_generator {T : Type*} [CommRing T]
    {a b : T} (h : a = b) :
    quadraticParameterCongr h (quadraticKummerGenerator a) = quadraticKummerGenerator b := by
  subst b
  rfl

private def splitQuadraticBaseChange {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CharP T 3] (a : R) (x : Tˣ) (hx : (x : T)^2 = algebraMap R T a) :
    T ⊗[R] QuadraticKummerAlgebra a ≃ₐ[T] T × T :=
  (quadraticKummerBaseChangeEquiv a).trans
    ((quadraticParameterCongr hx.symm).trans (oppositeRootsSplit x))

private theorem splitQuadraticBaseChange_generator {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CharP T 3] (a : R) (x : Tˣ) (hx : (x : T)^2 = algebraMap R T a) :
    splitQuadraticBaseChange a x hx ((1 : T) ⊗ₜ[R] quadraticKummerGenerator a) =
      ((x : T), -(x : T)) := by
  have he : quadraticKummerBaseChangeEquiv (B := T) a
      ((1 : T) ⊗ₜ[R] quadraticKummerGenerator a) =
      quadraticKummerGenerator (algebraMap R T a) :=
    quadraticKummerTensorForward_generator a
  simp only [splitQuadraticBaseChange, AlgEquiv.trans_apply, he, quadraticParameterCongr_generator]
  exact oppositeRootsSplit_generator x

private def splitProductCover {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CharP T 3] (f a : R) (x : Tˣ)
    (hx : (x : T)^2 = algebraMap R T a) {g : T}
    (gauge : PrimeASAlgebra 3 (algebraMap R T f) ≃ₐ[T] PrimeASAlgebra 3 g) :
    T ⊗[R] (PrimeASAlgebra 3 f ⊗[R] QuadraticKummerAlgebra a) ≃ₐ[T]
      PrimeASAlgebra 3 g × PrimeASAlgebra 3 g := by
  let split := splitQuadraticBaseChange a x hx
  let cubic := (primeASBaseChangeEquiv 3 f).trans gauge
  let changeBase :=
    (Algebra.TensorProduct.assoc R R T T (PrimeASAlgebra 3 f) (QuadraticKummerAlgebra a)).symm.trans
      (Algebra.TensorProduct.cancelBaseChange R T T (T ⊗[R] PrimeASAlgebra 3 f)
        (QuadraticKummerAlgebra a)).symm
  let sheets := (Algebra.TensorProduct.congr cubic split).trans
    (Algebra.TensorProduct.prodRight T T (PrimeASAlgebra 3 g) T T)
  let unit := Algebra.TensorProduct.rid T T (PrimeASAlgebra 3 g)
  exact changeBase.trans (sheets.trans (unit.prodCongr unit))

private theorem splitProductCover_generator {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CharP T 3] (f a : R) (x : Tˣ)
    (hx : (x : T)^2 = algebraMap R T a) {g : T}
    (gauge : PrimeASAlgebra 3 (algebraMap R T f) ≃ₐ[T] PrimeASAlgebra 3 g) :
    splitProductCover f a x hx gauge
      ((1 : T) ⊗ₜ[R] ((1 : PrimeASAlgebra 3 f) ⊗ₜ[R] quadraticKummerGenerator a)) =
      (algebraMap T (PrimeASAlgebra 3 g) (x : T),
        algebraMap T (PrimeASAlgebra 3 g) (-(x : T))) := by
  have hc : gauge (primeASBaseChangeEquiv (B := T) 3 f
      ((1 : T) ⊗ₜ[R] (1 : PrimeASAlgebra 3 f))) = 1 := by
    change gauge (primeASBaseChangeEquiv (B := T) 3 f 1) = 1
    simp only [map_one]
  simp only [splitProductCover, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.prodRight_tmul, AlgEquiv.prodCongr_apply, Equiv.prodCongr_apply,
    Prod.map, AlgEquiv.coe_toAlgHom, hc, splitQuadraticBaseChange_generator,
    Algebra.algebraMap_eq_smul_one]
  rfl

private theorem splitProductCover_cubic {R T : Type*} [CommRing R] [CommRing T]
    [Algebra R T] [CharP T 3] (f a : R) (x : Tˣ)
    (hx : (x : T)^2 = algebraMap R T a) {g : T}
    (gauge : PrimeASAlgebra 3 (algebraMap R T f) ≃ₐ[T] PrimeASAlgebra 3 g) :
    splitProductCover f a x hx gauge
      ((1 : T) ⊗ₜ[R] (primeASGenerator 3 f ⊗ₜ[R] (1 : QuadraticKummerAlgebra a))) =
      (gauge (primeASGenerator 3 (algebraMap R T f)),
        gauge (primeASGenerator 3 (algebraMap R T f))) := by
  have hc : (primeASBaseChangeEquiv (B := T) 3 f)
      ((1 : T) ⊗ₜ[R] primeASGenerator 3 f) =
        primeASGenerator 3 (algebraMap R T f) := primeASTensorForward_generator 3 f
  have hu : splitQuadraticBaseChange a x hx
      ((1 : T) ⊗ₜ[R] (1 : QuadraticKummerAlgebra a)) = (1, 1) := by
    change splitQuadraticBaseChange a x hx 1 = 1
    exact map_one _
  simp only [splitProductCover, AlgEquiv.trans_apply, Algebra.TensorProduct.assoc_symm_tmul,
    Algebra.TensorProduct.cancelBaseChange_symm_tmul, Algebra.TensorProduct.congr_apply,
    Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.prodRight_tmul, AlgEquiv.prodCongr_apply,
    Equiv.prodCongr_apply, Prod.map, AlgEquiv.coe_toAlgHom, hc, hu]
  exact Prod.ext (one_smul T _) (one_smul T _)

variable {n : ℕ} (hn : 1 ≤ n) (η : (FiniteConstants n)ˣ) (i : FiniteConstants n)

local notation "L" => originalQuadraticChartField hn η i
local notation "G" => originalQuadraticUnitGaussRing hn η i
local notation "s" => originalQuadraticChartS hn η i
local notation "c" => originalQuadraticChartCenter hn η i
local notation "b" => originalQuadraticChartScale hn η i
local notation "f" => originalQuadraticUnitGaussFullPhase hn η i
local notation "r" => originalQuadraticUnitGaussReducedPhase hn η i

/-- The map from the original integration line to the exact closed disc. -/
def originalCriticalDiscMap : L[X] →+* G :=
  (originalQuadraticUnitGaussEmbedding hn η i).comp
    (Polynomial.compRingHom (C c + C b * X))

local instance : Algebra L[X] G := (originalCriticalDiscMap hn η i).toAlgebra

/-- The restriction of the original product-cover coordinate ring. -/
abbrev OriginalCriticalDiscPullback :=
  G ⊗[L[X]] OriginalLocalFourierProductAlgebra n s

private theorem originalCriticalDiscMap_kummer :
    algebraMap L[X] G (C s * X) =
      originalQuadraticUnitGaussEmbedding hn η i (C s * (C c + C b * X)) := by
  change (originalQuadraticUnitGaussEmbedding hn η i)
    ((C s * X).comp (C c + C b * X)) = _
  rw [mul_comp, C_comp, X_comp]

/-- The chosen positive sheet uses the unit root with analytic correction
congruent to one. -/
def originalCriticalDiscKummerRoot : Gˣ :=
  (Classical.choose_spec (originalCriticalPair_analytic_lifts hn η i)).2.2.2.2.2.unit

private theorem originalCriticalDiscKummerRoot_sq :
    (originalCriticalDiscKummerRoot hn η i : G)^2 = algebraMap L[X] G (C s * X) := by
  rw [originalCriticalDiscMap_kummer, originalCriticalDiscKummerRoot, IsUnit.unit_spec]
  exact (Classical.choose_spec (originalCriticalPair_analytic_lifts hn η i)).2.2.2.1

/-- The coefficient involution negates the root used in the tensor splitting. -/
theorem originalCriticalDiscKummerRoot_involution :
    originalQuadraticCompletedChartInvolution hn η i (originalCriticalDiscKummerRoot hn η i : G) =
      -(originalCriticalDiscKummerRoot hn η i : G) := by
  rw [originalCriticalDiscKummerRoot, IsUnit.unit_spec]
  exact (Classical.choose_spec (originalCriticalPair_analytic_lifts hn η i)).2.2.2.2.1

/-- The base change of the original Fourier cover is the product of the two
Artin–Schreier covers with the completed Gaussian phase. -/
def originalCriticalDiscPullbackEquiv :
    OriginalCriticalDiscPullback hn η i ≃ₐ[G]
      PrimeASAlgebra 3 r × PrimeASAlgebra 3 r :=
  splitProductCover (descentPhase n s) (C s * X) (originalCriticalDiscKummerRoot hn η i)
    (originalCriticalDiscKummerRoot_sq hn η i) (originalQuadraticUnitGaussASCoverEquiv hn η i)

/-- The original universal quadratic root goes to the two labelled roots. -/
theorem originalCriticalDiscPullbackEquiv_root :
    originalCriticalDiscPullbackEquiv hn η i
      ((1 : G) ⊗ₜ[L[X]]
        ((1 : LocalQuotientCurveAlgebra n s) ⊗ₜ[L[X]] quadraticKummerGenerator (C s * X))) =
      (algebraMap G (PrimeASAlgebra 3 r) (originalCriticalDiscKummerRoot hn η i : G),
        algebraMap G (PrimeASAlgebra 3 r) (-(originalCriticalDiscKummerRoot hn η i : G))) :=
  splitProductCover_generator (descentPhase n s) (C s * X)
    (originalCriticalDiscKummerRoot hn η i) (originalCriticalDiscKummerRoot_sq hn η i)
    (originalQuadraticUnitGaussASCoverEquiv hn η i)

end Ree.LaurentTower

namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 300000

section CommonField
variable {L : Type} [Field L] [CharP L 3] [IsAlgClosed L]
variable (v : Valuation L NNReal)
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
local notation "G" => unitGaussCompletion v
local notation "emb" => polynomialUnitGaussEmbedding v

/-- A common-field Gaussian chart with its two generator images and the
strict perturbations that enter reduction. -/
structure CriticalPureGaussianPackage {R T : Type} [CommRing R] [NormedCommRing T]
    [Algebra R T] (f a : R) (reduced z θ perturbation error : T) where
  unit : Tˣ
  gauge : T
  unit_strict : ‖(unit : T) - 1‖ < 1
  gauge_strict : ‖gauge‖ < 1
  unit_equation : (unit : T)^2 = 1 + perturbation
  gauge_equation : gauge^3 - gauge = error
  equiv :
    T ⊗[R] (PrimeASAlgebra 3 f ⊗[R] QuadraticKummerAlgebra a) ≃ₐ[T]
      PrimeASAlgebra 3 reduced × PrimeASAlgebra 3 reduced
  quadratic_image :
    let H := PrimeASAlgebra 3 reduced
    let x := z * (unit : T)
    equiv ((1 : T) ⊗ₜ[R] ((1 : PrimeASAlgebra 3 f) ⊗ₜ[R]
      quadraticKummerGenerator a)) = (algebraMap T H x, algebraMap T H (-x))
  cubic_image :
    let H := PrimeASAlgebra 3 reduced
    let y := primeASGenerator 3 reduced + algebraMap T H (θ + gauge)
    equiv ((1 : T) ⊗ₜ[R] (primeASGenerator 3 f ⊗ₜ[R]
      (1 : QuadraticKummerAlgebra a))) = (y, y)

/-- Choose the two critical sheets using a specified square root and the
exact-centre scalar in the splitting tower. -/
def criticalPureGaussianPackage {n : ℕ} (hn : 1 ≤ n) (s c : L) (b : Lˣ)
    (hs : 1 < v s) (hc : v c = 1)
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * (b : L) ^ 2 = -1)
    (z : L) (hz : z^2 = s*c) (y : L) (hy : y ^ 3 - y = (descentPhase n s).eval c) :
    letI : Algebra L[X] G := ((emb).comp (Polynomial.compRingHom (C c + C (b : L) * X))).toAlgebra
    CriticalPureGaussianPackage (descentPhase n s) (C s * X) (emb (X^2))
      (emb (C z)) (emb (C y)) (emb (C ((b : L) / c) * X))
      (emb (quadraticChartPhase n s c b - X^2)) := by
  letI : Algebra L[X] G := ((emb).comp (Polynomial.compRingHom (C c + C (b : L) * X))).toAlgebra
  have hs0 : s ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hs
    exact (not_lt_of_ge zero_le_one) hs
  have hc0 : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hc
    exact zero_ne_one hc
  have hbval : v b ^ 2 = 1 / v s ^ (3 * h n + 2) := by
    have hval := congrArg v hquad
    simp only [map_mul, map_pow, hc, one_pow, mul_one, Valuation.map_neg, map_one] at hval
    rw [eq_div_iff (pow_ne_zero _ (ne_of_gt (zero_lt_one.trans hs))), mul_comm]
    exact hval
  have hbs : v b < 1 := by
    apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
    rw [hbval, one_pow, one_div]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hs (by omega))
  let t := emb (C ((b : L) / c) * X)
  have ht : ‖t‖ < 1 := by
    apply polynomialUnitGaussEmbedding_strict
    intro j
    rw [coeff_C_mul, coeff_X]
    split_ifs
    · rwa [mul_one, map_div₀, hc, div_one]
    · simp
  let u := Classical.choose (strictSquareRootUnit (unitGaussCompletion_norm_nonarchimedean v) t ht)
  have hu := (Classical.choose_spec (strictSquareRootUnit
    (unitGaussCompletion_norm_nonarchimedean v) t ht)).2
  have hz0 : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by decide : 2 ≠ 0)] at hz
    exact mul_ne_zero hs0 hc0 hz.symm
  let x : Gˣ := (Units.map ((emb).comp Polynomial.C).toMonoidHom (Units.mk0 z hz0)) * u
  have hx : (x : G)^2 = algebraMap L[X] G (C s * X) := by
    change (emb (C z) * (u : G)) ^ 2 = emb ((C s * X).comp (C c + C (b : L) * X))
    rw [mul_pow, hu]
    dsimp only [t]
    rw [mul_comp, C_comp, X_comp, ← map_one emb, ← map_add, ← map_pow, ← map_mul]
    congr 1
    have hcb : c * ((b : L) / c) = b := by rw [mul_comm, div_mul_cancel₀ _ hc0]
    rw [← C_pow, hz, C_mul, mul_assoc, mul_add, mul_one, ← mul_assoc, ← C_mul, hcb]
  let err := emb (quadraticChartPhase n s c b - X^2)
  have he : ‖err‖ < 1 := polynomialUnitGaussEmbedding_strict v _
    (quadraticChartPhase_error_coeff_small v hn s c b hs hc hbval hcrit hquad)
  let yG := emb (C y)
  have hyG : yG ^ 3 - yG = emb (C ((descentPhase n s).eval c)) := by
    dsimp only [yG]
    rw [← map_pow, ← map_sub, ← C_pow, ← C_sub, hy]
  let g := smallFrobeniusASGauge err
  have hg : g ^ 3 - g = err := smallFrobeniusASGauge_equation err he
  have hshift : (yG + g) ^ 3 - (yG + g) =
      algebraMap L[X] G (descentPhase n s) - emb (X^2) := by
    rw [add_pow_char]
    change yG ^ 3 + g ^ 3 - (yG + g) =
      emb ((descentPhase n s).comp (C c + C (b : L) * X)) - emb (X^2)
    have herror : err =
        emb ((descentPhase n s).comp (C c + C (b : L) * X)) -
          emb (C ((descentPhase n s).eval c)) - emb (X^2) := by
      dsimp only [err, quadraticChartPhase]
      rw [map_sub, map_sub]
    rw [herror] at hg
    linear_combination hyG + hg
  let shift : PrimeASAlgebra 3 (algebraMap L[X] G (descentPhase n s)) ≃ₐ[G]
      PrimeASAlgebra 3 (emb (X^2)) := primeASPhaseShiftEquiv 3 _ _ (yG + g) hshift
  refine ⟨u, g, (Classical.choose_spec (strictSquareRootUnit
    (unitGaussCompletion_norm_nonarchimedean v) t ht)).1,
    (smallFrobeniusASGauge_norm err he (unitGaussCompletion_norm_nonarchimedean v)).trans_lt he,
    hu, hg, splitProductCover (descentPhase n s) (C s * X) x hx shift, ?_, ?_⟩
  · exact splitProductCover_generator (descentPhase n s) (C s * X) x hx shift
  · refine (splitProductCover_cubic (descentPhase n s) (C s * X) x hx shift).trans ?_
    exact Prod.ext (primeASPhaseShiftForward_generator 3 _ _ _ hshift)
      (primeASPhaseShiftForward_generator 3 _ _ _ hshift)

/-- Over a common closed chart field the cover splits into two identical
pure Gaussian covers. -/
def criticalPureGaussianPullback {n : ℕ} (hn : 1 ≤ n) (s c : L) (b : Lˣ)
    (hs : 1 < v s) (hc : v c = 1)
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * (b : L) ^ 2 = -1)
    (y : L) (hy : y ^ 3 - y = (descentPhase n s).eval c) :
    letI : Algebra L[X] G := ((emb).comp (Polynomial.compRingHom (C c + C (b : L) * X))).toAlgebra
    G ⊗[L[X]] OriginalLocalFourierProductAlgebra n s ≃ₐ[G]
      PrimeASAlgebra 3 (emb (X^2)) × PrimeASAlgebra 3 (emb (X^2)) :=
  letI : Algebra L[X] G := ((emb).comp (Polynomial.compRingHom (C c + C (b : L) * X))).toAlgebra
  let z := Classical.choose (IsAlgClosed.exists_pow_nat_eq (s * c) (by decide : 0 < (2 : ℕ)))
  let hz := Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq (s * c) (by decide : 0 < (2 : ℕ)))
  (criticalPureGaussianPackage v hn s c b hs hc hcrit hquad z hz y hy).equiv

/-- Every original critical label gives a pure Gaussian tensor split after
embedding the common Laurent tower in an algebraically closed valued field.
The inequalities on the embedded centre and pole are valuation-extension
conditions, and the scalar removed is the original scalar. -/
theorem originalCommonCriticalPureGaussianPullback {n : ℕ} (hn : 1 ≤ n)
    (η : (FiniteConstants n)ˣ) (i : FiniteConstants n) (φ : Extension n →+* L)
    (hs : 1 < v (φ (originalClusterS n)))
    (hc : v (φ (originalExactCriticalCenter hn η i : Extension n)) = 1) :
    let s := φ (originalClusterS n)
    let c := φ (originalExactCriticalCenter hn η i : Extension n)
    ∃ b : Lˣ, s ^ (3 * h n + 2) * c ^ (m n - 2) * (b : L)^2 = -1 ∧
      letI : Algebra L[X] G := ((emb).comp (Polynomial.compRingHom (C c + C (b : L) * X))).toAlgebra
      Nonempty (G ⊗[L[X]] OriginalLocalFourierProductAlgebra n s ≃ₐ[G]
        PrimeASAlgebra 3 (emb (X^2)) × PrimeASAlgebra 3 (emb (X^2))) := by
  let s := φ (originalClusterS n)
  let c := φ (originalExactCriticalCenter hn η i : Extension n)
  change ∃ b : Lˣ, s ^ (3 * h n + 2) * c ^ (m n - 2) * (b : L)^2 = -1 ∧ _
  have hs0 : s ≠ 0 := by
    intro hz
    change 1 < v s at hs
    rw [hz, map_zero] at hs
    exact (not_lt_of_ge zero_le_one) hs
  have hc0 : c ≠ 0 := by
    intro hz
    change v c = 1 at hc
    rw [hz, map_zero] at hc
    exact zero_ne_one hc
  let δ := s ^ (3 * h n + 2) * c ^ (m n - 2)
  have hδ : δ ≠ 0 := mul_ne_zero (pow_ne_zero _ hs0) (pow_ne_zero _ hc0)
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (-1 / δ) (by decide : 0 < (2 : ℕ))
  have hquad : δ * b^2 = -1 := by
    rw [hb, mul_div_cancel₀ _ hδ]
  have hb0 : b ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0), mul_zero] at hquad
    exact (neg_ne_zero.mpr one_ne_zero) hquad.symm
  have hcrit : (descentPhase n s).derivative.eval c = 0 := by
    exact derivativePhaseRoot_map (φ.comp (firstField n).subtype) n
      (originalFirstClusterS n) (originalExactCriticalCenter hn η i)
      (originalExactCriticalCenter_isRoot hn η i)
  obtain ⟨_, _, z, hz, _⟩ := originalCriticalPair_exactCenter_gauge hn η i
  have hscalar : (φ z)^3 - φ z = (descentPhase n s).eval c := by
    rw [← map_pow, ← map_sub, hz]
    exact descentPhase_eval_map φ n (originalClusterS n)
      (originalExactCriticalCenter hn η i : Extension n)
  refine ⟨Units.mk0 b hb0, hquad, ⟨?_⟩⟩
  exact criticalPureGaussianPullback v hn s c (Units.mk0 b hb0) hs hc hcrit hquad (φ z) hscalar

end CommonField
end Ree.LaurentTower
