/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalLaurentQuadraticCompletedChartInvolution
import Ree.OriginalLaurentTranslatedScalarPrimitives
import Ree.LaurentCoordinateComparison
import Ree.OriginalLaurentAllExactCenterScalarClasses
import Ree.OriginalWildBorelClassification
import Ladic.QuadraticASProperCoefficientHOneReflection
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Topology.MetricSpace.Contracting

/-! The two lifts of a Ree critical disc in the original double cover. Their
analytic square roots are constructed in the unit Gauss completion. The action
on the two residue cohomologies combines reflection with exchange. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial NNReal
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 300000

private theorem smallSquareRoot {R : Type} [NormedCommRing R] [CompleteSpace R] [CharP R 3]
    (hna : IsNonarchimedean (norm : R → ℝ)) (t : R) (ht : ‖t‖ < 1) :
    ∃ u : R, ‖u - 1‖ < 1 ∧ u ^ 2 = 1 + t := by
  let r : ℝ≥0 := ‖t‖₊
  let B : Set R := {x | ‖x‖ ≤ (r : ℝ)}
  have hB : IsClosed B := isClosed_le continuous_norm continuous_const
  letI : CompleteSpace B := hB.isComplete.completeSpace_coe
  letI : Nonempty B := ⟨⟨0, by simp [B]⟩⟩
  have hr : r < 1 := ht
  let f : B → B := fun x => ⟨(x : R)^2 - t, by
    change ‖(x : R)^2 - t‖ ≤ (r : ℝ)
    have hx : ‖(x : R)‖ ≤ (r : ℝ) := x.property
    have hx1 := hx.trans ht.le
    rw [sub_eq_add_neg]
    apply (hna ((x : R)^2) (-t)).trans
    rw [norm_neg]
    refine max_le ?_ le_rfl
    rw [pow_two]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hx1).trans hx)⟩
  have hf : ContractingWith r f := ⟨hr, LipschitzWith.of_dist_le_mul (fun x y => by
    change dist ((x : R)^2 - t) ((y : R)^2 - t) ≤ (r : ℝ) * dist (x : R) (y : R)
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff : (x : R)^2 - t - ((y : R)^2 - t) = ((x : R) + y) * ((x : R) - y) := by ring
    rw [hdiff]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      ((hna (x : R) (y : R)).trans (max_le x.property y.property)) (norm_nonneg _)))⟩
  let x := hf.fixedPoint f
  have hx : (x : R)^2 - t = x := congrArg Subtype.val hf.fixedPoint_isFixedPt
  have hthree : (3 : R) = 0 := CharP.cast_eq_zero R 3
  refine ⟨1 + (x : R), ?_, ?_⟩
  · simpa only [add_sub_cancel_left] using (show ‖(x : R)‖ ≤ (r : ℝ) from x.property).trans_lt ht
  · linear_combination hx + (x : R) * hthree

/-- Every strictly small perturbation of one has a unit analytic square root. -/
theorem strictSquareRootUnit {R : Type} [NormedCommRing R] [CompleteSpace R] [CharP R 3]
    (hna : IsNonarchimedean (norm : R → ℝ)) (t : R) (ht : ‖t‖ < 1) :
    ∃ u : Rˣ, ‖(u : R) - 1‖ < 1 ∧ (u : R) ^ 2 = 1 + t := by
  obtain ⟨u, hu, hsq⟩ := smallSquareRoot hna t ht
  have hsmall : ‖1 - u‖ < 1 := by rwa [norm_sub_rev]
  have hunit : IsUnit u := by
    have h := (Units.oneSub (1-u) hsmall).isUnit
    change IsUnit (1 - (1-u)) at h
    rwa [sub_sub_self] at h
  exact ⟨hunit.unit, by rw [IsUnit.unit_spec]; exact hu, by rw [IsUnit.unit_spec]; exact hsq⟩

theorem smallSquareRoot_unique {R : Type} [NormedCommRing R] [CharP R 3]
    (hna : IsNonarchimedean (norm : R → ℝ)) {u v : R} (hu : ‖u - 1‖ < 1)
    (hv : ‖v - 1‖ < 1) (heq : u ^ 2 = v ^ 2) : u = v := by
  let x := u - 1
  let y := v - 1
  have hthree : (3 : R) = 0 := CharP.cast_eq_zero R 3
  have hd : (x+y)*(x-y) = x-y := by
    dsimp [x, y]
    linear_combination heq - (u-v)*hthree
  have hxy : ‖x + y‖ < 1 := (hna x y).trans_lt (max_lt hu hv)
  have h := norm_mul_le (x+y) (x-y)
  rw [hd] at h
  have hzero : ‖x-y‖ = 0 := by
    by_contra hn
    have hp := lt_of_le_of_ne (norm_nonneg (x-y)) (Ne.symm hn)
    exact (not_lt_of_ge h) (mul_lt_of_lt_one_left hp hxy)
  have hsub := sub_eq_zero.mp (norm_eq_zero.mp hzero)
  dsimp [x, y] at hsub
  linear_combination hsub

private theorem criticalKummerFactor {L : Type} [Field L]
    (s c b k : L) (hc : c ≠ 0) (hk : k ^ 2 = s * c) :
    C k ^ 2 * (1 + C (b / c) * X) = C s * (C c + C b * X) := by
  have hcb : c * (b / c) = b := by rw [mul_comm, div_mul_cancel₀ _ hc]
  rw [← C_pow, hk, C_mul, mul_assoc]
  apply congrArg (fun f : L[X] => C s * f)
  rw [mul_add, mul_one, ← mul_assoc, ← C_mul, hcb]

private theorem analyticQuadraticPair {L R : Type} [Field L] [NormedCommRing R]
    [CompleteSpace R] [CharP R 3] (hna : IsNonarchimedean (norm : R → ℝ))
    (emb : L[X] →+* R) (τ : R ≃+* R) (hi : Isometry τ)
    (s c b k : L) (hs : s ≠ 0) (hc : c ≠ 0) (hkc : k ^ 2 = s * c)
    (t : R) (he : t = emb (C (b/c) * X)) (ht : ‖t‖ < 1) (hτ : τ t = t)
    (hk : τ (emb (C k)) = -emb (C k)) :
    ∃ u : R, ‖u - 1‖ < 1 ∧ u ^ 2 = 1 + t ∧ τ u = u ∧
      (emb (C k) * u) ^ 2 = emb (C s * (C c + C b * X)) ∧
      τ (emb (C k) * u) = -(emb (C k) * u) ∧ IsUnit (emb (C k) * u) := by
  obtain ⟨u, hu, hu2⟩ := smallSquareRoot hna t ht
  have hnorm (x : R) : ‖τ x‖ = ‖x‖ := by
    simpa only [map_zero, dist_zero_right] using hi.dist_eq x 0
  have hτu : ‖τ u - 1‖ < 1 := by
    rw [← τ.map_one, ← τ.map_sub, hnorm]
    exact hu
  have hpow : (τ u)^2 = u^2 := calc
    _ = τ (u^2) := (map_pow τ u 2).symm
    _ = τ (1 + t) := congrArg τ hu2
    _ = 1 + t := by rw [map_add, map_one, hτ]
    _ = _ := hu2.symm
  have hfixed : τ u = u := smallSquareRoot_unique hna hτu hu hpow
  have hk₀ : k ≠ 0 := by
    intro hz
    rw [hz, zero_pow (by decide : 2 ≠ 0)] at hkc
    exact mul_ne_zero hs hc hkc.symm
  have hun : IsUnit u := by
    have huv : ‖1 - u‖ < 1 := by rwa [norm_sub_rev]
    have hu' := (Units.oneSub (1-u) huv).isUnit
    change IsUnit (1 - (1-u)) at hu'
    rwa [sub_sub_self] at hu'
  have hkn : IsUnit (emb (C k)) :=
    (isUnit_iff_ne_zero.mpr hk₀).map (emb.comp Polynomial.C)
  refine ⟨u, hu, hu2, hfixed, ?_, ?_, hkn.mul hun⟩
  · rw [mul_pow, hu2, ← map_pow emb, he, ← map_one emb, ← map_add, ← map_mul]
    exact congrArg emb (criticalKummerFactor s c b k hc hkc)
  · rw [map_mul, hk, hfixed, neg_mul]

variable {n : ℕ} (hn : 1 ≤ n) (η : (FiniteConstants n)ˣ) (a : FiniteConstants n)

local notation "G" => originalQuadraticUnitGaussRing hn η a
local notation "emb" => originalQuadraticUnitGaussEmbedding hn η a
local notation "σ" => originalQuadraticCompletedChartInvolution hn η a
local notation "s" => originalQuadraticChartS hn η a
local notation "c" => originalQuadraticChartCenter hn η a
local notation "b" => originalQuadraticChartScale hn η a
local notation "k" => originalQuadraticChartKummerRoot hn η a

private theorem criticalCenter_value :
    originalQuadraticChartValuation hn η a c = 1 :=
  originalQuadraticChart_center_value hn η a

private theorem criticalScale_value_lt :
    originalQuadraticChartValuation hn η a b < 1 := by
  let v := originalQuadraticChartValuation hn η a
  have hs : 1 < v s := originalQuadraticChart_pole_value_gt_one hn η a
  have hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2) :=
    originalQuadraticChartScale_squared_value hn η a
  have hp : 1 < v s ^ (3 * h n + 2) := one_lt_pow₀ hs (by omega)
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (by decide : 2 ≠ 0)).mp
  rw [hb, one_pow, one_div]
  exact inv_lt_one_of_one_lt₀ hp

/-- The perturbation in (s(c+bZ)=sc(1+(b/c)Z)). -/
def originalCriticalKummerPerturbation : G := emb (C (b / c) * X)

theorem originalCriticalKummerPerturbation_strict :
    ‖originalCriticalKummerPerturbation hn η a‖ < 1 := by
  have hbc : originalQuadraticChartValuation hn η a (b/c) < 1 := by
    rw [map_div₀, criticalCenter_value hn η a, div_one]
    exact criticalScale_value_lt hn η a
  apply polynomialUnitGaussEmbedding_strict
  intro i
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X]
  split_ifs
  · rw [mul_one]
    exact (originalQuadraticChartRealValuation_strict hn η a _).mpr hbc
  · rw [mul_zero, map_zero]
    exact zero_lt_one

theorem originalCriticalKummerPerturbation_fixed :
    σ (originalCriticalKummerPerturbation hn η a) = originalCriticalKummerPerturbation hn η a := by
  let τ := originalQuadraticChartInvolution hn η a
  change unitGaussCoupledCompletionEquiv _ τ.toRingEquiv _
    (polynomialUnitGaussEmbedding _ (C (b/c) * X)) =
      polynomialUnitGaussEmbedding _ (C (b/c) * X)
  rw [unitGaussCoupledCompletion_embedding, unitGaussCoupledPolynomial_apply]
  congr 1
  have hc : τ c = c := τ.commutes (originalExactCriticalCenter hn η a)
  have hb : τ b = -b := originalQuadraticChartInvolution_scale hn η a
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, mul_comp, C_comp,
    X_comp, map_div₀]
  change C (τ b / τ c) * -X = C (b / c) * X
  rw [hc, hb, neg_div, map_neg, neg_mul_neg]

/-- On the disc the quadratic equation has the normalized roots (pm k
u(Z)), where (k^2=sc) and (uequiv1). The quadratic automorphism fixes
(u) and exchanges the two roots. -/
theorem originalCriticalPair_analytic_lifts :
    ∃ u : G, ‖u - 1‖ < 1 ∧ u ^ 2 = 1 + originalCriticalKummerPerturbation hn η a ∧
      σ u = u ∧
      (emb (C k) * u) ^ 2 = emb (C s * (C c + C b * X)) ∧
      σ (emb (C k) * u) = -(emb (C k) * u) ∧ IsUnit (emb (C k) * u) := by
  let v := originalQuadraticChartRealValuation hn η a
  let τ : G ≃+* G := σ
  have hi : Isometry τ := originalQuadraticCompletedChartInvolution_isometry hn η a
  have ht : τ (originalCriticalKummerPerturbation hn η a) =
      originalCriticalKummerPerturbation hn η a := originalCriticalKummerPerturbation_fixed hn η a
  have hkc : k^2 = s*c := originalQuadraticChartKummerRoot_square hn η a
  have hc : c ≠ 0 := by
    intro hz
    have hval := criticalCenter_value hn η a
    rw [hz, map_zero] at hval
    exact zero_ne_one hval
  have hs : s ≠ 0 :=
    (_root_.map_ne_zero (algebraMap (firstField n) (originalQuadraticChartField hn η a))).mpr
      (originalFirstClusterS_ne_zero n)
  have hk : τ (emb (C k)) = -emb (C k) := by
    change unitGaussCoupledCompletionEquiv _ _ _ (polynomialUnitGaussEmbedding _ (C k)) =
      -polynomialUnitGaussEmbedding _ (C k)
    rw [unitGaussCoupledCompletion_embedding, unitGaussCoupledPolynomial_apply,
      Polynomial.map_C, C_comp]
    change emb (C (originalQuadraticChartInvolution hn η a k)) = -emb (C k)
    exact (congrArg (fun x => emb (C x))
      (originalQuadraticChartInvolution_KummerRoot hn η a)).trans
      ((congrArg emb (map_neg Polynomial.C k)).trans (map_neg emb (C k)))
  exact analyticQuadraticPair (unitGaussCompletion_norm_nonarchimedean v) emb τ hi s c b k hs hc
    hkc (originalCriticalKummerPerturbation hn η a) rfl
    (originalCriticalKummerPerturbation_strict hn η a) ht hk

end Ree.LaurentTower

namespace Ree.LaurentTower
open Ladic Ladic.GaussianProper AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
set_option quotPrecheck false

variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
variable (ℓ : ℕ) [Fact ℓ.Prime]

local notation "H" => ℚ_[ℓ] ⊗[ℤ_[ℓ]] (curve (K := K)).EllAdicCohomology ℓ 1
local notation "R" =>
  (ellAdicCohomologyPullbackLinearMap (reflection (K := K)) ℓ 1).baseChange ℚ_[ℓ]

/-- The quadratic deck map exchanges the two sheets while the coefficient
involution exchanges the sheets and reflects each Gaussian residue curve.
On the anti-invariants for the deck map, reflection and exchange cancel. -/
theorem criticalPair_gaussianCohomology_descent (hunit : IsUnit (ℓ : K))
    (x y : H) (hdeck : (y, x) = -(x, y)) :
    (R y, R x) = (x, y) := by
  have hy : y = -x := congrArg Prod.fst hdeck
  have hx : x = -y := congrArg Prod.snd hdeck
  exact Prod.ext ((rationalCoefficientHOne_reflection_neg ℓ hunit y).trans hx.symm)
    ((rationalCoefficientHOne_reflection_neg ℓ hunit x).trans hy.symm)

end Ree.LaurentTower

namespace Ree.LaurentTower
open Ladic CoordinateChange

/-- The wild automorphism fixing the critical centre adds the translated
character scalar to the Artin–Schreier gauge in the original Laurent tower. -/
theorem originalCriticalPair_scalar_translation (n : ℕ)
    (lam a B C : FiniteConstants n) :
    wildAutomorphism n 0 B C (originalLaurentTranslatedScalarPrimitive n lam a) =
      originalLaurentTranslatedScalarPrimitive n lam a +
        nativeFrobeniusTraceScalar (2 * n + 1)
          (constantEmbedding n (lam * (C + 2 * a ^ h n * B))) := by
  let τ := wildAutomorphism n 0 B C
  let i := constantEmbedding n
  have hw := wildAutomorphism_coordinates n 0 B C
  have hR : τ (coordinates n).R = (coordinates n).R := by
    simpa [τ, CoordinateChange.map, CoordinateChange.wild] using congrArg Coordinates.R hw
  have hU : τ (coordinates n).U = (coordinates n).U + i B := by
    simpa [τ, CoordinateChange.map, CoordinateChange.wild, (h_pos n).ne'] using
      congrArg Coordinates.U hw
  have hV : τ (coordinates n).V = (coordinates n).V + i C := by
    have hn : 2 * h n ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (by decide) (h_pos n))
    simpa [τ, CoordinateChange.map, CoordinateChange.wild, (h_pos n).ne', hn] using
      congrArg Coordinates.V hw
  have hc (x : FiniteConstants n) : τ (i x) = i x :=
    automorphism_constantEmbedding n τ x
  have htrans : τ (originalLaurentTranslatedV n a) =
      originalLaurentTranslatedV n a + i (C + 2 * a ^ h n * B) := by
    unfold originalLaurentTranslatedV
    change τ ((coordinates n).V + 2 * i a ^ h n * (coordinates n).U +
        i a ^ (2 * h n) * (coordinates n).R) =
      (coordinates n).V + 2 * i a ^ h n * (coordinates n).U +
        i a ^ (2 * h n) * (coordinates n).R + i (C + 2 * a ^ h n * B)
    simp only [map_add, map_mul, map_ofNat, map_pow, hR, hU, hV, hc]
    ring
  unfold originalLaurentTranslatedScalarPrimitive
  change τ.toRingEquiv.toRingHom (nativeFrobeniusTraceScalar _ (i lam * originalLaurentTranslatedV n a)) = _
  rw [nativeFrobeniusTraceScalar_map _ τ.toRingEquiv.toRingHom, map_mul]
  change nativeFrobeniusTraceScalar _ (τ (i lam) * τ (originalLaurentTranslatedV n a)) = _
  rw [hc, htrans, mul_add,
    nativeFrobeniusTraceScalar_add, ← map_mul]

/-- Every translated exact critical centre has a full scalar root in the
same original Laurent tower. The stabilizer action on this very root is
the nontrivial central-character expression with the translated coefficient. -/
theorem originalCriticalPair_exactCenter_gauge {n : ℕ} (hn : 1 ≤ n)
    (η : (FiniteConstants n)ˣ) (a : FiniteConstants n) :
    ∃ lam : FiniteConstants n, lam ≠ 0 ∧ ∃ z : Extension n,
      z ^ 3 - z = (descentPhase n (originalClusterS n)).eval
        (originalExactCriticalCenter hn η a : Extension n) ∧
      ∀ B C : FiniteConstants n,
        wildAutomorphism n 0 B C z = z +
          nativeFrobeniusTraceScalar (2 * n + 1)
            (constantEmbedding n (lam * (C + 2 * a ^ h n * B))) := by
  obtain ⟨lam, hlam⟩ := originalClusterLambda_finiteField n η
  have hlam_ne : lam ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hlam
    exact originalClusterLambda_ne_zero n η hlam.symm
  obtain ⟨w, hw⟩ := originalExactCriticalCenter_scalarClassASRoot hn η a
  let t := originalLaurentTranslatedScalarPrimitive n lam a
  refine ⟨lam, hlam_ne, (w : Extension n) + t, ?_, ?_⟩
  · have hp := descentPhase_eval_map (firstField n).subtype n
      (originalFirstClusterS n) (originalExactCriticalCenter hn η a)
    change (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
      (originalExactCriticalCenter hn η a)) =
      (descentPhase n (originalClusterS n)).eval
        (originalExactCriticalCenter hn η a : Extension n) at hp
    have hw' := congrArg (firstField n).subtype hw
    change (w : Extension n) ^ 3 - (w : Extension n) =
      (firstField n).subtype ((descentPhase n (originalFirstClusterS n)).eval
        (originalExactCriticalCenter hn η a)) -
        originalClusterLambda n η * ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n at hw'
    rw [hp, ← hlam] at hw'
    have ht := originalLaurentTranslatedScalarPrimitive_equation n lam a
    change t ^ 3 - t =
      constantEmbedding n lam * ((coordinates n).R + constantEmbedding n a) ^ (2 * h n) * pole n at ht
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [add_pow_char]
    linear_combination hw' + ht
  · intro B C
    let τ := wildAutomorphism n 0 B C
    have hR : τ (coordinates n).R = (coordinates n).R := by
      simpa [τ, CoordinateChange.map, CoordinateChange.wild] using
        congrArg Coordinates.R (wildAutomorphism_coordinates n 0 B C)
    have hfirst (x : Extension n) (hx : x ∈ firstField n) : τ x = x := by
      change x ∈ IntermediateField.adjoin (Base n) {(coordinates n).R} at hx
      refine IntermediateField.adjoin_induction (p := fun y _ => τ y = y) _ ?_ ?_ ?_ ?_ ?_ hx
      · intro y hy
        rwa [Set.mem_singleton_iff.mp hy]
      · exact τ.commutes
      · intro x y _ _ hx hy
        rw [map_add, hx, hy]
      · intro x _ hx
        rw [map_inv₀, hx]
      · intro x y _ _ hx hy
        rw [map_mul, hx, hy]
    change τ ((w : Extension n) + t) = _
    rw [map_add, hfirst _ w.property]
    change (w : Extension n) + wildAutomorphism n 0 B C
      (originalLaurentTranslatedScalarPrimitive n lam a) = _
    rw [originalCriticalPair_scalar_translation, add_assoc]

end Ree.LaurentTower

namespace Ree
open Representation ThreeGroup Module

/-- The critical representation is determined by its chart count and a
single nontrivial central action. Together with the quadratic origin line it
recovers the restriction of the Gross representation to its Borel. -/
theorem criticalPair_quadraticLine_matches_Gross {n : ℕ} (hn : 1 ≤ n)
    {E V T : Type} [Field E] [CharZero E] [IsAlgClosed E] [Fintype (ReeField n)]
    [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    [AddCommGroup T] [Module E T] [FiniteDimensional E T]
    (critical : Representation E (BorelGroup n) V)
    (hcritical : finrank E V = q n * (q n - 1))
    (hcentral : ∃ c v, critical (borelWild n (central c)) v ≠ v)
    (gross : Representation E (ReeMatrixGroup n) T) (hgross : Function.Injective gross)
    (hdim : finrank E T = D n) :
    Nonempty (((borelQuadraticLine (E := E) n).prod critical).Equiv
      (gross.comp (matrixGroupBorel n))) := by
  let ψ := coefficientAddChar n E
  have hψ : ψ.IsPrimitive := coefficientAddChar_isPrimitive n E
  obtain ⟨f, hf⟩ := borel_exists_surjective_intertwiner n ψ hψ critical hcentral
  have he : finrank E V = finrank E ((ReeField n)ˣ × ReeField n → E) :=
    hcritical.trans (borelRepresentation_finrank n).symm
  have hf' : Function.Injective f :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he (f := f.toLinearMap)).mpr hf
  obtain ⟨e⟩ := originalFaithfulDegreeDRee_borelRestriction n hn gross hgross hdim
  exact ⟨(Ladic.representationProdEquiv (Representation.Equiv.refl _)
    (f.ofBijective ⟨hf', hf⟩)).trans e⟩

end Ree
