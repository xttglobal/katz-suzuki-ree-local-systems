/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeQuadraticCurveAction
public import Ladic.QuadraticKummerAlgebra

@[expose] public noncomputable section

/-! # The finite quadratic map to the descended cubic curve

For s ≠ 0, the concrete affine curve
  Y³-Y = (descentPhase n s)(X²/s)
is the quadratic algebra X²=sW over the descended cubic curve
  Y³-Y = (descentPhase n s)(W).
Both directions of this presentation are constructed from their defining
equations. The resulting map of affine schemes is finite, with a free
rank-two coordinate algebra. Its image is exactly the ring of functions
fixed by the involution in ReeQuadraticCurveAction.

This is the standard quadratic-cover step of the paper, §1, applied to
Katz's phase (Katz 2019, §3).
-/

namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [CharP K 3]

abbrev LocalQuotientCurveAlgebra (n : ℕ) (s : K) :=
  PrimeASAlgebra 3 (descentPhase n s)

def localQuotientCurveX (n : ℕ) (s : K) : LocalQuotientCurveAlgebra n s :=
  algebraMap K[X] _ X

def localQuotientCurveY (n : ℕ) (s : K) : LocalQuotientCurveAlgebra n s :=
  primeASGenerator 3 (descentPhase n s)

theorem localQuotientCurve_hom_ext (n : ℕ) (s : K)
    {B : Type*} [CommRing B] [Algebra K B]
    {f g : LocalQuotientCurveAlgebra n s →ₐ[K] B}
    (hX : f (localQuotientCurveX n s) = g (localQuotientCurveX n s))
    (hY : f (localQuotientCurveY n s) = g (localQuotientCurveY n s)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hX
  · exact hY

theorem aeval_quadraticLocalCurveX (n : ℕ) (s : K) (f : K[X]) :
    aeval (quadraticLocalCurveX n s) f =
      algebraMap K[X] (QuadraticLocalCurveAlgebra n s) f := by
  have he : aeval (quadraticLocalCurveX n s) =
      AdjoinRoot.ofAlgHom K (primeASPolynomial 3 (quadraticLocalCubicPhase n s)) :=
    Polynomial.algHom_ext (by simp [quadraticLocalCurveX])
  exact AlgHom.congr_fun he f

theorem aeval_localQuotientCurveX (n : ℕ) (s : K) (f : K[X]) :
    aeval (localQuotientCurveX n s) f =
      algebraMap K[X] (LocalQuotientCurveAlgebra n s) f := by
  have he : aeval (localQuotientCurveX n s) =
      AdjoinRoot.ofAlgHom K (primeASPolynomial 3 (descentPhase n s)) :=
    Polynomial.algHom_ext (by simp [localQuotientCurveX])
  exact AlgHom.congr_fun he f

theorem quotientPhase_evaluation (n : ℕ) (s : K) :
    aeval (algebraMap K (QuadraticLocalCurveAlgebra n s) s⁻¹ *
        quadraticLocalCurveX n s ^ 2) (descentPhase n s) =
      algebraMap K[X] _ (quadraticLocalCubicPhase n s) := by
  calc
    _ = aeval (quadraticLocalCurveX n s)
        ((descentPhase n s).comp (C s⁻¹ * X^2)) := by
      rw [aeval_comp]
      simp
    _ = _ := by rw [descentPhase_quadratic, aeval_quadraticLocalCurveX]

/-- The quotient-coordinate map W ↦ X²/s, Y ↦ Y. -/
def quadraticCurveQuotientHom (n : ℕ) (s : K) :
    LocalQuotientCurveAlgebra n s →ₐ[K] QuadraticLocalCurveAlgebra n s :=
  AdjoinRoot.liftAlgHom (primeASPolynomial 3 (descentPhase n s))
    (aeval (algebraMap K _ s⁻¹ * quadraticLocalCurveX n s^2))
    (quadraticLocalCurveY n s) (by
      rw [primeASPolynomial_eval₂]
      change quadraticLocalCurveY n s ^ 3 - quadraticLocalCurveY n s -
        aeval (algebraMap K _ s⁻¹ * quadraticLocalCurveX n s ^ 2) (descentPhase n s) = 0
      rw [quotientPhase_evaluation]
      exact sub_eq_zero.mpr (primeASGenerator_equation 3 (quadraticLocalCubicPhase n s)))

@[simp] theorem quadraticCurveQuotientHom_X (n : ℕ) (s : K) :
    quadraticCurveQuotientHom n s (localQuotientCurveX n s) =
      algebraMap K _ s⁻¹ * quadraticLocalCurveX n s^2 := by
  simp only [quadraticCurveQuotientHom, localQuotientCurveX,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

@[simp] theorem quadraticCurveQuotientHom_Y (n : ℕ) (s : K) :
    quadraticCurveQuotientHom n s (localQuotientCurveY n s) =
      quadraticLocalCurveY n s := by
  simp only [quadraticCurveQuotientHom, localQuotientCurveY, primeASGenerator,
    AdjoinRoot.liftAlgHom_root]

def quadraticCurveQuotientParameter (n : ℕ) (s : K) : LocalQuotientCurveAlgebra n s :=
  algebraMap K _ s * localQuotientCurveX n s

abbrev QuadraticCurvePresentation (n : ℕ) (s : K) :=
  QuadraticKummerAlgebra (quadraticCurveQuotientParameter n s)

def quadraticCurvePresentationRoot (n : ℕ) (s : K) : QuadraticCurvePresentation n s :=
  quadraticKummerGenerator (quadraticCurveQuotientParameter n s)

theorem quotientHom_parameter (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticCurveQuotientHom n s (quadraticCurveQuotientParameter n s) =
      quadraticLocalCurveX n s^2 := by
  rw [quadraticCurveQuotientParameter, map_mul, AlgHom.commutes,
    quadraticCurveQuotientHom_X, ← mul_assoc, ← map_mul,
    mul_inv_cancel₀ hs, map_one, one_mul]

def quadraticCurvePresentationForward (n : ℕ) (s : K) (hs : s ≠ 0) :
    QuadraticCurvePresentation n s →ₐ[K] QuadraticLocalCurveAlgebra n s :=
  AdjoinRoot.liftAlgHom (quadraticKummerPolynomial (quadraticCurveQuotientParameter n s))
    (quadraticCurveQuotientHom n s) (quadraticLocalCurveX n s) (by
      rw [quadraticKummerPolynomial_eval₂]
      change quadraticLocalCurveX n s ^ 2 -
        quadraticCurveQuotientHom n s (quadraticCurveQuotientParameter n s) = 0
      rw [quotientHom_parameter n s hs, sub_self])

@[simp] theorem quadraticCurvePresentationForward_base
    (n : ℕ) (s : K) (hs : s ≠ 0) (b : LocalQuotientCurveAlgebra n s) :
    quadraticCurvePresentationForward n s hs (algebraMap _ (QuadraticCurvePresentation n s) b) =
      quadraticCurveQuotientHom n s b := by
  simp only [quadraticCurvePresentationForward, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.liftAlgHom_of]

@[simp] theorem quadraticCurvePresentationForward_root (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticCurvePresentationForward n s hs (quadraticCurvePresentationRoot n s) =
      quadraticLocalCurveX n s := by
  simp only [quadraticCurvePresentationForward, quadraticCurvePresentationRoot,
    quadraticKummerGenerator, AdjoinRoot.liftAlgHom_root]

/-- The quadratic defining relation recovers W, since s is invertible. -/
theorem quadraticCurvePresentation_inner (n : ℕ) (s : K) (hs : s ≠ 0) :
    algebraMap K (QuadraticCurvePresentation n s) s⁻¹ *
        quadraticCurvePresentationRoot n s ^ 2 =
      algebraMap (LocalQuotientCurveAlgebra n s) _ (localQuotientCurveX n s) := by
  rw [quadraticCurvePresentationRoot, quadraticKummerGenerator_equation]
  change algebraMap K (QuadraticCurvePresentation n s) s⁻¹ *
    algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s)
      (algebraMap K (LocalQuotientCurveAlgebra n s) s * localQuotientCurveX n s) = _
  rw [map_mul,
    ← IsScalarTower.algebraMap_apply, ← mul_assoc, ← map_mul,
    inv_mul_cancel₀ hs, map_one, one_mul]

theorem presentationPhase_evaluation (n : ℕ) (s : K) (hs : s ≠ 0) :
    aeval (quadraticCurvePresentationRoot n s) (quadraticLocalCubicPhase n s) =
      algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s)
        (algebraMap K[X] _ (descentPhase n s)) := by
  rw [← descentPhase_quadratic n s, aeval_comp]
  simp only [map_mul, map_pow, aeval_C, aeval_X]
  rw [quadraticCurvePresentation_inner n s hs]
  change aeval ((Algebra.algHom K (LocalQuotientCurveAlgebra n s)
    (QuadraticCurvePresentation n s)) (localQuotientCurveX n s)) (descentPhase n s) = _
  simp only [aeval_algHom_apply, aeval_localQuotientCurveX, Algebra.algHom_apply]
  rfl

def quadraticCurvePresentationBackward (n : ℕ) (s : K) (hs : s ≠ 0) :
    QuadraticLocalCurveAlgebra n s →ₐ[K] QuadraticCurvePresentation n s :=
  AdjoinRoot.liftAlgHom (primeASPolynomial 3 (quadraticLocalCubicPhase n s))
    (aeval (quadraticCurvePresentationRoot n s))
    (algebraMap (LocalQuotientCurveAlgebra n s) _ (localQuotientCurveY n s)) (by
      rw [primeASPolynomial_eval₂]
      change (algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s)
        (localQuotientCurveY n s)) ^ 3 -
        algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s)
          (localQuotientCurveY n s) -
        aeval (quadraticCurvePresentationRoot n s) (quadraticLocalCubicPhase n s) = 0
      rw [← map_pow, ← map_sub,
        localQuotientCurveY, primeASGenerator_equation, presentationPhase_evaluation n s hs,
        sub_self])

@[simp] theorem quadraticCurvePresentationBackward_X (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticCurvePresentationBackward n s hs (quadraticLocalCurveX n s) =
      quadraticCurvePresentationRoot n s := by
  simp only [quadraticCurvePresentationBackward, quadraticLocalCurveX,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, aeval_X]

@[simp] theorem quadraticCurvePresentationBackward_Y (n : ℕ) (s : K) (hs : s ≠ 0) :
    quadraticCurvePresentationBackward n s hs (quadraticLocalCurveY n s) =
      algebraMap (LocalQuotientCurveAlgebra n s) _ (localQuotientCurveY n s) := by
  simp only [quadraticCurvePresentationBackward, quadraticLocalCurveY, primeASGenerator,
    AdjoinRoot.liftAlgHom_root]

theorem quadraticCurvePresentationBackward_quotientHom
    (n : ℕ) (s : K) (hs : s ≠ 0) :
    (quadraticCurvePresentationBackward n s hs).comp (quadraticCurveQuotientHom n s) =
      Algebra.algHom K (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s) := by
  apply localQuotientCurve_hom_ext n s
  · simp only [AlgHom.comp_apply, quadraticCurveQuotientHom_X, map_mul, map_pow,
      AlgHom.commutes, quadraticCurvePresentationBackward_X]
    exact quadraticCurvePresentation_inner n s hs
  · simp

/-- An explicit isomorphism with the quadratic algebra over the descended
cubic curve; this is the degree-two geometric presentation. -/
def quadraticCurvePresentationEquiv (n : ℕ) (s : K) (hs : s ≠ 0) :
    QuadraticCurvePresentation n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s :=
  AlgEquiv.ofAlgHom (quadraticCurvePresentationForward n s hs)
    (quadraticCurvePresentationBackward n s hs)
    (by
      apply quadraticLocalCurve_hom_ext n s
      · change quadraticCurvePresentationForward n s hs
          (quadraticCurvePresentationBackward n s hs (quadraticLocalCurveX n s)) = _
        rw [quadraticCurvePresentationBackward_X, quadraticCurvePresentationForward_root]
        rfl
      · change quadraticCurvePresentationForward n s hs
          (quadraticCurvePresentationBackward n s hs (quadraticLocalCurveY n s)) = _
        rw [quadraticCurvePresentationBackward_Y, quadraticCurvePresentationForward_base,
          quadraticCurveQuotientHom_Y]
        rfl)
    (by
      apply AdjoinRoot.algHom_ext'
      · apply AlgHom.ext
        intro b
        change quadraticCurvePresentationBackward n s hs
          (quadraticCurvePresentationForward n s hs
            (algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticCurvePresentation n s) b)) = _
        rw [quadraticCurvePresentationForward_base]
        exact AlgHom.congr_fun (quadraticCurvePresentationBackward_quotientHom n s hs) b
      · simp only [AlgHom.comp_apply, AlgHom.id_apply]
        change quadraticCurvePresentationBackward n s hs
          (quadraticCurvePresentationForward n s hs (quadraticCurvePresentationRoot n s)) = _
        rw [quadraticCurvePresentationForward_root, quadraticCurvePresentationBackward_X]
        rfl)

abbrev quadraticCurveQuotientAlgebra (n : ℕ) (s : K) :
    Algebra (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) :=
  (quadraticCurveQuotientHom n s).toRingHom.toAlgebra

def quadraticCurvePresentationEquivOverQuotient (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := quadraticCurveQuotientAlgebra n s
    QuadraticCurvePresentation n s ≃ₐ[LocalQuotientCurveAlgebra n s]
      QuadraticLocalCurveAlgebra n s := by
  letI := quadraticCurveQuotientAlgebra n s
  exact AlgEquiv.ofRingEquiv (f := (quadraticCurvePresentationEquiv n s hs).toRingEquiv)
    (fun b => quadraticCurvePresentationForward_base n s hs b)

/-- The quotient-coordinate homomorphism makes the original curve
algebra finite free of rank two, proved from the explicit presentation. -/
theorem quadraticCurveQuotient_finite_free_rank (n : ℕ) (s : K) (hs : s ≠ 0) :
    letI := quadraticCurveQuotientAlgebra n s
    Module.Free (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) ∧
      Module.Finite (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) ∧
      Module.finrank (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s) = 2 := by
  letI := quadraticCurveQuotientAlgebra n s
  let e := (quadraticCurvePresentationEquivOverQuotient n s hs).toLinearEquiv
  refine ⟨Module.Free.of_equiv e, Module.Finite.of_surjective e.toLinearMap e.surjective, ?_⟩
  rw [← e.finrank_eq]
  exact quadraticKummerAlgebra_finrank (quadraticCurveQuotientParameter n s)

theorem quadraticCurveQuotientHom_injective (n : ℕ) (s : K) (hs : s ≠ 0) :
    Function.Injective (quadraticCurveQuotientHom n s) := by
  intro x y hxy
  apply quadraticKummerAlgebra_base_injective (quadraticCurveQuotientParameter n s)
  have hh := congrArg (quadraticCurvePresentationBackward n s hs) hxy
  simp only [← AlgHom.comp_apply, quadraticCurvePresentationBackward_quotientHom] at hh
  exact hh

theorem quadraticCurveQuotientHom_fixed (n : ℕ) (s : K) :
    (quadraticLocalCurveReflection n s).toAlgHom.comp (quadraticCurveQuotientHom n s) =
      quadraticCurveQuotientHom n s := by
  apply localQuotientCurve_hom_ext n s <;> simp

/-- Every function in the quadratic presentation is a+bX; this is proved
by polynomial induction and X²=sW. -/
theorem quadraticCurvePresentation_decomposition (n : ℕ) (s : K)
    (z : QuadraticCurvePresentation n s) :
    ∃ a b : LocalQuotientCurveAlgebra n s,
      z = algebraMap _ (QuadraticCurvePresentation n s) a +
        algebraMap _ (QuadraticCurvePresentation n s) b * quadraticCurvePresentationRoot n s := by
  induction z using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a =>
        exact ⟨a, 0, by simp [AdjoinRoot.algebraMap_eq]⟩
    | add p q hp hq =>
        obtain ⟨a, b, hab⟩ := hp
        obtain ⟨c, d, hcd⟩ := hq
        refine ⟨a+c, b+d, ?_⟩
        rw [map_add, hab, hcd, map_add, map_add]
        ring
    | monomial m c ih =>
        obtain ⟨a, b, hab⟩ := ih
        refine ⟨b * quadraticCurveQuotientParameter n s, a, ?_⟩
        rw [pow_succ, ← mul_assoc, map_mul, hab, AdjoinRoot.mk_X]
        change (algebraMap _ (QuadraticCurvePresentation n s) a +
            algebraMap _ (QuadraticCurvePresentation n s) b * quadraticCurvePresentationRoot n s) *
              quadraticCurvePresentationRoot n s = _
        rw [map_mul]
        have hr : quadraticCurvePresentationRoot n s ^ 2 =
            algebraMap _ (QuadraticCurvePresentation n s) (quadraticCurveQuotientParameter n s) :=
          quadraticKummerGenerator_equation _
        calc
          _ = algebraMap _ (QuadraticCurvePresentation n s) b *
                quadraticCurvePresentationRoot n s ^ 2 +
              algebraMap _ (QuadraticCurvePresentation n s) a *
                quadraticCurvePresentationRoot n s := by ring
          _ = _ := by rw [hr]

theorem quadraticLocalCurve_quotient_decomposition (n : ℕ) (s : K) (hs : s ≠ 0)
    (z : QuadraticLocalCurveAlgebra n s) :
    ∃ a b : LocalQuotientCurveAlgebra n s,
      z = quadraticCurveQuotientHom n s a +
        quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s := by
  obtain ⟨a, b, hab⟩ := quadraticCurvePresentation_decomposition n s
    ((quadraticCurvePresentationEquiv n s hs).symm z)
  refine ⟨a, b, ?_⟩
  have hh := congrArg (quadraticCurvePresentationForward n s hs) hab
  have hinv : quadraticCurvePresentationForward n s hs
      ((quadraticCurvePresentationEquiv n s hs).symm z) = z :=
    (quadraticCurvePresentationEquiv n s hs).apply_symm_apply z
  simpa only [hinv, map_add, map_mul, quadraticCurvePresentationForward_base,
    quadraticCurvePresentationForward_root] using hh

/-- The embedded descended cubic curve is exactly the invariant ring of
the involution, as an equality on all coordinate-ring elements. -/
theorem quadraticCurveQuotient_fixed_iff (n : ℕ) (s : K) (hs : s ≠ 0)
    (z : QuadraticLocalCurveAlgebra n s) :
    quadraticLocalCurveReflection n s z = z ↔
      ∃ a : LocalQuotientCurveAlgebra n s, quadraticCurveQuotientHom n s a = z := by
  have hfixed (a : LocalQuotientCurveAlgebra n s) :
      quadraticLocalCurveReflection n s (quadraticCurveQuotientHom n s a) =
        quadraticCurveQuotientHom n s a :=
    AlgHom.congr_fun (quadraticCurveQuotientHom_fixed n s) a
  constructor
  · intro hz
    obtain ⟨a, b, hab⟩ := quadraticLocalCurve_quotient_decomposition n s hs z
    have he := hz
    rw [hab, map_add, map_mul, hfixed, hfixed, quadraticLocalCurveReflection_X,
      mul_neg] at he
    have hneg : -(quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s) =
        quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s :=
      add_left_cancel he
    have hthree : (3 : QuadraticLocalCurveAlgebra n s) = 0 :=
      CharP.cast_eq_zero _ 3
    have hzero : quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s = 0 := by
      calc
        _ = (3 : QuadraticLocalCurveAlgebra n s) *
              (quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s) +
            (-(quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s) -
              quadraticCurveQuotientHom n s b * quadraticLocalCurveX n s) := by ring
        _ = 0 := by rw [hthree, zero_mul, hneg, sub_self, add_zero]
    exact ⟨a, by simpa only [hzero, add_zero] using hab.symm⟩
  · rintro ⟨a, rfl⟩
    exact hfixed a

abbrev localQuotientCurve (n : ℕ) (s : K) : Scheme :=
  Spec (.of (LocalQuotientCurveAlgebra n s))

def quadraticCurveQuotientMorphism (n : ℕ) (s : K) :
    quadraticLocalCurve n s ⟶ localQuotientCurve n s :=
  Spec.map (CommRingCat.ofHom (quadraticCurveQuotientHom n s).toRingHom)

theorem quadraticCurveQuotientMorphism_finite (n : ℕ) (s : K) (hs : s ≠ 0) :
    IsFinite (quadraticCurveQuotientMorphism n s) := by
  letI := quadraticCurveQuotientAlgebra n s
  letI := (quadraticCurveQuotient_finite_free_rank n s hs).2.1
  rw [quadraticCurveQuotientMorphism, IsFinite.SpecMap_iff]
  change (algebraMap (LocalQuotientCurveAlgebra n s) (QuadraticLocalCurveAlgebra n s)).Finite
  exact RingHom.finite_algebraMap.mpr inferInstance

end Ree
