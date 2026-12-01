/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeQuadraticCurveIntegral
public import Ladic.PrimeASTranslation
public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.Algebra.Ring.Int.Units

@[expose] public section

/-! # The cubic and quadratic actions on the local affine curve

The equation of the paper, §1 (the Ree mark and the nearby cycles) has
the commuting automorphisms (X,Y) ↦ (X,Y+c) and (X,Y) ↦ (-X,Y). We
construct their product action on its coordinate algebra, without an
assumed geometric group action. For every K-algebra B, a B-valued point
is fixed by the involution exactly when its X coordinate vanishes. Thus
the involution acts trivially on the entire zero fiber, including points
with values in nonreduced algebras.

These are standard Artin–Schreier and quadratic-cover automorphisms. The
polynomial is the explicit quadratic pullback of Katz's section 3 phase,
as proved in ReeFourierDescent. The action and fixed-fiber calculation do
not identify a compactly supported character summand, its dimension, or
nearby cycles.
-/

namespace Ree
open Polynomial Ladic CategoryTheory AlgebraicGeometry

variable {K : Type} [Field K] [CharP K 3]

theorem quadraticLocalCubicPhase_even (n : ℕ) (s : K) :
    (quadraticLocalCubicPhase n s).comp (-X) = quadraticLocalCubicPhase n s := by
  calc
    _ = ((descentPhase n s).comp (C s⁻¹ * X ^ 2)).comp (-X) :=
      congrArg (fun f : K[X] => f.comp (-X)) (descentPhase_quadratic n s).symm
    _ = (descentPhase n s).comp (C s⁻¹ * X ^ 2) := by
      rw [comp_assoc]
      congr 1
      simp
    _ = _ := descentPhase_quadratic n s

theorem polynomialReflection_apply (f : K[X]) :
    Polynomial.algEquivAevalNegX f = f.comp (-X) := rfl

theorem quadraticLocalCubicPolynomial_reflection (n : ℕ) (s : K) :
    (primeASPolynomial 3 (quadraticLocalCubicPhase n s)).map
      (Polynomial.algEquivAevalNegX : K[X] ≃ₐ[K] K[X]) =
        primeASPolynomial 3 (quadraticLocalCubicPhase n s) := by
  simp only [primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C]
  change X^3 - X - C ((quadraticLocalCubicPhase n s).comp (-X)) = _
  rw [quadraticLocalCubicPhase_even]

noncomputable def quadraticLocalCurveX (n : ℕ) (s : K) :
    QuadraticLocalCurveAlgebra n s := algebraMap K[X] _ X

noncomputable def quadraticLocalCurveY (n : ℕ) (s : K) :
    QuadraticLocalCurveAlgebra n s := primeASGenerator 3 (quadraticLocalCubicPhase n s)

/-- Maps out of the curve algebra are determined by its two coordinates. -/
theorem quadraticLocalCurve_hom_ext (n : ℕ) (s : K)
    {B : Type*} [CommRing B] [Algebra K B]
    {f g : QuadraticLocalCurveAlgebra n s →ₐ[K] B}
    (hX : f (quadraticLocalCurveX n s) = g (quadraticLocalCurveX n s))
    (hY : f (quadraticLocalCurveY n s) = g (quadraticLocalCurveY n s)) : f = g := by
  apply AdjoinRoot.algHom_ext'
  · apply Polynomial.algHom_ext
    exact hX
  · exact hY

/-- Reflection of the polynomial coordinate, lifted through the invariant
Artin–Schreier relation. It fixes Y and sends X to -X. -/
noncomputable def quadraticLocalCurveReflection (n : ℕ) (s : K) :
    QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s :=
  AdjoinRoot.mapAlgEquiv Polynomial.algEquivAevalNegX
    (primeASPolynomial 3 (quadraticLocalCubicPhase n s))
    (primeASPolynomial 3 (quadraticLocalCubicPhase n s))
    (by simpa only [quadraticLocalCubicPolynomial_reflection] using
      (Associated.refl (primeASPolynomial 3 (quadraticLocalCubicPhase n s))))

theorem quadraticLocalCurveReflection_base (n : ℕ) (s : K) (f : K[X]) :
    quadraticLocalCurveReflection n s (algebraMap K[X] _ f) =
      algebraMap K[X] _ (f.comp (-X)) := by
  simp only [quadraticLocalCurveReflection, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_of]
  rfl

@[simp] theorem quadraticLocalCurveReflection_X (n : ℕ) (s : K) :
    quadraticLocalCurveReflection n s (quadraticLocalCurveX n s) =
      -quadraticLocalCurveX n s := by
  simpa only [quadraticLocalCurveX, X_comp, map_neg] using
    quadraticLocalCurveReflection_base n s X

@[simp] theorem quadraticLocalCurveReflection_Y (n : ℕ) (s : K) :
    quadraticLocalCurveReflection n s (quadraticLocalCurveY n s) =
      quadraticLocalCurveY n s := by
  simp only [quadraticLocalCurveReflection, quadraticLocalCurveY, primeASGenerator,
    AdjoinRoot.coe_mapAlgEquiv, AdjoinRoot.map_root]

theorem quadraticLocalCurveReflection_mul_self (n : ℕ) (s : K) :
    quadraticLocalCurveReflection n s * quadraticLocalCurveReflection n s = 1 := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply quadraticLocalCurve_hom_ext n s <;> simp

/-- The cubic deck action, now viewed over K rather than K[X]. -/
noncomputable def quadraticLocalCurveCubicAction (n : ℕ) (s : K) :
    Multiplicative (ZMod 3) →*
      (QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s) :=
  (AlgEquiv.restrictScalarsHom K).comp
    (primeASDeckAction 3 (quadraticLocalCubicPhase n s))

@[simp] theorem quadraticLocalCurveCubicAction_X (n : ℕ) (s : K)
    (c : Multiplicative (ZMod 3)) :
    quadraticLocalCurveCubicAction n s c (quadraticLocalCurveX n s) =
      quadraticLocalCurveX n s :=
  (primeASDeckAction 3 (quadraticLocalCubicPhase n s) c).commutes X

@[simp] theorem quadraticLocalCurveCubicAction_Y (n : ℕ) (s : K)
    (c : Multiplicative (ZMod 3)) :
    quadraticLocalCurveCubicAction n s c (quadraticLocalCurveY n s) =
      quadraticLocalCurveY n s + algebraMap K _ (primeASConstant 3 c.toAdd) := by
  have hc : primeASConstant 3 (A := K[X]) c.toAdd =
      C (primeASConstant 3 (A := K) c.toAdd) := by
    rw [← ZMod.natCast_zmod_val c.toAdd]
    simp only [map_natCast]
  change primeASDeckEquiv 3 (quadraticLocalCubicPhase n s) c.toAdd
    (primeASGenerator 3 (quadraticLocalCubicPhase n s)) =
      primeASGenerator 3 (quadraticLocalCubicPhase n s) +
        algebraMap K (QuadraticLocalCurveAlgebra n s) (primeASConstant 3 c.toAdd)
  rw [primeASDeckEquiv_generator, hc]
  rfl

theorem quadraticLocalCurveReflection_commutes (n : ℕ) (s : K)
    (c : Multiplicative (ZMod 3)) :
    Commute (quadraticLocalCurveCubicAction n s c) (quadraticLocalCurveReflection n s) := by
  change _ * _ = _ * _
  apply AlgEquiv.coe_toAlgHom_injective
  apply quadraticLocalCurve_hom_ext n s <;> simp

/-- The sign group acts by the constructed reflection, not by an action hypothesis. -/
noncomputable def quadraticLocalCurveSignAction (n : ℕ) (s : K) :
    ℤˣ →* (QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s) where
  toFun d := if d = 1 then 1 else quadraticLocalCurveReflection n s
  map_one' := by simp
  map_mul' d e := by
    rcases Int.units_eq_one_or d with rfl | rfl <;>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [quadraticLocalCurveReflection_mul_self]

/-- Commuting C₃ × C₂ action on the concrete affine coordinate ring. -/
noncomputable def quadraticLocalCurveProductAction (n : ℕ) (s : K) :
    Multiplicative (ZMod 3) × ℤˣ →*
      (QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s) :=
  (quadraticLocalCurveCubicAction n s).noncommCoprod (quadraticLocalCurveSignAction n s)
    (fun c d => by
      by_cases hd : d = 1
      · simp [quadraticLocalCurveSignAction, hd]
      · simpa [quadraticLocalCurveSignAction, hd] using
          quadraticLocalCurveReflection_commutes n s c)

/-- The fixed-point functor of reflection is exactly the closed fiber X=0.
This holds for arbitrary commutative K-algebras, including nonreduced ones. -/
theorem quadraticLocalCurveReflection_fixed_iff (n : ℕ) (s : K)
    {B : Type*} [CommRing B] [Algebra K B]
    (f : QuadraticLocalCurveAlgebra n s →ₐ[K] B) :
    f.comp (quadraticLocalCurveReflection n s).toAlgHom = f ↔
      f (quadraticLocalCurveX n s) = 0 := by
  constructor
  · intro hfixed
    have hneg := congrArg (fun g : QuadraticLocalCurveAlgebra n s →ₐ[K] B =>
      g (quadraticLocalCurveX n s)) hfixed
    have htwo : -f (quadraticLocalCurveX n s) = f (quadraticLocalCurveX n s) := by
      simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
        quadraticLocalCurveReflection_X, map_neg] using hneg
    have hthree : (3 : B) = 0 := by
      calc
        (3 : B) = algebraMap K B (3 : K) := (map_ofNat (algebraMap K B) 3).symm
        _ = 0 := by rw [show (3 : K) = 0 from CharP.cast_eq_zero K 3, map_zero]
    calc
      f (quadraticLocalCurveX n s) =
          (3 : B) * f (quadraticLocalCurveX n s) +
            (-f (quadraticLocalCurveX n s) - f (quadraticLocalCurveX n s)) := by ring
      _ = 0 := by rw [hthree, zero_mul, htwo, sub_self, add_zero]
  · intro hzero
    apply quadraticLocalCurve_hom_ext n s
    · simp [hzero]
    · simp

theorem quadraticLocalCurveReflection_ne_one (n : ℕ) (s : K) :
    quadraticLocalCurveReflection n s ≠ 1 := by
  intro hone
  have hfixed : (AlgHom.id K (QuadraticLocalCurveAlgebra n s)).comp
      (quadraticLocalCurveReflection n s).toAlgHom = AlgHom.id K _ := by
    rw [hone]
    rfl
  have hx := (quadraticLocalCurveReflection_fixed_iff n s (AlgHom.id K _)).mp hfixed
  have hz : (X : K[X]) = 0 := primeASAlgebra_base_injective 3
    (quadraticLocalCubicPhase n s) (by simpa only [quadraticLocalCurveX,
      AlgHom.id_apply, map_zero] using hx)
  exact X_ne_zero hz

/-- The involution is an isomorphism of the affine curve. -/
noncomputable def quadraticLocalCurveReflectionIso (n : ℕ) (s : K) :
    quadraticLocalCurve n s ≅ quadraticLocalCurve n s :=
  Scheme.Spec.mapIso (quadraticLocalCurveReflection n s).toRingEquiv.toCommRingCatIso.op

end Ree
