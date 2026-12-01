/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic

/- Ideal-class normal forms for a nonsingular affine elliptic curve. Over
an algebraically closed field, every maximal ideal is the ideal of an
elliptic point. In a Dedekind coordinate ring, finite ideal factorization
and the chord-and-tangent law make Point.toClass surjective. This is a
proof of surjectivity. -/
noncomputable section
namespace Ladic
open Polynomial
open scoped Polynomial.Bivariate nonZeroDivisors Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type*} [Field K] [IsAlgClosed K]
variable (W : WeierstrassCurve.Affine K) [W.IsElliptic]
open WeierstrassCurve.Affine

private theorem elliptic_coordinateHom_equation
    (phi : W.CoordinateRing →ₐ[K] K) :
    W.Equation (phi (algebraMap K[X] W.CoordinateRing X))
      (phi (AdjoinRoot.root W.polynomial)) := by
  let x := phi (algebraMap K[X] W.CoordinateRing X)
  have hc : phi.toRingHom.comp (algebraMap K[X] W.CoordinateRing) = evalRingHom x := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, coe_evalRingHom, eval_C]
      change phi (algebraMap K W.CoordinateRing c) = c
      simpa only [Algebra.algebraMap_self, RingHom.id_apply] using phi.commutes c
    · simp only [RingHom.comp_apply, coe_evalRingHom, eval_X]
      rfl
  have he := congrArg phi.toRingHom (AdjoinRoot.eval₂_root W.polynomial)
  rw [Polynomial.hom_eval₂ (p := W.polynomial) (f := AdjoinRoot.of W.polynomial)
      (g := phi.toRingHom)] at he
  change W.polynomial.eval₂ (phi.toRingHom.comp
    (algebraMap K[X] W.CoordinateRing)) (phi (AdjoinRoot.root W.polynomial)) =
      phi.toRingHom 0 at he
  rw [hc, Polynomial.eval₂_evalRingHom, map_zero] at he
  exact he

theorem elliptic_maximalIdeal_point (I : Ideal W.CoordinateRing) [I.IsMaximal] :
    ∃ x y : K, ∃ h : W.Nonsingular x y,
      I = CoordinateRing.XYIdeal W x (C y) := by
  letI : Field (W.CoordinateRing ⧸ I) := Ideal.Quotient.field I
  letI : Module.Finite K (W.CoordinateRing ⧸ I) :=
    finite_of_finite_type_of_isJacobsonRing K (W.CoordinateRing ⧸ I)
  let e : K ≃ₐ[K] W.CoordinateRing ⧸ I := AlgEquiv.ofBijective
    (Algebra.ofId K (W.CoordinateRing ⧸ I)) IsAlgClosed.algebraMap_bijective_of_isIntegral
  let phi : W.CoordinateRing →ₐ[K] K := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ K I)
  let x := phi (algebraMap K[X] W.CoordinateRing X)
  let y := phi (AdjoinRoot.root W.polynomial)
  have he : W.Equation x y := elliptic_coordinateHom_equation W phi
  have hn : W.Nonsingular x y := W.equation_iff_nonsingular.mp he
  have hle : CoordinateRing.XYIdeal W x (C y) ≤ I := by
    apply Ideal.span_le.mpr
    intro z hz
    have hzero : phi z = 0 := by
      rcases hz with rfl | rfl
      · change phi (algebraMap K[X] W.CoordinateRing (X - C x)) = 0
        rw [map_sub, map_sub]
        change x - phi (algebraMap K W.CoordinateRing x) = 0
        simp only [phi.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      · change phi (AdjoinRoot.root W.polynomial - algebraMap K W.CoordinateRing y) = 0
        simp only [map_sub, phi.commutes, Algebra.algebraMap_self, RingHom.id_apply]
        exact sub_self y
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    apply e.symm.injective
    exact hzero.trans (map_zero e.symm).symm
  have hmax : (CoordinateRing.XYIdeal W x (C y)).IsMaximal := by
    let q := CoordinateRing.quotientXYIdealEquiv (W' := W) he
    apply Ideal.Quotient.maximal_of_isField
    exact q.toRingEquiv.toMulEquiv.isField (Field.toIsField K)
  exact ⟨x, y, hn, (hmax.eq_of_le (Ideal.IsMaximal.ne_top inferInstance) hle).symm⟩

private theorem classGroup_surjective_of_maximalIdeals
    {R G : Type*} [CommRing R] [IsDedekindDomain R] [CommGroup G]
    (f : G →* ClassGroup R)
    (hmax : ∀ I : Ideal R, ∀ hI : I ≠ 0, I.IsMaximal →
      ∃ g : G, f g = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩) :
    Function.Surjective f := by
  have hideal : ∀ I : Ideal R, ∀ hI : I ≠ 0,
      ∃ g : G, f g = ClassGroup.mk0 ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩ := by
    intro I
    induction I using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro h; exact (h rfl).elim
    | h₂ I hunit =>
      intro hI
      have hi : I = 1 := (Ideal.isUnit_iff.mp hunit).trans Ideal.one_eq_top.symm
      subst I
      exact ⟨1, (map_one f).trans (map_one ClassGroup.mk0).symm⟩
    | h₃ I P hI hP ih =>
      intro hPI
      obtain ⟨a, ha⟩ := hmax P hP.ne_zero ((Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero)
      obtain ⟨b, hb⟩ := ih hI
      refine ⟨a * b, ?_⟩
      rw [map_mul, ha, hb]
      exact (map_mul ClassGroup.mk0
        ⟨P, mem_nonZeroDivisors_iff_ne_zero.mpr hP.ne_zero⟩
        ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr hI⟩).symm
  intro c
  obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
  exact hideal I.val (mem_nonZeroDivisors_iff_ne_zero.mp I.property)

theorem elliptic_toClass_surjective [IsDedekindDomain W.CoordinateRing] :
    Function.Surjective (Point.toClass (W := W)) := by
  let f : Multiplicative W.Point →* ClassGroup W.CoordinateRing :=
    (Point.toClass (W := W)).toMultiplicative
  have hf : Function.Surjective f := classGroup_surjective_of_maximalIdeals f (by
    intro I hI hmax
    letI := hmax
    obtain ⟨x, y, hn, rfl⟩ := elliptic_maximalIdeal_point W I
    refine ⟨Multiplicative.ofAdd (Point.some x y hn), ?_⟩
    change ClassGroup.mk W.FunctionField (CoordinateRing.XYIdeal' (W := W) hn) = _
    rw [← ClassGroup.mk_mk0 W.FunctionField]
    apply congrArg (ClassGroup.mk W.FunctionField)
    apply Units.ext
    exact CoordinateRing.XYIdeal'_eq hn)
  intro c
  obtain ⟨p, hp⟩ := hf c.toMul
  exact ⟨p.toAdd, hp⟩

def ellipticAffineClassEquiv [IsDedekindDomain W.CoordinateRing] :
    W.Point ≃+ Additive (ClassGroup W.CoordinateRing) :=
  AddEquiv.ofBijective (Point.toClass (W := W))
    ⟨Point.toClass_injective, elliptic_toClass_surjective W⟩

end Ladic
