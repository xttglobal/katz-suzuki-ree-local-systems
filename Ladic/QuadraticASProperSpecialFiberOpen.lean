/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperReflection
import Ladic.QuadraticASCurveElliptic

/- The Gaussian Artin–Schreier curve is an affine open of the same
proper Gaussian model used for Picard cohomology. Its independent
reflection agrees with the proper involution. -/
noncomputable section
namespace Ladic.GaussianProper
open Polynomial AlgebraicGeometry CategoryTheory
open Ree.InfinityChart
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 3]

private theorem ellipticPolynomial_eq :
    WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K) =
      quadraticKummerPolynomial (X ^ 3 - X : K[X]) := by
  rw [quadraticASWeierstrass_polynomial]
  rfl

private def ellipticAffineEquivBase : QuadraticASEllipticAlgebra K ≃ₐ[K[X]] AffineAlgebra K :=
  AdjoinRoot.algEquivOfEq K[X]
    (WeierstrassCurve.Affine.polynomial (quadraticASWeierstrass K))
    (quadraticKummerPolynomial (X ^ 3 - X : K[X])) ellipticPolynomial_eq

private theorem ellipticAffineEquivBase_X :
    ellipticAffineEquivBase (quadraticASEllipticX K) =
      algebraMap K[X] (AffineAlgebra K) X := ellipticAffineEquivBase.commutes X

private theorem ellipticAffineEquivBase_Y :
    ellipticAffineEquivBase (quadraticASEllipticY K) =
      quadraticKummerGenerator (X ^ 3 - X : K[X]) :=
  AdjoinRoot.algEquivOfEq_root (R := K[X]) _ _ ellipticPolynomial_eq

def asAffineEquiv : QuadraticASCurveAlgebra K ≃ₐ[K] AffineAlgebra K :=
  (quadraticASCurveEllipticEquiv K).trans (ellipticAffineEquivBase.restrictScalars K)

@[simp] theorem asAffineEquiv_X : asAffineEquiv (quadraticASCurveX K) =
    quadraticKummerGenerator (X ^ 3 - X : K[X]) := by
  change ellipticAffineEquivBase (quadraticASCurveEllipticEquiv K (quadraticASCurveX K)) = _
  rw [quadraticASCurveEllipticEquiv_X, ellipticAffineEquivBase_Y]

@[simp] theorem asAffineEquiv_Y : asAffineEquiv (quadraticASCurveY K) =
    algebraMap K[X] (AffineAlgebra K) X := by
  change ellipticAffineEquivBase (quadraticASCurveEllipticEquiv K (quadraticASCurveY K)) = _
  rw [quadraticASCurveEllipticEquiv_Y, ellipticAffineEquivBase_X]

theorem asAffineEquiv_reflection : (asAffineEquiv (K := K)).toRingHom.comp
    (quadraticASCurveReflection K).toRingHom =
      (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom.comp asAffineEquiv.toRingHom := by
  have h : (asAffineEquiv (K := K)).toAlgHom.comp (quadraticASCurveReflection K).toAlgHom =
      ((quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toAlgHom.restrictScalars K).comp
        asAffineEquiv.toAlgHom := by
    apply quadraticASCurve_hom_ext
    · change asAffineEquiv (quadraticASCurveReflection K (quadraticASCurveX K)) =
        quadraticKummerDeckEquiv _ (-1) (asAffineEquiv (quadraticASCurveX K))
      rw [quadraticASCurveReflection_X, map_neg, asAffineEquiv_X]
      change _ = quadraticKummerDeck _ (-1) (quadraticKummerGenerator _)
      rw [quadraticKummerDeck_generator]
      norm_num
    · change asAffineEquiv (quadraticASCurveReflection K (quadraticASCurveY K)) =
        quadraticKummerDeckEquiv _ (-1) (asAffineEquiv (quadraticASCurveY K))
      rw [quadraticASCurveReflection_Y, asAffineEquiv_Y, AlgEquiv.commutes]
  exact congrArg AlgHom.toRingHom h

private theorem inverseCommutes {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (d : A →+* A) (s : B →+* B)
    (h : e.toRingHom.comp d = s.comp e.toRingHom) :
    d.comp e.symm.toRingHom = e.symm.toRingHom.comp s := by
  ext x
  apply e.injective
  exact (RingHom.congr_fun h (e.symm x)).trans (by simp)

def asScheme : Scheme := Spec (.of (QuadraticASCurveAlgebra K))

def asAffineIso : asScheme (K := K) ≅ affine (K := K) :=
  Scheme.Spec.mapIso (asAffineEquiv (K := K)).symm.toRingEquiv.toCommRingCatIso.op

def asInclusion : asScheme (K := K) ⟶ curve (K := K) := asAffineIso.hom ≫ affineInclusion
instance asInclusion_open : IsOpenImmersion (asInclusion (K := K)) := by
  unfold asInclusion
  infer_instance

def asSchemeReflection : asScheme (K := K) ⟶ asScheme (K := K) :=
  Spec.map (CommRingCat.ofHom (quadraticASCurveReflection K).toRingHom)

private theorem specRingHom_commutes {A B : Type} [CommRing A] [CommRing B]
    (f : A →+* B) (d : A →+* A) (s : B →+* B)
    (h : f.comp d = s.comp f) :
    Spec.map (CommRingCat.ofHom f) ≫ Spec.map (CommRingCat.ofHom d) =
      Spec.map (CommRingCat.ofHom s) ≫ Spec.map (CommRingCat.ofHom f) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun k => Spec.map (CommRingCat.ofHom k)) h

private theorem asAffineIso_reflection : asSchemeReflection (K := K) ≫ asAffineIso.hom =
    asAffineIso.hom ≫ affineReflection :=
  (specRingHom_commutes (asAffineEquiv (K := K)).symm.toRingHom
    (quadraticKummerDeckEquiv (X ^ 3 - X : K[X]) (-1)).toRingHom
    (quadraticASCurveReflection K).toRingHom
    (inverseCommutes (asAffineEquiv (K := K)).toRingEquiv _ _ asAffineEquiv_reflection).symm).symm

theorem asInclusion_reflection : asSchemeReflection (K := K) ≫ asInclusion =
    asInclusion ≫ reflection := by
  unfold asInclusion
  have h := congrArg (fun f => f ≫ affineInclusion (K := K)) (asAffineIso_reflection (K := K))
  calc
    _ = asAffineIso.hom ≫ (affineReflection ≫ affineInclusion) :=
      (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _))
    _ = asAffineIso.hom ≫ (affineInclusion ≫ reflection) :=
      congrArg (fun f => asAffineIso.hom ≫ f) affineInclusion_reflection.symm
    _ = _ := (Category.assoc _ _ _).symm

end Ladic.GaussianProper
