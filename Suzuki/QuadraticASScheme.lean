/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticASPresentation
import Suzuki.QuadraticWittGeometric
import Suzuki.AffineGeometricComparison

/-! The explicit odd-degree Artin–Schreier presentation is an affine
scheme isomorphism over the constant field. Consequently this curve is
smooth and geometrically integral.
-/

namespace Suzuki

open Polynomial CategoryTheory AlgebraicGeometry

universe u

variable {K : Type u} [Field K] [CharP K 2]

theorem quadraticASAlgebra_isDomain (n : ℕ) :
    IsDomain (ASAlgebra (quadraticASPolynomial (K := K) n)) := by
  letI := quadratic_model_isDomain n (1 : K) one_ne_zero
  exact (quadraticASPresentation n (1 : K) one_ne_zero).symm.injective.isDomain
    (quadraticASPresentation n (1 : K) one_ne_zero).symm.toRingHom

noncomputable def quadraticASCurve (n : ℕ) : Scheme :=
  Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n)))

noncomputable def quadraticASCurveStructureMap (n : ℕ) :
    quadraticASCurve (K := K) n ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (ASAlgebra (quadraticASPolynomial n))))

noncomputable def quadraticASCurveIso (n : ℕ) (a : K) (ha : a ≠ 0) :
    wittCover (Q n (C a * X)) ≅ quadraticASCurve (K := K) n :=
  affineAlgebraIso (quadraticASPresentation n a ha)

theorem quadraticASCurveIso_over (n : ℕ) (a : K) (ha : a ≠ 0) :
    (quadraticASCurveIso n a ha).hom ≫ quadraticASCurveStructureMap n =
      quadraticModelStructureMap n a :=
  affineAlgebraIso_over (quadraticASPresentation n a ha)

theorem quadraticASCurve_geometricallyIntegral (n : ℕ) :
    GeometricallyIntegral (quadraticASCurveStructureMap (K := K) n) := by
  haveI : GeometricallyIntegral (Spec.map (CommRingCat.ofHom
      (algebraMap K (WittAlgebra (Q n (C (1 : K) * X)))))) :=
    quadratic_model_geometricallyIntegral n (1 : K) one_ne_zero
  exact affine_geometricallyIntegral_of_equiv (quadraticASPresentation n (1 : K) one_ne_zero).symm

theorem quadraticASCurve_smooth (n : ℕ) :
    AlgebraicGeometry.Smooth (quadraticASCurveStructureMap (K := K) n) := by
  haveI : AlgebraicGeometry.Smooth (Spec.map (CommRingCat.ofHom
      (algebraMap K (WittAlgebra (Q n (C (1 : K) * X)))))) := quadratic_model_smooth n (1 : K)
  exact affine_smooth_of_equiv (quadraticASPresentation n (1 : K) one_ne_zero).symm

theorem quadraticASCurve_integral (n : ℕ) :
    AlgebraicGeometry.IsIntegral (quadraticASCurve (K := K) n) := by
  letI := quadraticASAlgebra_isDomain (K := K) n
  change AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (ASAlgebra (quadraticASPolynomial (K := K) n))))
  infer_instance

end Suzuki
