/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.QuadraticWittDomain
import Suzuki.WittPolynomialScalarExtension
import Suzuki.WittBaseChange
import Mathlib.AlgebraicGeometry.Geometrically.Integral
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! The quadratic residue cover is geometrically integral over its
constant field. The proof checks the tensor-product algebra after every
field extension and hence every scheme-theoretic geometric fiber of the
structure morphism to the constant field.
-/

namespace Suzuki

open Polynomial CategoryTheory AlgebraicGeometry
open scoped TensorProduct

attribute [local instance] Polynomial.algebra

universe u

variable {K L : Type*} [Field K] [CharP K 2] [Field L] [Algebra K L] [CharP L 2]

theorem quadratic_model_scalar_isDomain (n : ℕ) (a : K) (ha : a ≠ 0) :
    IsDomain (L ⊗[K] WittAlgebra (Q n (C a * X))) := by
  have hp : W₂.map (algebraMap K[X] L[X]) (Q n (C a * X)) =
      Q n (C (algebraMap K L a) * X) := by
    rw [map_Q]
    congr 1
    change (C a * X).map (algebraMap K L) = _
    simp
  haveI : IsDomain (WittAlgebra (W₂.map (algebraMap K[X] L[X]) (Q n (C a * X)))) := by
    rw [hp]
    exact quadratic_model_isDomain n _ ((map_ne_zero (algebraMap K L)).mpr ha)
  exact (wittPolynomialScalarEquiv (L := L) (Q n (C a * X))).injective.isDomain
    (wittPolynomialScalarEquiv (L := L) (Q n (C a * X))).toRingHom

section Schemes

variable {K : Type u} [Field K] [CharP K 2]

noncomputable def quadraticModelStructureMap (n : ℕ) (a : K) :
    wittCover (Q n (C a * X)) ⟶ Spec (CommRingCat.of K) :=
  Spec.map (CommRingCat.ofHom (algebraMap K (WittAlgebra (Q n (C a * X)))))

theorem quadratic_model_smooth (n : ℕ) (a : K) :
    AlgebraicGeometry.Smooth (quadraticModelStructureMap n a) := by
  haveI : Algebra.Smooth K K[X] := ⟨inferInstance, inferInstance⟩
  haveI : Algebra.Smooth K (WittAlgebra (Q n (C a * X))) :=
    Algebra.Smooth.comp K K[X] (WittAlgebra (Q n (C a * X)))
  change AlgebraicGeometry.Smooth
    (Spec.map (CommRingCat.ofHom (algebraMap K (WittAlgebra (Q n (C a * X))))))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Smooth)]
  exact RingHom.smooth_algebraMap.mpr inferInstance

theorem quadratic_model_geometricallyIntegral (n : ℕ) (a : K) (ha : a ≠ 0) :
    GeometricallyIntegral (quadraticModelStructureMap n a) := by
  constructor
  rw [geometrically_iff_of_commRing]
  intro L _ _ Y fst snd hpb
  letI : CharP L 2 := charP_of_injective_algebraMap (algebraMap K L).injective 2
  letI := quadratic_model_scalar_isDomain (L := L) n a ha
  letI : IsDomain (WittAlgebra (Q n (C a * X)) ⊗[K] L) :=
    (Algebra.TensorProduct.comm K (WittAlgebra (Q n (C a * X))) L).injective.isDomain
      (Algebra.TensorProduct.comm K (WittAlgebra (Q n (C a * X))) L).toRingHom
  let e : Y ≅ Spec (CommRingCat.of (WittAlgebra (Q n (C a * X)) ⊗[K] L)) :=
    hpb.isoPullback ≪≫ pullbackSpecIso K (WittAlgebra (Q n (C a * X))) L
  exact AlgebraicGeometry.IsIntegral.of_isIso e.inv

theorem quadratic_model_geometricallyConnected (n : ℕ) (a : K) (ha : a ≠ 0) :
    GeometricallyConnected (quadraticModelStructureMap n a) := by
  letI := quadratic_model_geometricallyIntegral n a ha
  constructor
  intro L _ y Y fst snd hp
  letI : AlgebraicGeometry.IsIntegral Y :=
    GeometricallyIntegral.geometrically_isIntegral y fst snd hp
  infer_instance

theorem geometric_quadratic_model_geometricallyIntegral (n : ℕ) (z : (SuzukiField n)ˣ) :
    GeometricallyIntegral
      (quadraticModelStructureMap n (geometricFiniteEmbedding n z ^ (e n - 1))) :=
  quadratic_model_geometricallyIntegral n _
    (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

end Schemes

end Suzuki
