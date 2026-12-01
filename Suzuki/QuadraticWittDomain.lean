/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebraDomain
import Suzuki.WittAlgebraGalois
import Suzuki.WittCover

/-! The quadratic residue cover is integral and connected. Its generic
covering algebra is a field of degree four, and the polynomial covering
algebra injects into it. The argument works over every characteristic-two
field, with any nonzero linear coefficient.
-/

namespace Suzuki

open Polynomial AlgebraicGeometry

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem quadratic_model_generic_first_irreducible (n : ℕ) (a : K) (ha : a ≠ 0) :
    Irreducible (asPolynomial
      ((W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X))).coeff 0)) :=
  rational_linear_AS_irreducible a ha

theorem quadratic_model_generic_isDomain (n : ℕ) (a : K) (ha : a ≠ 0) :
    IsDomain (WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X)))) :=
  wittAlgebra_isDomain _ (quadratic_model_generic_first_irreducible n a ha)

@[implicit_reducible] noncomputable def quadraticModelGenericField
    (n : ℕ) (a : K) (ha : a ≠ 0) :
    Field (WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X)))) := by
  letI : Fact (Irreducible (asPolynomial
      ((W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X))).coeff 0))) :=
    ⟨quadratic_model_generic_first_irreducible n a ha⟩
  exact wittAlgebraField _

theorem quadratic_model_generic_isGalois (n : ℕ) (a : K) (ha : a ≠ 0) :
    letI := quadraticModelGenericField n a ha
    IsGalois (RatFunc K)
      (WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X)))) := by
  letI : Fact (Irreducible (asPolynomial
      ((W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X))).coeff 0))) :=
    ⟨quadratic_model_generic_first_irreducible n a ha⟩
  exact wittAlgebra_isGalois _

noncomputable def quadraticModelGenericGaloisEquiv (n : ℕ) (a : K) (ha : a ≠ 0) :
    Multiplicative (ZMod 4) ≃*
      (WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X))) ≃ₐ[RatFunc K]
       WittAlgebra (W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X)))) := by
  letI : Fact (Irreducible (asPolynomial
      ((W₂.map (algebraMap K[X] (RatFunc K)) (Q n (C a * X))).coeff 0))) :=
    ⟨quadratic_model_generic_first_irreducible n a ha⟩
  exact wittCyclicGaloisEquiv _

theorem quadratic_model_isDomain (n : ℕ) (a : K) (ha : a ≠ 0) :
    IsDomain (WittAlgebra (Q n (C a * X))) := by
  letI := quadratic_model_generic_isDomain n a ha
  exact wittAlgebra_isDomain_of_baseChange (B := RatFunc K) _ (IsFractionRing.injective K[X] (RatFunc K))

theorem quadratic_model_integral (n : ℕ) (a : K) (ha : a ≠ 0) :
    AlgebraicGeometry.IsIntegral (wittCover (Q n (C a * X))) := by
  letI := quadratic_model_isDomain n a ha
  change AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (WittAlgebra (Q n (C a * X)))))
  infer_instance

theorem quadratic_model_connected (n : ℕ) (a : K) (ha : a ≠ 0) :
    ConnectedSpace (wittCover (Q n (C a * X))) := by
  letI := quadratic_model_integral n a ha
  infer_instance

theorem geometric_quadratic_model_integral (n : ℕ) (z : (SuzukiField n)ˣ) :
    AlgebraicGeometry.IsIntegral (wittCover
      (Q n (C (geometricFiniteEmbedding n z ^ (e n - 1)) * X))) :=
  quadratic_model_integral n _ (pow_ne_zero _ ((map_ne_zero (geometricFiniteEmbedding n)).mpr z.ne_zero))

end Suzuki
