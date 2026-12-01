/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.ASLinearPresentation
import Suzuki.ASAlgebraTransport
import Suzuki.ASAlgebraTranslation
import Suzuki.WittAlgebra
import Suzuki.WittBaseChange

/-! An explicit Artin–Schreier presentation of the quadratic residue
cover. Eliminating its first coordinate and shifting the second gives
`v²+v=u^(h+1)+u^(2h+1)`.
-/

namespace Suzuki

open Polynomial

set_option backward.isDefEq.respectTransparency false

variable {K : Type*} [Field K] [CharP K 2]

noncomputable def quadraticASPolynomial (n : ℕ) : K[X] := X ^ (h n + 1) + X ^ (2 * h n + 1)

noncomputable def quadraticASCorrection (n : ℕ) : K[X] := X ^ (h n + 1) + X ^ 2

noncomputable def quadraticASIntermediate (n : ℕ) : K[X] := quadraticSecond n (X ^ 2 + X) - X ^ 2 - X ^ 3

theorem quadraticASIntermediate_eq (n : ℕ) :
    quadraticASIntermediate (K := K) n =
      quadraticASPolynomial n + quadraticASCorrection n ^ 2 + quadraticASCorrection n := by
  have hh := Q_artinSchreier_exact n (X : K[X])
  rw [scalarCorrection, W₂.artinSchreier_pair, W₂.pair_add_charTwo,
    zero_add, zero_mul, add_zero] at hh
  have h₁ := congrArg (fun w : W₂ K[X] => w.coeff 1) hh
  change quadraticSecond n (X ^ 2 + X) =
    quadraticASPolynomial n +
      (quadraticASCorrection n ^ 2 + quadraticASCorrection n + X ^ 2 + X ^ 3) at h₁
  rw [quadraticASIntermediate, h₁]
  ring

omit [CharP K 2] in
theorem asLinearEquiv_wittSecondParameter (n : ℕ) (a : K) (ha : a ≠ 0) :
    asLinearEquiv a ha (wittSecondParameter (Q n (C a * X))) =
      quadraticASIntermediate n := by
  dsimp only [wittSecondParameter, Q, W₂.pair_zero_coeff, W₂.pair_one_coeff]
  rw [map_sub, map_sub, map_pow, map_pow, asLinearEquiv_generator]
  rw [asLinearEquiv_base]
  have hm := congrArg (fun w : W₂ K[X] => w.coeff 1)
    (map_Q (aeval (C a⁻¹ * (X ^ 2 + X))).toRingHom n (C a * X))
  change aeval (C a⁻¹ * (X ^ 2 + X)) (quadraticSecond n (C a * X)) =
    quadraticSecond n (aeval (C a⁻¹ * (X ^ 2 + X)) (C a * X)) at hm
  rw [hm, map_mul, aeval_C, aeval_X, Polynomial.algebraMap_eq,
    ← mul_assoc, ← C_mul, mul_inv_cancel₀ ha, C_1, one_mul]
  rfl

noncomputable def quadraticASPresentation (n : ℕ) (a : K) (ha : a ≠ 0) :
    WittAlgebra (Q n (C a * X)) ≃ₐ[K] ASAlgebra (quadraticASPolynomial (K := K) n) :=
  (asTransportEquiv (asLinearEquiv a ha) (wittSecondParameter (Q n (C a * X)))
    (quadraticASIntermediate n) (asLinearEquiv_wittSecondParameter n a ha)).trans
      ((asCoboundaryEquiv (quadraticASIntermediate n) (quadraticASPolynomial n)
        (quadraticASCorrection n) (quadraticASIntermediate_eq n)).restrictScalars K)

theorem quadraticASPresentation_zero (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASPresentation n a ha (wittGeneratorZero (Q n (C a * X))) =
      algebraMap K[X] (ASAlgebra (quadraticASPolynomial n)) X := by
  have ht := (asTransportEquiv_base (asLinearEquiv a ha) (wittSecondParameter (Q n (C a * X)))
    (quadraticASIntermediate n) (asLinearEquiv_wittSecondParameter n a ha) (asGenerator (C a * X))).trans
      (congrArg (algebraMap K[X] (ASAlgebra (quadraticASIntermediate n))) (asLinearEquiv_generator a ha))
  exact (congrArg (asCoboundaryEquiv (quadraticASIntermediate n) (quadraticASPolynomial n)
    (quadraticASCorrection n) (quadraticASIntermediate_eq n)) ht).trans
      ((asCoboundaryEquiv (quadraticASIntermediate n) (quadraticASPolynomial n)
        (quadraticASCorrection n) (quadraticASIntermediate_eq n)).commutes X)

theorem quadraticASPresentation_one (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASPresentation n a ha (wittGeneratorOne (Q n (C a * X))) =
      asGenerator (quadraticASPolynomial n) +
        algebraMap K[X] (ASAlgebra (quadraticASPolynomial n)) (quadraticASCorrection n) := by
  rw [quadraticASPresentation, AlgEquiv.trans_apply, AlgEquiv.restrictScalars_apply]
  unfold wittGeneratorOne
  rw [asTransportEquiv_generator, asCoboundaryEquiv_generator]

theorem quadraticASPresentation_base_X (n : ℕ) (a : K) (ha : a ≠ 0) :
    quadraticASPresentation n a ha (algebraMap K[X] (WittAlgebra (Q n (C a * X))) X) =
      algebraMap K[X] (ASAlgebra (quadraticASPolynomial n)) (C a⁻¹ * (X ^ 2 + X)) := by
  have ht := (asTransportEquiv_base (asLinearEquiv a ha) (wittSecondParameter (Q n (C a * X)))
    (quadraticASIntermediate n) (asLinearEquiv_wittSecondParameter n a ha)
    (algebraMap K[X] (ASAlgebra (C a * X)) X)).trans
      (congrArg (algebraMap K[X] (ASAlgebra (quadraticASIntermediate n))) (asLinearEquiv_base_X a ha))
  exact (congrArg (asCoboundaryEquiv (quadraticASIntermediate n) (quadraticASPolynomial n)
    (quadraticASCorrection n) (quadraticASIntermediate_eq n)) ht).trans
      ((asCoboundaryEquiv (quadraticASIntermediate n) (quadraticASPolynomial n)
        (quadraticASCorrection n) (quadraticASIntermediate_eq n)).commutes (C a⁻¹ * (X ^ 2 + X)))

end Suzuki
