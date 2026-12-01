/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AdjoinedLaurentStrideEquiv
import Ree.OriginalLaurentTameStrideMinpoly
import Ree.OriginalLaurentPoleFieldDegree

/- Apply the universal construction directly to the field adjoined by S
inverse, avoiding subtype casts. -/
noncomputable section
namespace Ree.LaurentTower
set_option autoImplicit false

abbrev tameInverseField (n : ℕ) := IntermediateField.adjoin (Base n) {(pole n)⁻¹}

def tameInverseLaurentEquiv (n : ℕ) : tameInverseField n ≃+* Base n :=
  Ladic.adjoinedLaurentStrideEquiv (K := Constants n) (E := Extension n) (pole n)⁻¹
    (Algebra.IsIntegral.isIntegral (R := Base n) (pole n)⁻¹)
    (q n - 1) (Nat.sub_pos_of_lt (q_gt_one n)) (inverse_pole_stride_minpoly n)

theorem tameInverseLaurentEquiv_gen (n : ℕ) :
    tameInverseLaurentEquiv n (IntermediateField.AdjoinSimple.gen (Base n) (pole n)⁻¹) =
      HahnSeries.single (1 : ℤ) (1 : Constants n) :=
  Ladic.adjoinedLaurentStrideEquiv_gen (K := Constants n) (E := Extension n) (pole n)⁻¹
    (Algebra.IsIntegral.isIntegral (R := Base n) (pole n)⁻¹)
    (q n - 1) (Nat.sub_pos_of_lt (q_gt_one n)) (inverse_pole_stride_minpoly n)

theorem tameInverseLaurentEquiv_base (n : ℕ) (x : Base n) :
    tameInverseLaurentEquiv n (algebraMap (Base n) (tameInverseField n) x) =
      Ladic.laurentStrideScale (q n - 1) (Nat.sub_pos_of_lt (q_gt_one n)) x :=
  Ladic.adjoinedLaurentStrideEquiv_base (K := Constants n) (E := Extension n) (pole n)⁻¹
    (Algebra.IsIntegral.isIntegral (R := Base n) (pole n)⁻¹)
    (q n - 1) (Nat.sub_pos_of_lt (q_gt_one n)) (inverse_pole_stride_minpoly n) x

theorem originalInversePoleField_degree (n : ℕ) :
    Module.finrank (tameInverseField n) (Extension n) = q n ^ 3 :=
  (congrArg (fun L : IntermediateField (Base n) (Extension n) =>
      Module.finrank L (Extension n)) (Ladic.adjoin_inverse (pole n))).trans
    (originalPoleField_degree n)

end Ree.LaurentTower
