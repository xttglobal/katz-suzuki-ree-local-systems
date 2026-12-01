/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeRationalFourierFrobenius
import ReeArithmeticFourierStalk
import PointedLissePathTrace

/-! The trace formula is applied at the rational parameter, to the
geometric Frobenius endomorphism of its Fourier stalk. Every path to the
chosen base point gives the same trace. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Ree.DefiningField
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "A" => reeDefiningFieldFourierSheaf (n := n) ℓ
local notation "s" => (krullFieldSpecIso (definingKrullFrobenius n)).symm

def rationalFourierStalkOperator (t : FieldOf n) :=
  ((Suzuki.pointSectionsAction T (rationalFourierPoint t) (s).hom
    (rationalFourierPoint_fixed t)).app A).hom

theorem rationalFourierStalk_trace (hn : 1 ≤ n) (std : PointedLisseFunctoriality ℓ T)
    (ell : IsUnit (ℓ : Polynomial (FieldOf n))) (lisse : IsLisseOfRank A (D n))
    (routes : FourierRationalPaths hn) (t : FieldOf n) :
    LinearMap.trace T _ ((definingFieldRealizedPointed hn ℓ std ell lisse).action
      (rationalFourierFrobenius hn routes t)) = LinearMap.trace T _ (rationalFourierStalkOperator ℓ t) := by
  let x := rationalFourierPoint t
  let g := finiteEtaleFiberPrecompose x s (rationalFourierPoint_fixed t)
  exact (std.pathTrace x _ (routes t) A (D n) ell lisse g).trans
    (congrArg (LinearMap.trace T _) ((std.realization x A (D n) ell lisse).atPoint s (rationalFourierPoint_fixed t)))

end Ree.RationalEquationField
