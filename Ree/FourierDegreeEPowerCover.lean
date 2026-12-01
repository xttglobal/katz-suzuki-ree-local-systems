/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LaurentKummerPowerCoverGeometry
public import Ree.PhaseDerivative

/-! The degree-e parameter power map is finite etale and surjective. In
characteristic three, e=q+1-3h is a unit, proved from the original
parameter arithmetic. -/

@[expose] public noncomputable section
namespace Ree
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
variable (K : Type) [CommRing K] [CharP K 3]

theorem fourierDegreeE_isUnit (n : ℕ) : IsUnit (e n : LaurentPolynomial K) := by
  letI : CharP (LaurentPolynomial K) 3 := charP_of_injective_ringHom
    (f := LaurentPolynomial.C) (by
      intro x y h
      have hc := congrArg (fun f : LaurentPolynomial K => f.coeff 0) h
      simpa only [LaurentPolynomial.C_apply, ite_true] using hc) 3
  have hc : (e n : LaurentPolynomial K) = 1 := by
    simpa only [Nat.cast_one] using
      natCast_of_mod_three (k := LaurentPolynomial K) (e_mod_three n)
  rw [hc]
  exact isUnit_one

def fourierDegreeEParameterMap (n : ℕ) :
    Spec (.of (LaurentPolynomial K)) ⟶ Spec (.of (LaurentPolynomial K)) :=
  laurentPowerSchemeMap K (e n)

theorem fourierDegreeEParameterMap_finite (n : ℕ) :
    IsFinite (fourierDegreeEParameterMap K n) :=
  laurentPowerSchemeMap_finite K (e n) (e_pos n)

theorem fourierDegreeEParameterMap_etale (n : ℕ) :
    Etale (fourierDegreeEParameterMap K n) :=
  laurentPowerSchemeMap_etale K (e n) (e_pos n) (fourierDegreeE_isUnit K n)

theorem fourierDegreeEParameterMap_surjective (n : ℕ) :
    Surjective (fourierDegreeEParameterMap K n) :=
  laurentPowerSchemeMap_surjective K (e n) (e_pos n)

def fourierDegreeEProetaleObject (n : ℕ) :
    (Spec (.of (LaurentPolynomial K))).ProEt :=
  laurentPowerProetaleObject K (e n) (e_pos n) (fourierDegreeE_isUnit K n)

theorem fourierDegreeEProetaleObject_coversTop (n : ℕ) :
    (AlgebraicGeometry.Scheme.ProEt.topology (Spec (.of (LaurentPolynomial K)))).CoversTop
      (fun _ : Unit => fourierDegreeEProetaleObject K n) :=
  laurentPowerProetaleObject_coversTop K (e n) (e_pos n) (fourierDegreeE_isUnit K n)

end Ree
