/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeDefiningFieldCoefficientTrace
import ReeArithmeticFourierContinuity

/-! The Fourier trace formula is used on Katz's unnormalized stalk. Both
the change of coefficient field and the unramified twist are explicit. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Representation Module Polynomial
open Suzuki.GrossMonodromy Ree.DefiningField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

theorem scalarExtension_trace {T E V Γ : Type*} [Field T] [Field E] [Algebra T E]
    [AddCommGroup V] [Module T V] [Group Γ] {d : ℕ} (b : Basis (Fin d) T V)
    (A : Representation T Γ V) (g : Γ) :
    LinearMap.trace E (Fin d → E) (scalarExtension E b A g) =
      algebraMap T E (LinearMap.trace T V (A g)) := by
  letI : Module.Finite T V := Module.Finite.of_basis b
  change LinearMap.trace E _ ((Algebra.TensorProduct.basis E b).equivFun.conj ((A g).baseChange E)) = _
  rw [LinearMap.trace_conj', LinearMap.trace_baseChange]

variable {n : ℕ} (hn : 1 ≤ n) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ
local notation "Ebar" => AlgebraicClosure T
local notation "W" => Fin (D n) → Ebar
local notation "xA" => reeOriginalFourierPoint (reeOriginalKummerPoint hn)
local notation "Γq" => FiniteEtaleFundamentalGroup (xA ≫ reeAffineDefiningFieldProjection n)
local instance (n : ℕ) : DecidableEq (FieldOf n) := Classical.decEq _
local instance (n : ℕ) : Fintype (FieldOf n) := Fintype.ofFinite _

/-- If the usual compact-support trace formula is applied to the
defining-field Fourier sheaf, its output agrees with the integer from the
pointwise complex calculation, in the normalization used for descent. -/
theorem normalizedFourierTrace_of_raw
    (std : PointedLisseFunctoriality ℓ (primeCoefficientField 3 ℓ))
    (ell : IsUnit (ℓ : Polynomial (FieldOf n)))
    (lisseQ : IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n))
    (χ : Γq →* Tˣ) (frob : FieldOf n → Γq)
    (degree : ∀ t, χ (frob t) = definingNormalizationUnit ℓ n)
    (raw : ∀ t, let a := definingFieldRealizedPointed hn ℓ std ell lisseQ
      LinearMap.trace T _ (a.action (frob t)) = -definingCoefficientSum ℓ n t)
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (t : FieldOf n) (z : ℤ)
    (hz : normalizedTrace n φ t = (z : ℂ)) :
    LinearMap.trace Ebar W (normalizedDefiningFieldAction hn ℓ std ell lisseQ χ (frob t)) = (z : Ebar) := by
  let a := definingFieldRealizedPointed hn ℓ std ell lisseQ
  have tr := (raw t).trans (definingCoefficientSum_of_normalizedTrace ℓ n φ hp t z hz)
  change LinearMap.trace Ebar W ((algebraMap T Ebar (χ (frob t) : T)) •
    scalarExtension Ebar a.basis a.action (frob t)) = _
  rw [map_smul, smul_eq_mul, scalarExtension_trace, tr, degree, ← map_mul]
  simp only [definingNormalizationUnit, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_mk0]
  have h : definingBeta ℓ ≠ 0 := by
    intro h
    have s := definingBeta_sq ℓ
    rw [h] at s
    norm_num at s
  rw [inv_mul_cancel_left₀ (pow_ne_zero _ h), map_intCast]

end Ree.RationalEquationField
