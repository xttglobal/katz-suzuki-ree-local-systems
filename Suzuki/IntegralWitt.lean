/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittPhase
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.LaurentSeries
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Hensel lifting for ordinary AS and AS-Witt equations in power series
rings. Integral constants over Laurent series with algebraically closed
residue field have trivial AS-Witt class. The Henselian property is
obtained from Mathlib's proved adic completeness of the power series ring.
-/

namespace Suzuki

open Polynomial

variable {R : Type*} [CommRing R]

instance powerSeries_charP (p : ℕ) [CharP R p] : CharP (PowerSeries R) p :=
  charP_of_injective_ringHom PowerSeries.C_injective p

instance laurentSeries_charP {k : Type*} [Field k] (p : ℕ) [CharP k p] :
    CharP (LaurentSeries k) p :=
  charP_of_injective_ringHom (algebraMap k (LaurentSeries k)).injective p

noncomputable def scalarASPolynomial (c : R) : R[X] := X ^ 2 + (X + C c)

theorem scalarASPolynomial_eval (c x : R) : (scalarASPolynomial c).eval x = x ^ 2 + x + c := by
  simp [scalarASPolynomial, add_assoc]

theorem scalarASPolynomial_monic (c : R) : (scalarASPolynomial c).Monic := by
  by_cases hR : Subsingleton R
  · letI := hR
    exact monic_of_subsingleton _
  · letI : Nontrivial R := not_subsingleton_iff_nontrivial.mp hR
    exact monic_X_pow_add (by rw [degree_X_add_C]; norm_num)

variable [CharP R 2]

theorem scalarASPolynomial_derivative (c : R) : derivative (scalarASPolynomial c) = 1 := by
  simp [scalarASPolynomial, CharTwo.add_self_eq_zero]

/-- Lift any prescribed residue root in the same power series ring. -/
theorem powerSeries_as_lift (f : PowerSeries R) (r : R)
    (hr : r ^ 2 + r = PowerSeries.constantCoeff f) :
    ∃ a : PowerSeries R, a ^ 2 + a = f ∧ PowerSeries.constantCoeff a = r := by
  let I : Ideal (PowerSeries R) := Ideal.span {PowerSeries.X}
  let p := scalarASPolynomial f
  have hm : p.Monic := scalarASPolynomial_monic f
  have hres : p.eval (PowerSeries.C r) ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, scalarASPolynomial_eval]
    simp only [map_add, map_pow, PowerSeries.constantCoeff_C, hr, CharTwo.add_self_eq_zero]
  have hder : IsUnit (Ideal.Quotient.mk I (p.derivative.eval (PowerSeries.C r))) := by
    simp [p, scalarASPolynomial_derivative]
  obtain ⟨a, ha, har⟩ := HenselianRing.is_henselian (R := PowerSeries R) (I := I)
    p hm (PowerSeries.C r) hres hder
  refine ⟨a, ?_, ?_⟩
  · exact CharTwo.add_eq_zero.mp (by simpa [p, IsRoot, scalarASPolynomial_eval] using ha)
  · rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, PowerSeries.constantCoeff_C] at har
    exact sub_eq_zero.mp har

/-- A positive-order scalar error can be killed with a positive-order
correction, with no assumption that the coefficient ring is a field. -/
theorem powerSeries_as_lift_zero (f : PowerSeries R) (hf : PowerSeries.constantCoeff f = 0) :
    ∃ a : PowerSeries R, a ^ 2 + a = f ∧ PowerSeries.constantCoeff a = 0 := by
  exact powerSeries_as_lift f 0 (by simp [hf])

/-- Lift a specified residue Witt solution, retaining both residue coordinates. -/
theorem powerSeries_witt_as_lift (f : W₂ (PowerSeries R)) (r : W₂ R)
    (hr : W₂.artinSchreier r = W₂.map PowerSeries.constantCoeff f) :
    ∃ a : W₂ (PowerSeries R), W₂.artinSchreier a = f ∧
      W₂.map PowerSeries.constantCoeff a = r := by
  have hr₀ := congrArg (fun x : W₂ R => x.coeff 0) hr
  have hr₁ := congrArg (fun x : W₂ R => x.coeff 1) hr
  rw [W₂.eq_pair r, W₂.artinSchreier_pair] at hr₀ hr₁
  obtain ⟨a, ha, har⟩ := powerSeries_as_lift (f.coeff 0) (r.coeff 0) hr₀
  have hb₀ : r.coeff 1 ^ 2 + r.coeff 1 =
      PowerSeries.constantCoeff (f.coeff 1 + a ^ 2 + a ^ 3) := by
    simp only [map_add, map_pow, har]
    change r.coeff 1 ^ 2 + r.coeff 1 + r.coeff 0 ^ 2 + r.coeff 0 ^ 3 =
      PowerSeries.constantCoeff (f.coeff 1) at hr₁
    rw [← hr₁]
    simp [add_left_comm, add_comm, CharTwo.add_cancel_left]
  obtain ⟨b, hb, hbr⟩ := powerSeries_as_lift (f.coeff 1 + a ^ 2 + a ^ 3) (r.coeff 1) hb₀
  refine ⟨W₂.pair a b, ?_, ?_⟩
  · rw [W₂.artinSchreier_pair]
    apply W₂.ext
    · exact ha
    · simp only [W₂.pair_one_coeff, hb]
      simp [add_left_comm, add_comm, CharTwo.add_cancel_left]
  · rw [W₂.map_pair, har, hbr, ← W₂.eq_pair r]

/-- Positive-order Witt errors have positive-order corrections over any
characteristic-two coefficient ring, including polynomial coefficient rings. -/
theorem powerSeries_witt_as_lift_zero (f : W₂ (PowerSeries R))
    (hf : W₂.map PowerSeries.constantCoeff f = 0) :
    ∃ a : W₂ (PowerSeries R), W₂.artinSchreier a = f ∧
      W₂.map PowerSeries.constantCoeff a = 0 :=
  powerSeries_witt_as_lift f 0 (by simpa using hf.symm)

section AlgebraicallyClosed

variable {k : Type*} [Field k] [CharP k 2] [IsAlgClosed k]

theorem scalar_as_surjective (c : k) : ∃ r : k, r ^ 2 + r = c := by
  have hd : (scalarASPolynomial c).natDegree = 2 := by
    rw [scalarASPolynomial, natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simp
  have hdeg : (scalarASPolynomial c).degree ≠ 0 := by
    intro hdeg
    have hz : (scalarASPolynomial c).natDegree = 0 := natDegree_eq_of_degree_eq_some hdeg
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (scalarASPolynomial c) hdeg
  exact ⟨r, CharTwo.add_eq_zero.mp (by simpa [IsRoot, scalarASPolynomial_eval] using hr)⟩

theorem powerSeries_as_surjective (f : PowerSeries k) : ∃ a : PowerSeries k, a ^ 2 + a = f := by
  obtain ⟨r, hr⟩ := scalar_as_surjective (PowerSeries.constantCoeff f)
  obtain ⟨a, ha, _⟩ := powerSeries_as_lift f r hr
  exact ⟨a, ha⟩

/-- The Witt map `F-1` is surjective on integral series when the residue
field is algebraically closed. -/
theorem powerSeries_witt_as_surjective :
    Function.Surjective (W₂.artinSchreier (k := PowerSeries k)) := by
  intro f
  obtain ⟨a, ha⟩ := powerSeries_as_surjective (f.coeff 0)
  obtain ⟨b, hb⟩ := powerSeries_as_surjective (f.coeff 1 + a ^ 2 + a ^ 3)
  refine ⟨W₂.pair a b, ?_⟩
  rw [W₂.artinSchreier_pair]
  apply W₂.ext
  · exact ha
  · simp only [W₂.pair_one_coeff, hb]
    simp [add_left_comm, add_comm, CharTwo.add_cancel_left]

/-- Every integral Witt vector maps to zero in the AS-Witt quotient of the
Laurent series field. The witness lies in its power series subring. -/
theorem integral_witt_class_zero (f : W₂ (PowerSeries k)) :
    W₂.classMap (W₂.map (algebraMap (PowerSeries k) (LaurentSeries k)) f) = 0 := by
  obtain ⟨a, rfl⟩ := powerSeries_witt_as_surjective f
  rw [W₂.map_artinSchreier, W₂.classMap_artinSchreier]

theorem witt_classes_eq_of_integral_difference (x y : W₂ (LaurentSeries k))
    (f : W₂ (PowerSeries k))
    (hf : x - y = W₂.map (algebraMap (PowerSeries k) (LaurentSeries k)) f) :
    W₂.classMap x = W₂.classMap y := by
  apply sub_eq_zero.mp
  rw [← map_sub, hf, integral_witt_class_zero]

end AlgebraicallyClosed
end Suzuki
