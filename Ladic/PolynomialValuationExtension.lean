/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Valuation.ValuationRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Algebra.Equiv

@[expose] public noncomputable section

namespace Ladic

variable {k A R K : Type*} [CommRing k] [CommRing A] [Algebra k A]
  [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

theorem polynomialChart_extension (e : Polynomial k ≃ₐ[k] A)
    (α : A →+* K) (β : k →+* R)
    (hc : α.comp (algebraMap k A) = (algebraMap R K).comp β)
    (r : R) (hr : algebraMap R K r = α (e Polynomial.X)) :
    ∃ a : A →+* R, (algebraMap R K).comp a = α ∧ a.comp (algebraMap k A) = β := by
  let a : A →+* R := (Polynomial.eval₂RingHom β r).comp e.symm.toRingHom
  have hp : (algebraMap R K).comp (Polynomial.eval₂RingHom β r) = α.comp e.toRingHom := by
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      change algebraMap R K (β c) = α (e (algebraMap k (Polynomial k) c))
      rw [e.commutes]
      exact (RingHom.congr_fun hc c).symm
    · change algebraMap R K ((Polynomial.eval₂RingHom β r) Polynomial.X) = α (e Polynomial.X)
      simpa only [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X] using hr
  have ha : (algebraMap R K).comp a = α := by
    apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := e.surjective x
    change algebraMap R K ((Polynomial.eval₂RingHom β r) (e.symm (e p))) = α (e p)
    rw [e.symm_apply_apply]
    exact RingHom.congr_fun hp p
  refine ⟨a, ha, ?_⟩
  apply RingHom.ext
  intro c
  apply IsFractionRing.injective R K
  exact (RingHom.congr_fun ha (algebraMap k A c)).trans (RingHom.congr_fun hc c)

theorem valuation_coordinate_or_inverse [ValuationRing R] (x : K) :
    (∃ r : R, algebraMap R K r = x) ∨ (∃ r : R, algebraMap R K r = x⁻¹) := by
  rcases Valuation.val_le_one_or_val_inv_le_one (ValuationRing.valuation R K) x with h | h
  · exact Or.inl ((ValuationRing.mem_integer_iff R K x).mp h)
  · exact Or.inr ((ValuationRing.mem_integer_iff R K x⁻¹).mp h)

end Ladic
