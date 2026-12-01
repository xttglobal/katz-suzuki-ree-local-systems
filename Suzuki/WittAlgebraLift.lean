/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebra

/-! Maps from the constructed Witt algebra are exactly solutions of the
original AS-Witt equation. This universal property uses the truncated
Witt vectors and both monic algebra presentations.
-/

namespace Suzuki

section Maps

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

theorem W₂.map_comp (f : A →+* B) (g : B →+* C) (w : W₂ A) :
    W₂.map g (W₂.map f w) = W₂.map (g.comp f) w := by
  rw [W₂.eq_pair w]
  simp only [W₂.map_pair, RingHom.comp_apply]

theorem W₂.map_id (w : W₂ A) : W₂.map (RingHom.id A) w = w := by
  rw [W₂.eq_pair w]
  rfl

theorem W₂.map_algebraMap [Algebra A B] [Algebra A C] (g : B →ₐ[A] C) (w : W₂ A) :
    W₂.map g.toRingHom (W₂.map (algebraMap A B) w) = W₂.map (algebraMap A C) w := by
  rw [W₂.eq_pair w]
  simp only [W₂.map_pair, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, AlgHom.commutes]

end Maps

variable {A B : Type*} [CommRing A] [CommRing B] [CharP B 2] [Algebra A B]

theorem witt_solution_first (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) :
    w.coeff 0 ^ 2 + w.coeff 0 = algebraMap A B (f.coeff 0) := by
  rw [W₂.eq_pair w, W₂.artinSchreier_pair] at hw
  exact congrArg (fun x : W₂ B => x.coeff 0) hw

theorem witt_solution_second (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) :
    w.coeff 1 ^ 2 + w.coeff 1 + w.coeff 0 ^ 2 + w.coeff 0 ^ 3 = algebraMap A B (f.coeff 1) := by
  rw [W₂.eq_pair w, W₂.artinSchreier_pair] at hw
  exact congrArg (fun x : W₂ B => x.coeff 1) hw

noncomputable def wittLift (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) : WittAlgebra f →ₐ[A] B := by
  let ψ := asLift (f.coeff 0) (w.coeff 0) (witt_solution_first f w hw)
  have hψ : ψ (asGenerator (f.coeff 0)) = w.coeff 0 := asLift_generator _ _ _
  have hp : ψ (wittSecondParameter f) = w.coeff 1 ^ 2 + w.coeff 1 := by
    rw [wittSecondParameter, map_sub, map_sub, map_pow, map_pow, ψ.commutes, hψ]
    have hh := witt_solution_second f w hw
    rw [← hh]
    ring
  exact AdjoinRoot.liftAlgHom (asPolynomial (wittSecondParameter f)) ψ (w.coeff 1)
    (by
      rw [asPolynomial_eval₂]
      change w.coeff 1 ^ 2 + w.coeff 1 - ψ (wittSecondParameter f) = 0
      rw [hp, sub_self])

theorem wittLift_zero (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) :
    wittLift f w hw (wittGeneratorZero f) = w.coeff 0 := by
  rw [wittLift, wittGeneratorZero, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of, asLift_generator]

theorem wittLift_one (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) :
    wittLift f w hw (wittGeneratorOne f) = w.coeff 1 := by
  exact AdjoinRoot.liftAlgHom_root _ _ _ _

theorem wittLift_universal (f : W₂ A) (w : W₂ B)
    (hw : W₂.artinSchreier w = W₂.map (algebraMap A B) f) :
    W₂.map (wittLift f w hw).toRingHom (wittUniversal f) = w := by
  rw [wittUniversal, W₂.map_pair]
  change W₂.pair (wittLift f w hw (wittGeneratorZero f)) (wittLift f w hw (wittGeneratorOne f)) = w
  rw [wittLift_zero, wittLift_one]
  exact (W₂.eq_pair w).symm

omit [CharP B 2] in
theorem wittAlgebra_hom_ext (f : W₂ A) {g h : WittAlgebra f →ₐ[A] B}
    (h₀ : g (wittGeneratorZero f) = h (wittGeneratorZero f))
    (h₁ : g (wittGeneratorOne f) = h (wittGeneratorOne f)) : g = h := by
  apply AdjoinRoot.algHom_ext'
  · apply asAlgebra_hom_ext (f.coeff 0)
    exact h₀
  · exact h₁

omit [CharP B 2] in
theorem wittAlgebra_hom_ext_universal (f : W₂ A) {g h : WittAlgebra f →ₐ[A] B}
    (hh : W₂.map g.toRingHom (wittUniversal f) = W₂.map h.toRingHom (wittUniversal f)) : g = h := by
  apply wittAlgebra_hom_ext f
  · exact congrArg (fun x : W₂ B => x.coeff 0) hh
  · exact congrArg (fun x : W₂ B => x.coeff 1) hh

variable [Nontrivial A] [CharP A 2]

noncomputable def wittHomEquiv (f : W₂ A) :
    (WittAlgebra f →ₐ[A] B) ≃ {w : W₂ B // W₂.artinSchreier w = W₂.map (algebraMap A B) f} where
  toFun g := ⟨W₂.map g.toRingHom (wittUniversal f), by
    rw [← W₂.map_artinSchreier, wittUniversal_equation, W₂.map_algebraMap]⟩
  invFun w := wittLift f w.val w.property
  left_inv g := by
    apply wittAlgebra_hom_ext f
    · rw [wittLift_zero]
      rfl
    · rw [wittLift_one]
      rfl
  right_inv w := Subtype.ext (wittLift_universal f w.val w.property)

end Suzuki
