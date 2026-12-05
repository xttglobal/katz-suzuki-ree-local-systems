/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Henselian.Lift

/-!
# `D ⊗[B] E ≅ E ⧸ I E` for a surjection `B → D` with kernel `I`

Only the comparison map `κ : D ⊗[B] E → E ⧸ I E` and its injectivity are needed.
-/

open TensorProduct

namespace Katz.Henselian

variable {B D E : Type*} [CommRing B] [CommRing D] [CommRing E] [Algebra B D] [Algebra B E]
  (hq : Function.Surjective (algebraMap B D))

/-- `I E` for `I` the kernel of `B → D`. -/
abbrev kerMap (B D E : Type*) [CommRing B] [CommRing D] [CommRing E] [Algebra B D]
    [Algebra B E] : Ideal E :=
  (RingHom.ker (algebraMap B D)).map (algebraMap B E)

/-- The map `D → E ⧸ I E`. -/
noncomputable def residueMap : D →ₐ[B] E ⧸ kerMap B D E :=
  (Ideal.Quotient.liftₐ (RingHom.ker (Algebra.ofId B D)) (Algebra.ofId B (E ⧸ kerMap B D E))
    (fun a ha => by
      change algebraMap B (E ⧸ kerMap B D E) a = 0
      rw [IsScalarTower.algebraMap_apply B E (E ⧸ kerMap B D E), Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem _ ha)).comp
    (Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId B D) hq).symm.toAlgHom

theorem residueMap_algebraMap (b : B) :
    residueMap (E := E) hq (algebraMap B D b) = algebraMap B (E ⧸ kerMap B D E) b :=
  (residueMap (E := E) hq).commutes b

/-- The comparison `κ : D ⊗[B] E → E ⧸ I E`, `d ⊗ x ↦ d · x̄`. -/
noncomputable def comparison : D ⊗[B] E →ₐ[B] E ⧸ kerMap B D E :=
  Algebra.TensorProduct.productMap (residueMap hq) (Ideal.Quotient.mkₐ B _)

theorem comparison_one_tmul (x : E) :
    comparison hq ((1 : D) ⊗ₜ[B] x) = Ideal.Quotient.mk (kerMap B D E) x := by
  simp [comparison]

theorem comparison_injective : Function.Injective (comparison (E := E) hq) := by
  let lam : E ⧸ kerMap B D E →+* D ⊗[B] E :=
    Ideal.Quotient.lift (kerMap B D E)
      (Algebra.TensorProduct.includeRight : E →ₐ[B] D ⊗[B] E).toRingHom (by
        intro z hz
        have hle : kerMap B D E ≤ RingHom.ker
            (Algebra.TensorProduct.includeRight : E →ₐ[B] D ⊗[B] E).toRingHom := by
          rw [Ideal.map_le_iff_le_comap]
          intro a ha
          simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, AlgHom.commutes]
          rw [Algebra.TensorProduct.algebraMap_apply, RingHom.mem_ker.mp ha,
            TensorProduct.zero_tmul]
        exact hle hz)
  have hleft : ∀ y, lam (comparison hq y) = y := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul d x =>
      obtain ⟨b, rfl⟩ := hq d
      have h1 : comparison hq (algebraMap B D b ⊗ₜ[B] x) =
          Ideal.Quotient.mk (kerMap B D E) (algebraMap B E b * x) := by
        rw [comparison, Algebra.TensorProduct.productMap_apply_tmul, residueMap_algebraMap,
          Ideal.Quotient.mkₐ_eq_mk, ← Ideal.Quotient.mk_algebraMap, ← map_mul]
      rw [h1]
      simp only [lam, Ideal.Quotient.lift_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply]
      rw [← Algebra.smul_def, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def,
        mul_one]
  exact Function.LeftInverse.injective hleft

end Katz.Henselian
