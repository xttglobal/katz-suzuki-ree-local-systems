/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiKummerChartRigiditySource
import SuzukiPrimePowerRigiditySource
import SuzukiInfinityRigiditySource

/-! An algebraic Laurent chart in the reciprocal of the original Suzuki
Airy parameter and its full absolute Galois stabilizer. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz.PolynomialFourier Ree.RigidityLaurent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
local notation "A" => closureAlgebraicCore n C
local instance : Algebra k A := closureCoreConstants n C
local notation "i" => CommRingCat.ofHom (algebraMap A C.Ω)

/-- The coordinate b of the power cover satisfies bᵉ=w. On the inverse
affine chart the Airy coordinate is γ b⁻ʰ. Its full Laurent stabilizer
fixes exactly the original Laurent base and b. -/
theorem closureOriginalLaurentChart (γ : kˣ) :
    ∃ D : ExtendedInfinityChart (closureKummerAffinePoint n C K ≫ affineKummerOriginalMap k n γ) i,
      D.point = closureOriginalCorePoint n C K γ ∧
      ∀ s : A ≃+* A, (∀ z,s (D.chart.series z) = D.chart.series z) ↔
        (∀ a : F,s (algebraMap F A a) = algebraMap F A a) ∧
          s (closureUpperCore n C K) = closureUpperCore n C K := by
  let b : F →ₐ[k] A := { algebraMap F A with commutes' := fun _ => rfl }
  have alg : Algebra.IsAlgebraic b.fieldRange A :=
    algebraic_larger (B := F) b.fieldRange.toSubfield (fun y => ⟨y,rfl⟩)
  letI : CharP A 2 := charP_of_injective_ringHom (algebraMap F A).injective 2
  obtain ⟨v,c,algv,hval,hfix⟩ := primePowerInertiaChart 2 (e n) (e_pos n) n b
    (closureUpperCore_power n C K) alg
  change (closureUpperCore n C K) ^ h n = algebraMap k A (c : k) * v (parameter k) at hval
  let y := closureOriginalCorePoint n C K γ
  let D : AlgebraicLaurentChart y :=
    { series := v
      algebraic := algv
      scalar := γ⁻¹*c
      evaluation := by
        change Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k A)
          (algebraMap k A (γ : k) * (closureUpperCore n C K)⁻¹ ^ h n))) = _
        apply congrArg (fun z : A => Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k A) z)))
        rw [inv_pow, hval]
        simp only [Units.val_mul,Units.val_inv_eq_inv_val,map_mul,map_inv₀,mul_inv_rev,inv_inv]
        ac_rfl }
  exact ⟨⟨y,closureOriginalCorePoint_over n C K γ,D⟩,rfl,hfix⟩

end Suzuki.GrossMonodromy
