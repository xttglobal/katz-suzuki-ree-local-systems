/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeConstantChartTransitions

/-! Assemble the chart diagrams once the signed constant-chart map has
been checked on the ambient equation generators. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial Katz.GaussChartSpecialization
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

variable {L k : Type} [Field L] [Field k] {ι : Type}
variable (v : Valuation L NNReal) (constants : k →+* L)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)
variable (A : Type) [CommRing A] [Algebra L[X] A]
variable (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, Algebra k[X] (D i)]
variable (c : ι → L) (b : ι → Lˣ)
variable (e : ∀ i, ChartModelEquiv v constants (c i) (b i) A (D i))
variable (π : Equiv.Perm ι) (ambient : A ≃+* A)
variable (σ : L ≃+* L) (hv : ∀ x : L, v (σ x) = v x)
variable (fix : ∀ x : k, σ (constants x) = constants x)
variable (sign : ι → Bool)
variable (a : ∀ i, D (π i) ≃+* D i)
variable (ha : ∀ i (p : k[X]), a i (algebraMap k[X] (D (π i)) p) =
  algebraMap k[X] (D i) (reeSignedPolynomial (RingEquiv.refl k) (sign i) p))

local notation "M" => fun i => canonicalChartModel v constants (c i) (b i) A (D i)
  units red (e i)

private def constantGenericAction (i : ι) :
    constantPullback v constants (D (π i)) ≃+* constantPullback v constants (D i) :=
  reeGenericConstantAction v constants units σ hv fix (sign i) (a i) (ha i)

private def constantIntegralAction (i : ι) :
    boundedConstantPullback v constants units (D (π i)) ≃+*
      boundedConstantPullback v constants units (D i) :=
  reeIntegralConstantAction v constants units σ hv fix (sign i) (a i) (ha i)

/-- All integral and residue squares are consequences of the exact
semilinear tensor maps. Only the equality on the original ambient affine
ring needs to be checked chart by chart. -/
def assembleReeChartTransition
    (hambient : ∀ i : ι,
      (constantGenericAction v constants units D π σ hv fix sign a ha i).toRingHom.comp
        ((e (π i)).toRingHom.comp ((M) (π i)).restrict) =
      (e i).toRingHom.comp (((M) i).restrict.comp ambient.toRingHom)) :
    ChartModelTransition (M) where
  permutation := π
  ambient := ambient
  residual := (RingEquiv.piCongrLeft' D π.symm).trans (RingEquiv.piCongrRight a)
  generic i := (e (π i)).toRingEquiv.trans
    ((constantGenericAction v constants units D π σ hv fix sign a ha i).trans
      (e i).symm.toRingEquiv)
  integral := constantIntegralAction v constants units D π σ hv fix sign a ha
  residue := a
  ambientSquare i := by
    apply RingHom.ext
    intro x
    apply (e i).injective
    change e i ((e i).symm
      (constantGenericAction v constants units D π σ hv fix sign a ha i
        (e (π i) (((M) (π i)).restrict x)))) =
      e i (((M) i).restrict (ambient x))
    rw [(e i).apply_symm_apply]
    exact RingHom.congr_fun (hambient i) x
  integralSquare i := by
    apply RingHom.ext
    intro x
    apply (e i).injective
    let T := constantGenericAction v constants units D π σ hv fix sign a ha i
    let T₀ := constantIntegralAction v constants units D π σ hv fix sign a ha i
    change e i ((e i).symm
      (T (e (π i) ((e (π i)).symm (reeConstantInclusion v constants units (D (π i)) x))))) =
      e i ((e i).symm (reeConstantInclusion v constants units (D i) (T₀ x)))
    rw [(e i).apply_symm_apply, (e (π i)).apply_symm_apply, (e i).apply_symm_apply]
    exact RingHom.congr_fun
      (reeConstantAction_integralSquare v constants units σ hv fix (sign i) (a i) (ha i)) x
  residueSquare i :=
    reeConstantAction_residueSquare v constants units red σ hv fix (sign i) (a i) (ha i)
  residualSquare _ := rfl

end Ree.LaurentTower
