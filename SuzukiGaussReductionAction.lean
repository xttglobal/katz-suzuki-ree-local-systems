/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecialization
import SuzukiGaussScalarExtension

/-! The coefficient action on a Tate disc preserves its bounded algebra. If
it fixes the constant section, its action on the Gauss reduction is
trivial. -/
noncomputable section
namespace Suzuki
open Ladic Polynomial
open Katz.GaussChartSpecialization
open scoped TensorProduct

variable {L k : Type} [Field L] [Field k]
    (w : Valuation L NNReal) (σ : L ≃+* L) (hσ : ∀ x, w (σ x) = w x)

theorem gaussCoefficientAut_norm (x : unitGaussCompletion w) :
    ‖gaussCoefficientAut w σ hσ x‖ = ‖x‖ := by
  have h : Isometry (gaussCoefficientAut w σ hσ) :=
    gaussCoefficientMap_isometry w w σ.toRingHom hσ
  exact (AddMonoidHomClass.isometry_iff_norm (gaussCoefficientAut w σ hσ)).mp h x

/-- The full coefficient automorphism restricts to the power-bounded
integral Gauss algebra of the canonical chart. -/
def integralGaussCoefficientAut : integralGauss w ≃+* integralGauss w := by
  let τ := gaussCoefficientAut w σ hσ
  have hn (x : unitGaussCompletion w) : ‖τ x‖ = ‖x‖ := gaussCoefficientAut_norm w σ hσ x
  have hi (x : unitGaussCompletion w) : ‖τ.symm x‖ = ‖x‖ := by
    simpa only [RingEquiv.apply_symm_apply] using (hn (τ.symm x)).symm
  exact {
    toFun := fun x => ⟨τ x, (hn x).trans_le x.property⟩
    invFun := fun x => ⟨τ.symm x, (hi x).trans_le x.property⟩
    left_inv := fun x => Subtype.ext (τ.symm_apply_apply x)
    right_inv := fun x => Subtype.ext (τ.apply_symm_apply x)
    map_mul' := fun x y => Subtype.ext (map_mul τ (x : unitGaussCompletion w) y)
    map_add' := fun x y => Subtype.ext (map_add τ (x : unitGaussCompletion w) y) }

theorem integralGaussCoefficientAut_apply (x : integralGauss w) :
    (integralGaussCoefficientAut w σ hσ x : unitGaussCompletion w) =
      gaussCoefficientAut w σ hσ x := rfl

variable (constants : k →+* L) (constantUnit : ∀ x : k, x ≠ 0 → w (constants x) = 1)

theorem integralGaussCoefficientAut_section (fixed : ∀ x, σ (constants x) = constants x)
    (p : k[X]) :
    integralGaussCoefficientAut w σ hσ (integralGaussConstants w constants constantUnit p) =
      integralGaussConstants w constants constantUnit p := by
  apply Subtype.ext
  change gaussCoefficientAut w σ hσ (polynomialUnitGaussEmbedding w (p.map constants)) =
    polynomialUnitGaussEmbedding w (p.map constants)
  rw [gaussCoefficientAut_embedding, Polynomial.map_map,
    show σ.toRingHom.comp constants = constants from RingHom.ext fixed]

/-- An action preserving the Gauss norm and fixing all constant coefficients
acts trivially on the canonical reduction. This uses the full bounded
algebra, including the limits defining the original gauge. -/
theorem integralGaussCoefficientAut_reduction (fixed : ∀ x, σ (constants x) = constants x)
    (r : GaussSectionReduction w constants constantUnit) (x : integralGauss w) :
    r.reduce (integralGaussCoefficientAut w σ hσ x) = r.reduce x := by
  let τ := integralGaussCoefficientAut w σ hσ
  let y := integralGaussConstants w constants constantUnit (r.reduce x)
  have hy : r.reduce y = r.reduce x := RingHom.congr_fun r.fixesSection (r.reduce x)
  have ht : τ y = y := integralGaussCoefficientAut_section w σ hσ constants constantUnit fixed _
  have h : x - y ∈ RingHom.ker r.reduce := by
    change r.reduce (x - y) = 0
    rw [map_sub, hy, sub_self]
  have hsmall : ‖((x - y : integralGauss w) : unitGaussCompletion w)‖ < 1 := by
    rw [r.kernel] at h
    exact h
  have hs : τ x - y ∈ RingHom.ker r.reduce := by
    rw [r.kernel, ← ht, ← map_sub]
    change ‖(gaussCoefficientAut w σ hσ (x - y : integralGauss w))‖ < 1
    rw [gaussCoefficientAut_norm]
    exact hsmall
  change r.reduce (τ x - y) = 0 at hs
  rw [map_sub, hy, sub_eq_zero] at hs
  exact hs

/-- The coefficient action is linear over the unchanged residue-polynomial
section of the completed chart. -/
def gaussCoefficientAutOverSection
    (fixed : ∀ x, σ (constants x) = constants x) :
    letI : Algebra k[X] (unitGaussCompletion w) :=
      ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom constants)).toAlgebra
    unitGaussCompletion w ≃ₐ[k[X]] unitGaussCompletion w := by
  letI : Algebra k[X] (unitGaussCompletion w) :=
    ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom constants)).toAlgebra
  refine { gaussCoefficientAut w σ hσ with commutes' := fun p => ?_ }
  change gaussCoefficientAut w σ hσ (polynomialUnitGaussEmbedding w (p.map constants)) =
    polynomialUnitGaussEmbedding w (p.map constants)
  rw [gaussCoefficientAut_embedding, Polynomial.map_map,
    show σ.toRingHom.comp constants = constants from RingHom.ext fixed]

def integralGaussCoefficientAutOverSection
    (fixed : ∀ x, σ (constants x) = constants x) :
    letI : Algebra k[X] (integralGauss w) := (integralGaussConstants w constants constantUnit).toAlgebra
    integralGauss w ≃ₐ[k[X]] integralGauss w := by
  letI : Algebra k[X] (integralGauss w) := (integralGaussConstants w constants constantUnit).toAlgebra
  exact { integralGaussCoefficientAut w σ hσ with
    commutes' := integralGaussCoefficientAut_section w σ hσ constants constantUnit fixed }

set_option maxHeartbeats 1300000 in
/-- A coefficient action on the geometric cover and the chosen completed
gauges determines a transition of the canonical integral charts. Its
labels and its residue algebras are fixed. -/
def constantModelTransition {ι A : Type} [CommRing A] [Algebra L[X] A]
    {D : ι → Type} [(i : ι) → CommRing (D i)] [(i : ι) → Algebra k[X] (D i)]
    {centres : ι → L} {scales : ι → Lˣ}
    (fixed : ∀ x, σ (constants x) = constants x)
    (r : GaussSectionReduction w constants constantUnit)
    (chosen : ∀ i, ChartModelEquiv w constants (centres i) (scales i) A (D i))
    (ambient : A ≃+* A)
    (τ : ∀ i, finitePullback w (centres i) (scales i) A ≃+*
      finitePullback w (centres i) (scales i) A)
    (hambient : ∀ i x, τ i ((canonicalChartModel w constants (centres i) (scales i)
      A (D i) constantUnit r (chosen i)).restrict x) =
      (canonicalChartModel w constants (centres i) (scales i)
        A (D i) constantUnit r (chosen i)).restrict (ambient x))
    (hchosen : letI : Algebra k[X] (unitGaussCompletion w) :=
        ((polynomialUnitGaussEmbedding w).comp (Polynomial.mapRingHom constants)).toAlgebra
      ∀ i x, chosen i (τ i x) =
      tensorCoefficientAut (gaussCoefficientAutOverSection w σ hσ constants fixed) (chosen i x)) :
    ChartModelTransition (fun i => canonicalChartModel w constants (centres i) (scales i)
      A (D i) constantUnit r (chosen i)) := by
  let R := unitGaussCompletion w
  let I := integralGauss w
  let B := k[X]
  letI : Algebra B R := ((polynomialUnitGaussEmbedding w).comp
    (Polynomial.mapRingHom constants)).toAlgebra
  letI : Algebra B I := (integralGaussConstants w constants constantUnit).toAlgebra
  let gR := gaussCoefficientAutOverSection w σ hσ constants fixed
  let gI := integralGaussCoefficientAutOverSection w σ hσ constants constantUnit fixed
  let inclusion : I →ₐ[B] R := { toRingHom := (integralGauss w).subtype, commutes' := fun _ => rfl }
  let reduce : I →ₐ[B] B := {
    toRingHom := r.reduce
    commutes' := fun x => RingHom.congr_fun r.fixesSection x }
  refine {
    permutation := Equiv.refl _
    ambient := ambient
    residual := RingEquiv.refl _
    generic := τ
    integral := fun i => (tensorCoefficientAut (A := D i) gI).toRingEquiv
    residue := fun i => RingEquiv.refl _
    ambientSquare := fun i => RingHom.ext (hambient i)
    integralSquare := ?_
    residueSquare := ?_
    residualSquare := fun _ => rfl }
  · intro i
    apply RingHom.ext
    intro x
    let t := Algebra.TensorProduct.map inclusion (AlgHom.id B (D i))
    change τ i ((chosen i).symm (t x)) = (chosen i).symm (t (tensorCoefficientAut gI x))
    apply (chosen i).injective
    rw [hchosen, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    exact tensorCoefficientAut_natural inclusion gI gR (AlgHom.ext fun _ => rfl) x
  · intro i
    apply RingHom.ext
    intro x
    let red := Algebra.TensorProduct.map reduce (AlgHom.id B (D i))
    let lid := Algebra.TensorProduct.lid B (D i)
    change lid (red x) = lid (red (tensorCoefficientAut gI x))
    apply congrArg lid
    have hr : red = red.comp (tensorCoefficientAut gI).toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro y a
      change (reduce y : B) ⊗ₜ[B] a = (reduce (gI y) : B) ⊗ₜ[B] a
      rw [show reduce (gI y) = reduce y from
        integralGaussCoefficientAut_reduction w σ hσ constants constantUnit fixed r y]
    exact DFunLike.congr_fun hr x

end Suzuki
