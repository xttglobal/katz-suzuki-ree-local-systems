/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiChartInertia
import Suzuki.TameInertia
import Ladic.OriginalSuzukiCompletedWittChart

/-! The marked local quotient is the explicitly constructed Suzuki Borel.
The sole extension-of-automorphisms input is uniform in the valued field. -/
noncomputable section
namespace Suzuki.ChartInertia
open Ladic
set_option autoImplicit false

/-- Extend an isometric automorphism, first to the algebraic closure with
the chosen prolongation, then by continuity to its completion. See
Bourbaki, Commutative Algebra VI §8.6, and the universal property of completion. -/
def IsometricAutomorphismExtension : Prop :=
  ∀ {M Ω : Type} [Field M] [Field Ω] [Algebra M Ω] [IsAlgClosed Ω]
    (v : Valuation Ω NNReal) [v.IsNontrivial] [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))],
    Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic M x.ofAbs} →
    (σ : M ≃+* M) → (∀ x, v (algebraMap M Ω (σ x)) = v (algebraMap M Ω x)) →
    ∃ τ : Ω ≃+* Ω, (∀ z, v (τ z) = v z) ∧ ∀ x, τ (algebraMap M Ω x) = algebraMap M Ω (σ x)

variable (n : ℕ)
private abbrev base (n : ℕ) := TameBaseField GeometricConstants n (geometricFiniteEmbedding n)
private abbrev fieldM (n : ℕ) := SecondExtension GeometricConstants n

theorem finite_isometric (σ : (fieldM n) ≃ₐ[(base n)] (fieldM n)) (x : (fieldM n)) :
    originalSuzukiSecondRealValuation n (σ x) = originalSuzukiSecondRealValuation n x := by
  let v := secondValuation GeometricConstants n
  have h := secondBorelAutomorphism_value GeometricConstants n (geometricFiniteEmbedding n) σ x
  have same := discreteRealValuation_isEquiv v
  exact le_antisymm ((same _ _).mp h.le) ((same _ _).mp h.ge)

variable {Ω : Type} [Field Ω] [Algebra (base n) Ω] [Algebra (fieldM n) Ω] [IsScalarTower (base n) (fieldM n) Ω]
  (v : Valuation Ω NNReal)

def borel : preserving (B := (base n)) v →* BorelGroup n :=
  (geometricSecondBorelGaloisEquiv n).symm.toMonoidHom.comp (restriction (B := (base n)) (M := (fieldM n)) v)

theorem borel_ker : (borel n v).ker = (restriction (B := (base n)) (M := (fieldM n)) v).ker := by
  ext s
  change (geometricSecondBorelGaloisEquiv n).symm ((restriction v) s) = 1 ↔ _
  rw [map_eq_one_iff _ (geometricSecondBorelGaloisEquiv n).symm.injective]
  rfl

theorem borel_eq_one_iff (σ : preserving (B := base n) v) :
    borel n v σ = 1 ↔ ∀ x : fieldM n, σ.val (algebraMap (fieldM n) Ω x) = algebraMap (fieldM n) Ω x := by
  change σ ∈ (borel n v).ker ↔ _
  rw [borel_ker]
  constructor
  · intro h x
    have hr : σ.val.restrictNormal (fieldM n) = 1 := h
    rw [← σ.val.restrictNormal_commutes (fieldM n) x, hr]
    rfl
  · intro h
    change σ.val.restrictNormal (fieldM n) = 1
    apply AlgEquiv.ext
    intro x
    apply (algebraMap (fieldM n) Ω).injective
    exact (σ.val.restrictNormal_commutes (fieldM n) x).trans (h x)

theorem borel_surjective [IsAlgClosed Ω] [v.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    (extendsValue : ∀ x, v (algebraMap (fieldM n) Ω x) = originalSuzukiSecondRealValuation n x)
    (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (fieldM n) x.ofAbs})
    (extension : IsometricAutomorphismExtension) : Function.Surjective (borel n v) := by
  apply (geometricSecondBorelGaloisEquiv n).symm.surjective.comp
  intro σ
  obtain ⟨τ, isometry, above⟩ := extension (M := (fieldM n)) v dense σ.toRingEquiv
    (fun x => (extendsValue _).trans ((finite_isometric n σ x).trans (extendsValue _).symm))
  let lift : Ω ≃ₐ[(base n)] Ω := { τ with
    commutes' := fun x => by
      rw [IsScalarTower.algebraMap_apply (base n) (fieldM n) Ω]
      exact (above _).trans (congrArg (algebraMap (fieldM n) Ω) (σ.commutes x)) }
  refine ⟨⟨lift, isometry⟩, ?_⟩
  apply AlgEquiv.ext
  intro x
  apply (algebraMap (fieldM n) Ω).injective
  exact (lift.restrictNormal_commutes (fieldM n) x).trans (above x)

/-- Factoring through the restriction kernel gives a representation of the
whole marked Borel, on the given space. -/
theorem exists_borel_rep {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (surj : Function.Surjective (borel n v))
    (ρ : Representation E (preserving (B := (base n)) v) V)
    (fixes : ∀ (s : (restriction (B := (base n)) (M := (fieldM n)) v).ker) x, ρ s.val x = x) :
    ∃ ρB : Representation E (BorelGroup n) V, ρB.comp (borel n v) = ρ := by
  let b := borel n v
  have hk : b.ker ≤ ρ.ker := by
    intro g hg
    have hs : g ∈ (restriction (B := (base n)) (M := (fieldM n)) v).ker := (borel_ker n v) ▸ hg
    exact LinearMap.ext (fixes ⟨g, hs⟩)
  let e := QuotientGroup.quotientKerEquivOfSurjective b surj
  refine ⟨(QuotientGroup.lift b.ker ρ hk).comp e.symm.toMonoidHom, ?_⟩
  apply MonoidHom.ext
  intro g
  change (QuotientGroup.lift b.ker ρ hk) (e.symm (b g)) = ρ g
  rw [show b g = e (QuotientGroup.mk g) from rfl, e.symm_apply_apply]
  rfl

end Suzuki.ChartInertia
