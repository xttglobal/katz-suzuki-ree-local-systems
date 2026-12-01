/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeResidueFiniteCompactLift
import AlgebraicChartFiniteRestriction

/-! Transport of the finite diagram in Mieda, proof of Theorem 2.8,
with identity map of special fibres. The two comparison isomorphisms
have different domains. The compact class is sent into the ambient
group by extension by zero before restriction to the charts. -/

noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory AlgebraicGeometry Ladic Katz.FiniteCoefficients
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {I : Type} {D T : I → Scheme.{0}} {Y P X : Scheme.{0}}
    (js : X ⟶ Y) [Mono js] (ds : ∀ i, D i ⟶ Y)
    (s : ∀ i, T i ⟶ D i) (g : ∀ i, T i ⟶ P)
    (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)

/-- Evaluation of the ordinary specialization in the scheme coordinates. -/
def finiteChartPullback (s : ∀ i, T i ⟶ D i) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ) :
    schemeChartLevel D ℓ r →+ schemeChartLevel T ℓ r :=
  AddMonoidHom.pi fun i => (ellAdicFiniteCohomologyPullback (s i) ℓ r 1).comp (Pi.evalAddMonoidHom _ i)

theorem finiteChartPullback_comp (x : ellAdicFiniteHOne Y ℓ r) :
    finiteChartPullback s ℓ r (schemeChartRestriction ds ℓ r x) =
      schemeChartRestriction (fun i => s i ≫ ds i) ℓ r x := by
  funext i
  exact (ellAdicFiniteHOnePullback_comp (s i) (ds i) ℓ r x).symm

/-- The finite-level outer rectangle, after identifying proper compact
and ordinary ambient cohomology. The hypotheses are the chart and
proper comparison squares, the inverse ordinary smooth specialization,
and Mieda's identity on a supported class. -/
theorem finiteImageOfMiedaDiagram
    {V Z W : Type*} [AddCommGroup V] [AddCommGroup Z] [AddCommGroup W]
    (hansen : schemeChartLevel T ℓ r ≃+ V) (huber : ellAdicFiniteHOne P ℓ r ≃+ Z)
    (restrict : Z →+ V) (cosp : V →+ schemeChartLevel D ℓ r)
    (spc : finiteCompactClass js ℓ r →+ W) (extend : W →+ Z)
    (generic : ∀ y, restrict (huber y) = hansen (schemeChartRestriction g ℓ r y))
    (smooth : Function.Injective cosp)
    (special : ∀ z, cosp (hansen (finiteChartPullback s ℓ r z)) = z)
    (mieda : ∀ z, cosp (restrict (extend (spc z))) =
      schemeChartRestriction ds ℓ r (finiteCompactToNative js ℓ r z))
    (lift : Function.Surjective (finiteCompactToNative js ℓ r)) :
    ∀ x, ∃ y, schemeChartRestriction g ℓ r y =
      schemeChartRestriction (fun i => s i ≫ ds i) ℓ r x := by
  intro x
  obtain ⟨z,rfl⟩ := lift x
  let y := huber.symm (extend (spc z))
  refine ⟨y,hansen.injective (smooth ?_)⟩
  rw [← finiteChartPullback_comp, special, ← generic, AddEquiv.apply_symm_apply]
  exact mieda z

end Katz.AnalyticSite
