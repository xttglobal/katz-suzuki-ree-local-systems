/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartHenselianReduction
import ReeCohomologyFinitePullbackLaws

/-! Gabber's affine proper-base-change theorem (Stacks, Tag 09ZI),
applied to the finite constant abelian sheaf in degree one.
The natural comparison with pro-étale cohomology is Stacks, Section 61.19,
Tag 099R. Both identifications use the geometric pullback. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic CategoryTheory AlgebraicGeometry Opposite

/-- Degree-one finite constant case of Gabber. The Henselian ideal is the
kernel of an arbitrary surjection between commutative rings. -/
def AffineHenselianFiniteHOne (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ {B D : Type} [CommRing B] [CommRing D] (q : B →+* D), Function.Surjective q →
    HenselianRing B (RingHom.ker q) → ∀ r : ℕ,
    Function.Bijective (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom q)) ℓ r 1)

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {s : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a s A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
    {ℓ : ℕ} [Fact ℓ.Prime] (gabber : AffineHenselianFiniteHOne ℓ)

include nz small gabber in
theorem boundedChartReduction_finiteHOne_bijective (r : ℕ) :
    Function.Bijective (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom
      (canonicalChartModel v c a s A D unit red model).reduce)) ℓ r 1) := by
  apply gabber
  · intro d
    exact ⟨residueSection (v := v) (c := c) (unit := unit) d,
      RingHom.congr_fun (residueSection_splits red model) d⟩
  · exact boundedChartReduction_henselian red model π nz small

end Katz.GaussChartSpecialization
