/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Lisse.Reduction
import PointedLissePullback

/-!
# `CanonicalPointedRealization` is no stronger than `PointedLisseFunctoriality`

The converse of `Katz.FullLisse.pointedLisseFunctorialityOfCanonical`: the `pullbackPath` field
is the special case `Y = Y' = Spec Q`, `p = p' = f' = 𝟙` of `twoPullbacks`. So the hypothesis
R1/S1 is exactly the old one with `pullLisse`, `descendLisse` removed (proved) and
`twoPullbacks` cut down to one normal-to-normal morphism with one path.
-/

noncomputable section
namespace Katz.FullLisse
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
  [FiniteDimensional ℚ_[ℓ] E]

/-- Every `PointedLisseFunctoriality` gives a `CanonicalPointedRealization` with the same
realisation. -/
def canonicalOfPointedLisseFunctoriality (std : PointedLisseFunctoriality ℓ E) :
    CanonicalPointedRealization ℓ E where
  realization := std.realization
  pullbackPath {Q R Ω Ω'} _ _ _ _ _ _ _ _ _ _ _ _ g x z γ A B d ellR ellQ lisseA lisseB e := by
    let X := Spec (.of Q)
    let i := eqToIso (congrArg finiteEtaleGeometricFiber (Category.comp_id x))
    have both : (largeCoefficientPullback E (𝟙 X ≫ g)).obj A ≅
        (largeCoefficientPullback E (𝟙 X ≫ 𝟙 X)).obj B := by
      simpa only [Category.id_comp] using e ≪≫ ((largeCoefficientPullbackIdentityIso X E).app B).symm
    have h := std.twoPullbacks (𝟙 X) g (𝟙 X) (𝟙 X) x x x z x i i γ i A B d ellR ellQ
      lisseA lisseB both
    dsimp only [i] at h
    rw [pullbackWithPath_identity, MonoidHom.comp_id, MonoidHom.comp_id] at h
    exact h

/-- The two hypotheses are interchangeable (as propositions). -/
theorem nonempty_canonical_iff :
    Nonempty (CanonicalPointedRealization ℓ E) ↔ Nonempty (PointedLisseFunctoriality ℓ E) :=
  ⟨fun h => h.map pointedLisseFunctorialityOfCanonical,
    fun h => h.map canonicalOfPointedLisseFunctoriality⟩

end Katz.FullLisse
