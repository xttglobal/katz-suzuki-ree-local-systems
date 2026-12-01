/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyFinitePullbackLaws
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! The natural finite-torsor interpretation of finite constant H¹. The
torsor of a finite discrete abelian group is a finite locally constant
sheaf, hence representable by a finite étale scheme (Stacks, Tags 03AG
and 03RV). A class is zero exactly when its torsor has a section. The
comparison with pro-étale cohomology is Stacks, Section 61.19. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory AlgebraicGeometry Ladic Opposite

def FiniteHOneTorsorRepresentation (ℓ : ℕ) [Fact ℓ.Prime] : Prop :=
  ∀ (X : Scheme.{0}) (r : ℕ) (x : ((ellAdicFiniteConstantSystem X ℓ).obj (op r)).H 1),
    ∃ (Q : Scheme.{0}) (q : Q ⟶ X), IsFinite q ∧ Etale q ∧
      (x = 0 ↔ ∃ s : X ⟶ Q, s ≫ q = 𝟙 X) ∧
      ∀ (W : Scheme.{0}) (h : W ⟶ X), ellAdicFiniteCohomologyPullback h ℓ r 1 x = 0 ↔
        ∃ s : W ⟶ Q, s ≫ q = h

end Katz.FiniteCoefficients
