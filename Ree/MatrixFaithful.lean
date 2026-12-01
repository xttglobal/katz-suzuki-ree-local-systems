/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MatrixSimple
public import Mathlib.RepresentationTheory.Basic

@[expose] public noncomputable section

namespace Ree

/-- A homomorphism from the concrete simple Ree group is injective if nontrivial. -/
theorem matrixGroup_injective_of_ne_one (n : ℕ) (hn : 1 ≤ n)
    {M : Type*} [Group M] (φ : ReeMatrixGroup n →* M)
    {g : ReeMatrixGroup n} (hg : φ g ≠ 1) : Function.Injective φ := by
  letI := matrixGroup_isSimple n hn
  rw [← MonoidHom.ker_eq_bot_iff]
  rcases (inferInstance : φ.ker.Normal).eq_bot_or_eq_top with h | h
  · exact h
  · exact False.elim (hg (show g ∈ φ.ker by rw [h]; trivial))

theorem matrixGroup_representation_injective (n : ℕ) (hn : 1 ≤ n)
    {E V : Type} [Field E] [AddCommGroup V] [Module E V]
    (ρ : Representation E (ReeMatrixGroup n) V)
    {g : ReeMatrixGroup n} (hg : ρ g ≠ 1) : Function.Injective ρ := by
  have hi := matrixGroup_injective_of_ne_one n hn ρ.toHomUnits
    (g := g) (fun h => hg (congrArg Units.val h))
  intro x y hxy
  exact hi (Units.ext hxy)

end Ree
