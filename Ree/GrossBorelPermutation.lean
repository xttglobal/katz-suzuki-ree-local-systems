/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossPermutationRamification

/-! The Borel permutation representation has a two-dimensional invariant
space. Its orbit quotient is Bool, by the geometric singleton and
complement criterion exported through MatrixMarkedPermutationFacts. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField

instance (priority := low) reeBorelCosetAction (n : ℕ) : MulAction (BorelGroup n) (MatrixMarkedCosets n) :=
  MulAction.compHom (MatrixMarkedCosets n) (matrixGroupBorel n)

def reeBorelPermutation (n : ℕ) :
    Representation ℚ (BorelGroup n) (MatrixMarkedCosets n → ℚ) :=
  Ladic.permutationFunctions ℚ (BorelGroup n) (MatrixMarkedCosets n)

theorem reeLowerPermutation_borel_restrict (n i : ℕ) :
    reeLowerPermutation n i =
      (reeBorelPermutation n).comp (markedLowerRamificationGroup n i).subtype := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro f
  funext x
  rfl

theorem reeBorelCosets_orbitRel_iff (n : ℕ) (c d : MatrixMarkedCosets n) :
    MulAction.orbitRel (BorelGroup n) (MatrixMarkedCosets n) c d ↔
      (c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) ↔
        d = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n)) :=
  (matrixMarkedCosets_borel_orbit_iff n d c).trans ⟨Iff.symm, Iff.symm⟩

def reeBorelOrbitFlag (n : ℕ) :
    Quotient (MulAction.orbitRel (BorelGroup n) (MatrixMarkedCosets n)) → Bool := by
  classical
  exact Quotient.lift (fun c => decide (c = ((1 : ReeMatrixGroup n) : MatrixMarkedCosets n)))
    (fun c d h => decide_eq_decide.mpr ((reeBorelCosets_orbitRel_iff n c d).mp h))

theorem reeBorelOrbitFlag_bijective (n : ℕ) : Function.Bijective (reeBorelOrbitFlag n) := by
  classical
  constructor
  · intro x y he
    induction x using Quotient.inductionOn' with | _ c
    induction y using Quotient.inductionOn' with | _ d
    exact Quotient.sound' ((reeBorelCosets_orbitRel_iff n c d).mpr (decide_eq_decide.mp he))
  · intro b
    cases b with
    | false =>
      refine ⟨⟦((matrixGroupWeyl n : ReeMatrixGroup n) : MatrixMarkedCosets n)⟧, ?_⟩
      change decide (((matrixGroupWeyl n : ReeMatrixGroup n) : MatrixMarkedCosets n) =
        (1 : ReeMatrixGroup n)) = false
      simp only [matrixMarkedCosets_weyl_ne_one, decide_false]
    | true =>
      refine ⟨⟦((1 : ReeMatrixGroup n) : MatrixMarkedCosets n)⟧, ?_⟩
      change decide (((1 : ReeMatrixGroup n) : MatrixMarkedCosets n) = (1 : ReeMatrixGroup n)) = true
      simp only [decide_true]

theorem reeBorelPermutation_invariants_finrank (n : ℕ) :
    Module.finrank ℚ (reeBorelPermutation n).invariants = 2 := by
  rw [reeBorelPermutation, Ladic.permutationFunctions_invariants_finrank,
    Nat.card_congr (Equiv.ofBijective (reeBorelOrbitFlag n) (reeBorelOrbitFlag_bijective n))]
  simp

theorem reeMarkedPermutation_finrank (n : ℕ) :
    Module.finrank ℚ (MatrixMarkedCosets n → ℚ) = q n ^ 3 + 1 := by
  letI := Fintype.ofFinite (MatrixMarkedCosets n)
  rw [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card, matrixMarkedCosets_card]

end Ree.RationalEquationField
