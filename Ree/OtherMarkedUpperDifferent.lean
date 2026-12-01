/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelZeroFiber
public import Ree.RationalCoordinateZeroFiberDifferent
public import Ree.RationalMarkedSchemeDifferent

/-! Every other point of the marked orbit lies on the complementary zero
fiber. This gives the complete marked-orbit upper scheme
differential-length profile without a supplied chart witness. -/
@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem infinityBorelAutomorphism_parameter (n : ℕ) (b : BorelGroup n) :
    infinityBorelAutomorphism n b (infinityParameter n) = infinityParameter n :=
  (infinityBorelAutomorphism n b).commutes (infinityCoordinate n)

theorem infinityBorel_zero_fiber (n : ℕ) (b : BorelGroup n) (p : infinityChart n)
    (hp : infinityParameter n ∈ p.asIdeal) :
    infinityParameter n ∈
      (Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom) p).asIdeal := by
  change infinityBorelAutomorphism n b (infinityParameter n) ∈ p.asIdeal
  rwa [infinityBorelAutomorphism_parameter]

theorem reeMarkedBigPoint_infinity_zero (n : ℕ) (u : ThreeGroup n (ReeField n)) :
    ∃ p : infinityChart n, infinityToGlued n p = reeMarkedBigPoint n u ∧
      infinityParameter n ∈ p.asIdeal := by
  obtain ⟨p, hp, hz⟩ := weylMarkedPoint_infinity_zero n
  let b := borelWild n u
  let p' : infinityChart n :=
    Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom) p
  refine ⟨p', ?_, infinityBorel_zero_fiber n b p hz⟩
  have h := congrArg (fun f : infinityChart n ⟶ gluedScheme n => f p)
    (matrixCurveAction_borel_infinity n b)
  change (matrixCurveAction n (matrixGroupBorel n b)).hom (infinityToGlued n p) =
    infinityToGlued n p' at h
  rw [hp] at h
  exact h.symm.trans (matrixCurveAction_mul_apply n (reeWildMatrix n u)
    ⟨reeWeylGL n, reeWeyl_mem n⟩ (markedPoint n)).symm

theorem reeOtherMarkedPoint_infinity_zero (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) (hne : x ≠ markedPoint n) :
    ∃ p : infinityChart n, infinityToGlued n p = x ∧ infinityParameter n ∈ p.asIdeal := by
  rw [reeMarkedOrbit_eq] at hx
  rcases Set.mem_insert_iff.mp hx with he | ⟨u, rfl⟩
  · exact False.elim (hne he)
  · exact reeMarkedBigPoint_infinity_zero n u

theorem reeOtherMarked_upper_scheme_differential_length (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) (hne : x ≠ markedPoint n) :
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n) x = (q n - 2 : ℕ) := by
  obtain ⟨p, hp, hz⟩ := reeOtherMarkedPoint_infinity_zero n x hx hne
  rw [← hp]
  exact coordinateInfinityZeroFiber_scheme_different_length n p hz

theorem reeMarkedOrbit_upper_scheme_differential_length (n : ℕ) (x : gluedScheme n)
    (hx : x ∈ reeMarkedOrbit n) :
    Ladic.schemeStalkDifferentialLength (gluedCoverMap n) x =
      if x = markedPoint n then (markedDifferentExponent n : ℕ∞) else (q n - 2 : ℕ) := by
  by_cases h : x = markedPoint n
  · rw [if_pos h, h]
    exact markedGluedCover_differential_length n
  · rw [if_neg h]
    exact reeOtherMarked_upper_scheme_differential_length n x hx h

end Ree.RationalEquationField
