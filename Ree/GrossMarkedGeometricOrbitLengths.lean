/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelPermutation
public import Ree.GrossGeometricInertia
public import Ree.GrossTameInertiaDegree
public import Ladic.OrbitLengthTransport
public import Mathlib.Data.Set.Card

/-! The marked geometric stabilizer is the Borel image. Its two orbits
on the Borel cosets have lengths one and q cubed. This computes the
geometric permutation profile, before identifying every point of the
global intermediate marked fiber. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical

 theorem reeMarkedGeometricStabilizer_eq (n : ℕ) :
    reeGeometricStabilizer n (markedGeometricPoint n) = (matrixGroupBorel n).range := by
  ext g
  exact matrixCurveAction_fixes_markedGeometricPoint_iff n g

 theorem reeBorelRange_coset_orbitRel_iff (n : ℕ) (c d : ReeBorelCosets n) :
    MulAction.orbitRel (matrixGroupBorel n).range (ReeBorelCosets n) c d ↔
      (c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n) ↔
        d = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  have h : (∃ g : (matrixGroupBorel n).range, g • d = c) ↔
      (∃ b : BorelGroup n, matrixGroupBorel n b • d = c) := by
    constructor
    · rintro ⟨⟨g, b, rfl⟩, hg⟩
      exact ⟨b, hg⟩
    · rintro ⟨b, hb⟩
      exact ⟨⟨matrixGroupBorel n b, ⟨b, rfl⟩⟩, hb⟩
  exact h.trans ((matrixMarkedCosets_borel_orbit_iff n d c).trans ⟨Iff.symm, Iff.symm⟩)

 theorem reeBorelRange_coset_orbit_one (n : ℕ) :
    MulAction.orbit (matrixGroupBorel n).range
      ((1 : ReeMatrixGroup n) : ReeBorelCosets n) =
        {((1 : ReeMatrixGroup n) : ReeBorelCosets n)} := by
  ext c
  rw [← MulAction.orbitRel_apply, reeBorelRange_coset_orbitRel_iff]
  simp only [iff_true, Set.mem_singleton_iff]

 theorem reeBorelRange_coset_orbit_complement (n : ℕ) (c : ReeBorelCosets n)
    (hc : c ≠ ((1 : ReeMatrixGroup n) : ReeBorelCosets n)) :
    MulAction.orbit (matrixGroupBorel n).range c =
      {((1 : ReeMatrixGroup n) : ReeBorelCosets n)}ᶜ := by
  ext d
  rw [← MulAction.orbitRel_apply, reeBorelRange_coset_orbitRel_iff]
  simp only [hc, iff_false, Set.mem_compl_iff, Set.mem_singleton_iff]

 theorem reeBorelRange_coset_orbit_length (n : ℕ) (c : ReeBorelCosets n) :
    Nat.card (MulAction.orbit (matrixGroupBorel n).range c) =
      if c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n) then 1 else q n ^ 3 := by
  classical
  by_cases hc : c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
  · rw [if_pos hc, hc, reeBorelRange_coset_orbit_one]
    change ({((1 : ReeMatrixGroup n) : ReeBorelCosets n)} : Set (ReeBorelCosets n)).ncard = 1
    exact Set.ncard_singleton _
  · rw [if_neg hc, reeBorelRange_coset_orbit_complement n c hc]
    change ({((1 : ReeMatrixGroup n) : ReeBorelCosets n)}ᶜ : Set (ReeBorelCosets n)).ncard = _
    rw [Set.ncard_compl, reeBorelCosets_card, Set.ncard_singleton, Nat.add_sub_cancel]

 theorem reeMarkedGeometric_coset_orbit_length (n : ℕ) (c : ReeBorelCosets n) :
    Nat.card (MulAction.orbit (reeGeometricStabilizer n (markedGeometricPoint n)) c) =
      if c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n) then 1 else q n ^ 3 := by
  rw [reeMarkedGeometricStabilizer_eq]
  exact reeBorelRange_coset_orbit_length n c

 def reeMarkedGeometricOrbitBoolEquiv (n : ℕ) :
    ReeInertiaCosetOrbits n (markedGeometricPoint n) ≃ Bool :=
  (Ladic.subgroupOrbitQuotientCongr _ _ (reeMarkedGeometricStabilizer_eq n)).trans
    ((Quotient.congrRight
      (fun c d => (reeBorelRange_coset_orbitRel_iff n c d).trans
        (reeBorelCosets_orbitRel_iff n c d).symm)).trans
      (Equiv.ofBijective (reeBorelOrbitFlag n) (reeBorelOrbitFlag_bijective n)))

 theorem reeMarkedGeometric_coset_orbit_count (n : ℕ) :
    Nat.card (ReeInertiaCosetOrbits n (markedGeometricPoint n)) = 2 := by
  rw [Nat.card_congr (reeMarkedGeometricOrbitBoolEquiv n)]
  simp

end Ree.RationalEquationField
