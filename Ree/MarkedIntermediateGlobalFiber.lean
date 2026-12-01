/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.MarkedNormalizationOrdinaryFiber
public import Ree.MarkedNormalizationInverseFiber
public import Ree.NormalizationBothChartsCover

/-! The entire intermediate marked fiber has two points. Its intrinsic
stalk ramification indices are one and q cubed, transported from the
marked inertia orbits. No target coordinate, maximal base-prime
hypothesis or ReeData input is left to be supplied. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry
open scoped Classical

private theorem profile_of_factorizations {α β : Type*} {P : α → Prop} {Q : β → Prop}
    {C : Prop} (h : (∃ a, P a) ∨ (∃ b, Q b))
    (hP : ∀ a, P a → C) (hQ : ∀ b, Q b → C) : C :=
  h.elim (fun ⟨a, ha⟩ => hP a ha) (fun ⟨b, hb⟩ => hQ b hb)

theorem reeMarkedIntermediateFiber_profile_exists (n : ℕ) :
    ∃ E : ReeInertiaCosetOrbits n (markedGeometricPoint n) ≃ ReeMarkedIntermediateFiber n,
      ∀ x, Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) (E x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) :=
  profile_of_factorizations
    (reeQuotientNormalization_fieldPoint_factors n (markedGeometricPoint n))
    (reeMarkedOrdinaryFiber_profile n) (reeMarkedInverseFiber_profile n)

def reeMarkedIntermediateFiberOrbitEquiv (n : ℕ) :
    ReeInertiaCosetOrbits n (markedGeometricPoint n) ≃ ReeMarkedIntermediateFiber n :=
  (reeMarkedIntermediateFiber_profile_exists n).choose

theorem reeMarkedIntermediateFiberOrbitEquiv_index (n : ℕ)
    (x : ReeInertiaCosetOrbits n (markedGeometricPoint n)) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeMarkedIntermediateFiberOrbitEquiv n x).val =
        Nat.card (MulAction.orbitRel.Quotient.orbit x) :=
  (reeMarkedIntermediateFiber_profile_exists n).choose_spec x

def reeMarkedIntermediateFiberBoolEquiv (n : ℕ) : ReeMarkedIntermediateFiber n ≃ Bool :=
  (reeMarkedIntermediateFiberOrbitEquiv n).symm.trans (reeMarkedGeometricOrbitBoolEquiv n)

theorem reeMarkedIntermediateFiber_card (n : ℕ) : Nat.card (ReeMarkedIntermediateFiber n) = 2 := by
  rw [Nat.card_congr (reeMarkedIntermediateFiberBoolEquiv n)]
  simp

theorem reeMarkedIntermediateFiber_coset_index (n : ℕ) (c : ReeBorelCosets n) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n)
      (reeMarkedIntermediateFiberOrbitEquiv n (Quotient.mk _ c)).val =
        if c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n) then 1 else q n ^ 3 :=
  (reeMarkedIntermediateFiberOrbitEquiv_index n (Quotient.mk _ c)).trans
    (reeMarkedGeometric_coset_orbit_length n c)

theorem reeMarkedIntermediateFiber_ramification_indices (n : ℕ) (z : ReeMarkedIntermediateFiber n) :
    Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = 1 ∨
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) z.val = q n ^ 3 := by
  obtain ⟨x, rfl⟩ := (reeMarkedIntermediateFiberOrbitEquiv n).surjective z
  induction x using Quotient.inductionOn with
  | h c =>
    have he := reeMarkedIntermediateFiber_coset_index n c
    by_cases hc : c = ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
    · exact Or.inl (he.trans (if_pos hc))
    · exact Or.inr (he.trans (if_neg hc))

theorem reeMarkedIntermediateFiber_distinct_indices (n : ℕ) :
    ∃ a b : ReeMarkedIntermediateFiber n, a ≠ b ∧
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) a.val = 1 ∧
      Ladic.schemeStalkRamificationIndex (reeIntermediateCurve n) b.val = q n ^ 3 := by
  let a := reeMarkedIntermediateFiberOrbitEquiv n
    (Quotient.mk _ ((1 : ReeMatrixGroup n) : ReeBorelCosets n))
  let b := reeMarkedIntermediateFiberOrbitEquiv n
    (Quotient.mk _ ((matrixGroupWeyl n : ReeMatrixGroup n) : ReeBorelCosets n))
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro he
    have h := Quotient.exact ((reeMarkedIntermediateFiberOrbitEquiv n).injective he)
    change MulAction.orbitRel (reeGeometricStabilizer n (markedGeometricPoint n))
      (ReeBorelCosets n) ((1 : ReeMatrixGroup n) : ReeBorelCosets n)
        ((matrixGroupWeyl n : ReeMatrixGroup n) : ReeBorelCosets n) at h
    rw [reeMarkedGeometricStabilizer_eq, reeBorelRange_coset_orbitRel_iff] at h
    exact matrixMarkedCosets_weyl_ne_one n (h.mp rfl)
  · exact (reeMarkedIntermediateFiber_coset_index n ((1 : ReeMatrixGroup n) : ReeBorelCosets n)).trans
      (if_pos rfl)
  · exact (reeMarkedIntermediateFiber_coset_index n
      ((matrixGroupWeyl n : ReeMatrixGroup n) : ReeBorelCosets n)).trans
        (if_neg (matrixMarkedCosets_weyl_ne_one n))

end Ree.RationalEquationField
