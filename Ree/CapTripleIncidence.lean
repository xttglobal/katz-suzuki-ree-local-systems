/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CapMoments

@[expose] public noncomputable section

/-! # Double counting incidences through the standard cap pair -/

namespace Ree

open scoped BigOperators Classical

noncomputable local instance capTripleIndexFintype (n : ℕ) : Fintype (MatrixCosetIndex n) :=
  Fintype.ofFinite _
noncomputable local instance capTripleQuadricFintype (n : ℕ) :
    Fintype (QuadricProjective (ReeField n)) := Fintype.ofFinite _

noncomputable def reeCapTripleCount (n : ℕ) (i : MatrixCosetIndex n) : ℤ :=
  Nat.card {p : QuadricProjective (ReeField n) //
    reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) ∧ reeCapPerpendicular n p i}

theorem reeCapTripleCount_eq_sum (n : ℕ) (i : MatrixCosetIndex n) :
    reeCapTripleCount n i = ∑ p : QuadricProjective (ReeField n),
      if reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) ∧
        reeCapPerpendicular n p i then (1 : ℤ) else 0 := by
  simp only [reeCapTripleCount,Finset.sum_boole,← Fintype.card_subtype,← Nat.card_eq_fintype_card]

theorem reeCapTripleCount_none (n : ℕ) :
    reeCapTripleCount n none = ((q n : ℤ)+1)*((q n : ℤ)^2+1) := by
  rw [reeCapTripleCount_eq_sum]
  have he (P Q : Prop) : (P ∧ Q ∧ P) ↔ (P ∧ Q) := by tauto
  simp_rw [he]
  exact reeCap_pair_perp_indicator_sum n none (some 1) (by simp)

theorem reeCapTripleCount_one (n : ℕ) :
    reeCapTripleCount n (some 1) = ((q n : ℤ)+1)*((q n : ℤ)^2+1) := by
  rw [reeCapTripleCount_eq_sum]
  simp only [and_self]
  exact reeCap_pair_perp_indicator_sum n none (some 1) (by simp)

theorem reeCapTripleCount_some (n : ℕ) [Fintype (ReeField n)]
    (u : ThreeGroup n (ReeField n)) (hu : u ≠ 1) :
    reeCapTripleCount n (some u) = (q n : ℤ)^2+q n+1+(q n : ℤ)*quadraticHeckeCoefficient n u :=
  reeCap_triple_perp_card n u hu

theorem reeCapTripleCount_sum (n : ℕ) :
    (∑ i : MatrixCosetIndex n, reeCapTripleCount n i) =
      (((q n : ℤ)+1)*((q n : ℤ)^2+1))*((q n : ℤ)^2+1) := by
  simp_rw [reeCapTripleCount_eq_sum]
  rw [Finset.sum_comm]
  have he (p : QuadricProjective (ReeField n)) :
      (∑ i : MatrixCosetIndex n,
        if reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) ∧
          reeCapPerpendicular n p i then (1 : ℤ) else 0) =
      (if reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) then (1 : ℤ) else 0)*
        ((q n : ℤ)^2+1) := by
    by_cases hp : reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1)
    · have ho := reeCap_common_perp_outside n none (some 1) (by simp) p hp.1 hp.2
      have ht := reeCap_outside_incidence n p ho
      simpa only [hp.1,hp.2,true_and,ite_true,one_mul,incidenceRow] using ht
    · have hi (i : MatrixCosetIndex n) :
          ¬ (reeCapPerpendicular n p none ∧ reeCapPerpendicular n p (some 1) ∧
            reeCapPerpendicular n p i) := fun h => hp ⟨h.1,h.2.1⟩
      simp only [if_neg (hi _),Finset.sum_const_zero,if_neg hp,zero_mul]
  simp_rw [he]
  rw [← Finset.sum_mul,reeCap_pair_perp_indicator_sum n none (some 1) (by simp)]

end Ree
