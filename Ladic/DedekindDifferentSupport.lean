/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Trace-dual differents: fraction-field model transport, closed-prime
support and a ramification lower bound. -/

@[expose] public noncomputable section
namespace Ladic
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsDomain A] [IsDomain B] [Module.IsTorsionFree A B]

theorem fractionRing_separable_of_models (K L : Type*) [Field K] [Field L]
    [Algebra A K] [Algebra B L] [Algebra K L] [Algebra A L]
    [IsScalarTower A K L] [IsScalarTower A B L]
    [IsFractionRing A K] [IsFractionRing B L] [Algebra.IsSeparable K L] :
    Algebra.IsSeparable (FractionRing A) (FractionRing B) := by
  exact (Algebra.IsSeparable.iff_of_equiv_equiv
    (FractionRing.algEquiv A K).toRingEquiv (FractionRing.algEquiv B L).toRingEquiv
    (by
      ext x
      exact IsFractionRing.algEquiv_commutes
        (FractionRing.algEquiv A K) (FractionRing.algEquiv B L) x)).mpr inferInstance

variable [IsDedekindDomain A] [IsDedekindDomain B] [Module.Finite A B]
  [Algebra.IsSeparable (FractionRing A) (FractionRing B)]

theorem closedPrime_unramified_iff_index_one (p : Ideal A) [p.IsPrime]
    [PerfectField p.ResidueField] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    Algebra.IsUnramifiedAt A Q ↔ Q.ramificationIdx A = 1 := by
  have hu : Q.under A = p := Ideal.LiesOver.over
  letI : PerfectField (Q.under A).ResidueField :=
    hu.symm ▸ (inferInstance : PerfectField p.ResidueField)
  exact Ideal.ramificationIdx_eq_one_iff.symm

theorem closedPrime_not_dvd_different_iff_index_one (p : Ideal A) [p.IsPrime]
    [PerfectField p.ResidueField] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    ¬ Q ∣ differentIdeal A B ↔ Q.ramificationIdx A = 1 :=
  not_dvd_differentIdeal_iff.trans (closedPrime_unramified_iff_index_one p Q)

theorem closedPrime_dvd_different_iff_index_ne_one (p : Ideal A) [p.IsPrime]
    [PerfectField p.ResidueField] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    Q ∣ differentIdeal A B ↔ Q.ramificationIdx A ≠ 1 := by
  classical
  simpa only [not_not] using not_congr (closedPrime_not_dvd_different_iff_index_one p Q)

theorem closedPrime_localized_different_top_iff_index_one (p : Ideal A) [p.IsPrime]
    [PerfectField p.ResidueField] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)) = ⊤ ↔
      Q.ramificationIdx A = 1 := by
  have hloc : (differentIdeal A B).map (algebraMap B (Localization.AtPrime Q)) = ⊤ ↔
      ¬ Q ∣ differentIdeal A B := by
    rw [← not_ne_iff, IsLocalization.map_algebraMap_ne_top_iff_disjoint Q.primeCompl,
      Ideal.dvd_iff_le]
    change ¬ Disjoint (↑Q)ᶜ (↑(differentIdeal A B) : Set B) ↔ ¬ differentIdeal A B ≤ Q
    rw [Set.disjoint_compl_left_iff_subset, SetLike.coe_subset_coe]
  exact hloc.trans (closedPrime_not_dvd_different_iff_index_one p Q)

theorem closedPrime_index_sub_one_dvd_different (p : Ideal A) [p.IsMaximal]
    (hp : p ≠ ⊥) (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] :
    Q ^ (Q.ramificationIdx A - 1) ∣ differentIdeal A B := by
  apply pow_sub_one_dvd_differentIdeal A Q (Q.ramificationIdx A) hp
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx p Q hp, Ideal.dvd_iff_le]
  exact Ideal.le_pow_ramificationIdx'

end Ladic
