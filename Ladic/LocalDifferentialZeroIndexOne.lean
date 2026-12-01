/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.KaehlerUnramifiedBase
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Vanishing of the affine stalk differential is equivalent to index one
under the essential finite type, integral and perfect contracted residue
hypotheses. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false

theorem localMapDifferentialLength_zero_iff_index_one {R S : Type}
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.IsIntegral R S]
    (Q : Ideal S) [Q.IsPrime] [PerfectField (Q.under R).ResidueField] :
    Module.length (Localization.AtPrime Q)
      (CommRingCat.KaehlerDifferential (CommRingCat.ofHom
        (Localization.localRingHom (Q.under R) Q (algebraMap R S) rfl))) = 0 ↔
      Q.ramificationIdx R = 1 := by
  let P := Q.under R
  let Rp := Localization.AtPrime P
  let Sq := Localization.AtPrime Q
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  have he := (kaehlerUnramifiedBaseEquiv R Rp Sq).length_eq
  have hz : Module.length Sq Ω[Sq⁄Rp] = 0 ↔ Algebra.IsUnramifiedAt R Q := by
    constructor
    · intro h
      haveI : Algebra.FormallyUnramified Rp Sq := ⟨Module.length_eq_zero_iff.mp h⟩
      exact Algebra.FormallyUnramified.comp R Rp Sq
    · intro h
      letI : Algebra.IsUnramifiedAt R Q := h
      haveI : Algebra.FormallyUnramified Rp Sq := Algebra.FormallyUnramified.of_restrictScalars R Rp Sq
      exact Module.length_eq_zero
  change Module.length Sq Ω[Sq⁄Rp] = 0 ↔ _
  exact hz.trans (Ideal.ramificationIdx_eq_one_iff (q := Q) (R := R)).symm

theorem specDifferentialLength_zero_iff_index_one {R S : Type}
    [CommRing R] [CommRing S] [Algebra R S]
    [Algebra.EssFiniteType R S] [Algebra.IsIntegral R S]
    (Q : PrimeSpectrum S) [PerfectField (Q.asIdeal.under R).ResidueField] :
    schemeStalkDifferentialLength (Spec.map (CommRingCat.ofHom (algebraMap R S))) Q = 0 ↔
      Q.asIdeal.ramificationIdx R = 1 := by
  rw [schemeStalkDifferentialLength_Spec]
  exact localMapDifferentialLength_zero_iff_index_one Q.asIdeal

end Ladic
