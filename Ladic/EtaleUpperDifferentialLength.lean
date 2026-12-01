/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.KaehlerUnramifiedBase
public import Mathlib.RingTheory.Etale.Kaehler
public import Mathlib.RingTheory.Smooth.Fiber
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RamificationInertia.Ramification

/-! Original differential lengths in a finite flat integral tower with
upper index one. The upper single-prime localization is never assumed
finite. Its formal etaleness follows from the global finite presentation
and flatness with perfect contracted residue. -/
@[expose] public noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
set_option backward.isDefEq.respectTransparency false

theorem specDifferentialLength_eq_globalBase {A B : Type}
    [CommRing A] [CommRing B] [Algebra A B] (Q : PrimeSpectrum B) :
    schemeStalkDifferentialLength (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q =
      Module.length (Localization.AtPrime Q.asIdeal) Ω[(Localization.AtPrime Q.asIdeal)⁄A] := by
  rw [schemeStalkDifferentialLength_Spec]
  let P := Q.asIdeal.under A
  letI := Localization.AtPrime.algebraOfLiesOver P Q.asIdeal
  change Module.length (Localization.AtPrime Q.asIdeal)
    Ω[(Localization.AtPrime Q.asIdeal)⁄(Localization.AtPrime P)] = _
  exact (kaehlerUnramifiedBaseEquiv A (Localization.AtPrime P)
    (Localization.AtPrime Q.asIdeal)).symm.length_eq

theorem localizedKaehlerLength_eq_of_upper_index_one {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra.FinitePresentation B C] [Module.Flat B C] [Algebra.IsIntegral B C]
    (Q : Ideal C) [Q.IsPrime] [PerfectField (Q.under B).ResidueField]
    (he : Q.ramificationIdx B = 1) :
    Module.length (Localization.AtPrime Q) Ω[(Localization.AtPrime Q)⁄A] =
      Module.length (Localization.AtPrime (Q.under B)) Ω[(Localization.AtPrime (Q.under B))⁄A] := by
  let P := Q.under B
  let Bp := Localization.AtPrime P
  let Cq := Localization.AtPrime Q
  letI := Localization.AtPrime.algebraOfLiesOver P Q
  haveI : Algebra.IsUnramifiedAt B Q := (Ideal.ramificationIdx_eq_one_iff (q := Q) (R := B)).mp he
  haveI : Algebra.IsEtaleAt B Q := Algebra.IsEtaleAt.of_isUnramifiedAt_of_flat Q
  haveI : Algebra.FormallyEtale Bp Cq := Algebra.FormallyEtale.localization_base P.primeCompl
  haveI : Module.Flat B Cq := Module.Flat.trans B C Cq
  haveI : Module.Flat Bp Cq :=
    (Module.flat_iff_of_isLocalization Bp P.primeCompl Cq).mpr inferInstance
  have hfiber : Module.length Cq (Cq ⧸ P.map (algebraMap B Cq)) = 1 := by
    rw [Ideal.ramificationIdx_def, ENat.toNat_eq_iff_eq_coe, Nat.cast_one] at he
    exact he
  rw [← (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale A Bp Cq).length_eq,
    IsLocalRing.length_baseChange, ← IsLocalization.AtPrime.map_eq_maximalIdeal P Bp,
    Ideal.map_map, ← IsScalarTower.algebraMap_eq, hfiber, mul_one]

theorem specDifferentialLength_eq_of_upper_index_one {A B C : Type}
    [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] [Algebra B C] [IsScalarTower A B C]
    [Algebra.FinitePresentation B C] [Module.Flat B C] [Algebra.IsIntegral B C]
    (Q : PrimeSpectrum C) [PerfectField (Q.asIdeal.under B).ResidueField]
    (he : Q.asIdeal.ramificationIdx B = 1) :
    schemeStalkDifferentialLength (Spec.map (CommRingCat.ofHom (algebraMap A C))) Q =
      schemeStalkDifferentialLength (Spec.map (CommRingCat.ofHom (algebraMap A B)))
        (PrimeSpectrum.comap (algebraMap B C) Q) := by
  rw [specDifferentialLength_eq_globalBase, specDifferentialLength_eq_globalBase]
  exact localizedKaehlerLength_eq_of_upper_index_one Q.asIdeal he

end Ladic
