/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicSchemeStalkAnnihilator
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-! Nonzero different ideals become units at the original generic
localization; open chart primes over the generic point are zero. -/
@[expose] public noncomputable section
namespace Ladic
open AlgebraicGeometry TopologicalSpace
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem nonzeroIdeal_localized_at_bot_top {R : Type} [CommRing R] [IsDomain R]
    (I : Ideal R) (hI : I ≠ ⊥) (P : PrimeSpectrum R) (hP : P.asIdeal = ⊥) :
    I.map (algebraMap R (Localization.AtPrime P.asIdeal)) = ⊤ := by
  rw [← not_ne_iff, IsLocalization.map_algebraMap_ne_top_iff_disjoint P.asIdeal.primeCompl]
  change ¬ Disjoint (↑P.asIdeal)ᶜ (↑I : Set R)
  rw [Set.disjoint_compl_left_iff_subset, SetLike.coe_subset_coe, hP]
  exact fun h => hI (le_antisymm h bot_le)

theorem nativeDifferent_localized_at_bot_top {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    (P : PrimeSpectrum B) (hP : P.asIdeal = ⊥) :
    (differentIdeal A B).map (algebraMap B (Localization.AtPrime P.asIdeal)) = ⊤ :=
  nonzeroIdeal_localized_at_bot_top _ differentIdeal_ne_bot P hP

theorem openChart_prime_eq_bot_of_generic {R : CommRingCat} [IsDomain R]
    {X : Scheme} [IsIntegral X] (i : Spec R ⟶ X) [IsOpenImmersion i]
    (P : PrimeSpectrum R) (hx : i P = genericPoint X) : P.asIdeal = ⊥ := by
  have hg := genericPoint_eq_of_isOpenImmersion i
  rw [genericPoint_eq_bot_of_affine] at hg
  exact congrArg PrimeSpectrum.asIdeal (i.isOpenEmbedding.injective (hx.trans hg.symm))

end Ladic
