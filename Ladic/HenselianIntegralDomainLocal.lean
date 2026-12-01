/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianCoprimeFactorization
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

@[expose] public section
open Polynomial IsLocalRing
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Specialize a polynomial root at a prime above the maximal ideal. -/
theorem residue_eval_zero_of_aeval_zero (A : Type u) (B : Type v)
    [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    (M : Ideal B) (hM : M.comap (algebraMap A B) = maximalIdeal A)
    (b : B) (a : A) (hb : Ideal.Quotient.mk M b =
      Ideal.Quotient.mk M (algebraMap A B a))
    (p : A[X]) (hp : aeval b p = 0) :
    (p.map (residue A)).eval (residue A a) = 0 := by
  have hz := congrArg (Ideal.Quotient.mk M) hp
  change Ideal.Quotient.mk M (p.eval₂ (algebraMap A B) b) = 0 at hz
  rw [Polynomial.hom_eval₂, hb, ← RingHom.comp_apply, Polynomial.eval₂_at_apply] at hz
  have hm : p.eval a ∈ maximalIdeal A := by
    rw [← hM, Ideal.mem_comap]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hz
  simpa only [Polynomial.eval_map, Polynomial.eval₂_at_apply] using
    (residue_eq_zero_iff (p.eval a)).mpr hm

/-- The locality part of Stacks 092X. Arbitrary integral domain algebras
over a henselian local ring are local. -/
theorem henselian_integral_domain_isLocalRing (A : Type u) (B : Type v)
    [CommRing A] [HenselianLocalRing A] [CommRing B] [IsDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] : IsLocalRing B := by
  classical
  have huniq (M N : MaximalSpectrum B) : M = N := by
    apply MaximalSpectrum.ext
    by_contra hne
    have hsum := M.isMaximal.coprime_of_ne N.isMaximal hne
    obtain ⟨b, hbM, c, hcN, hbc⟩ :
        ∃ b ∈ M.asIdeal, ∃ c ∈ N.asIdeal, b + c = 1 := by
      apply Ideal.add_eq_one_iff.mp
      simpa only [Ideal.add_eq_sup, Ideal.one_eq_top] using hsum
    have hM : M.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal M.asIdeal)
    have hN : N.asIdeal.comap (algebraMap A B) = maximalIdeal A :=
      eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal N.asIdeal)
    obtain ⟨p, hp, hroot⟩ := Algebra.IsIntegral.isIntegral (R := A) b
    obtain ⟨g, hfac, hndvd⟩ :=
      (p.map (residue A)).exists_eq_pow_rootMultiplicity_mul_and_not_dvd
        (hp.map (residue A)).ne_zero 0
    simp only [map_zero, sub_zero] at hfac hndvd
    let n := (p.map (residue A)).rootMultiplicity 0
    have hg : g.Monic := (monic_X.pow n).of_mul_monic_left
      (hfac ▸ hp.map (residue A))
    have hcop : IsCoprime (X ^ n) g :=
      ((prime_X (R := ResidueField A)).irreducible.coprime_iff_not_dvd.mpr hndvd).pow_left
    obtain ⟨F, G, _, _, hpFG, _, hF, hG⟩ :=
      henselianLocal_coprime_factor_lift A p hp (X ^ n) g (monic_X.pow n) hg hfac hcop
    rw [hpFG, Polynomial.eval₂_mul, mul_eq_zero] at hroot
    rcases hroot with hrF | hrG
    · have hb : Ideal.Quotient.mk N.asIdeal b =
          Ideal.Quotient.mk N.asIdeal (algebraMap A B 1) := by
        have := congrArg (Ideal.Quotient.mk N.asIdeal) hbc
        simpa only [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hcN,
          add_zero, map_one] using this
      have hz := residue_eval_zero_of_aeval_zero A B N.asIdeal hN b 1 hb F hrF
      simp [hF] at hz
    · have hb : Ideal.Quotient.mk M.asIdeal b =
          Ideal.Quotient.mk M.asIdeal (algebraMap A B 0) := by
        simpa only [map_zero] using Ideal.Quotient.eq_zero_iff_mem.mpr hbM
      have hz := residue_eval_zero_of_aeval_zero A B M.asIdeal hM b 0 hb G hrG
      apply hndvd
      rw [X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      simpa [hG] using hz
  haveI : Subsingleton (MaximalSpectrum B) := ⟨huniq⟩
  exact IsLocalRing.of_singleton_maximalSpectrum

/-- The structure map in the locality conclusion of Stacks 092X is local. -/
theorem integral_domain_local_map (A : Type u) (B : Type v)
    [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    [Algebra A B] [Algebra.IsIntegral A B] : IsLocalHom (algebraMap A B) := by
  apply ((local_hom_TFAE _).out 4 0).mp
  exact eq_maximalIdeal (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (maximalIdeal B))

end Ladic
