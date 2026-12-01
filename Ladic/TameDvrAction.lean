/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TameLocalRigidity
public import Ladic.DvrParameterCharacter
public import Mathlib.RingTheory.IntegralDomain
public import Mathlib.Algebra.CharP.Invertible

/-! A faithful finite inertia action of invertible order on a DVR embeds
in the multiplicative group of its residue field and is therefore cyclic. -/

@[expose] public noncomputable section
namespace Ladic
open IsLocalRing
variable {R G : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Group G] [Finite G]

theorem dvrParameterCharacter_injective (ρ : G →* RingAut R) (hρ : Function.Injective ρ)
    (π : R) (hπ : Irreducible π)
    (hres : ∀ (g : G) (x : R), residue R (ρ g x) = residue R x)
    (hcard : IsUnit (Nat.card G : R)) :
    Function.Injective (dvrParameterCharacter ρ π hπ hres) := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply le_antisymm ?_ bot_le
  intro g hg
  change g = 1
  have hchar : residue R (parameterUnit π hπ (ρ g) : R) = 1 := hg
  have hdiff (x : R) : ρ g x - x ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub, hres, sub_self]
  have hπmem : π ∈ maximalIdeal R := by
    rw [hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hu : (parameterUnit π hπ (ρ g) : R) - 1 ∈ maximalIdeal R := by
    apply (residue_eq_zero_iff _).mp
    rw [map_sub, map_one, hchar, sub_self]
  have hπdiff : ρ g π - π ∈ maximalIdeal R ^ 2 := by
    rw [← parameterUnit_spec π hπ (ρ g)]
    have he : π * (parameterUnit π hπ (ρ g) : R) - π =
        π * ((parameterUnit π hπ (ρ g) : R) - 1) := by ring
    rw [he, pow_two]
    exact Ideal.mul_mem_mul hπmem hu
  have hfirst (x : R) (hx : x ∈ maximalIdeal R) : ρ g x - x ∈ maximalIdeal R ^ 2 := by
    rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hx
    obtain ⟨a, rfl⟩ := hx
    have he : ρ g (π * a) - π * a = (ρ g π - π) * ρ g a + π * (ρ g a - a) := by
      rw [map_mul]
      ring
    rw [he]
    exact (maximalIdeal R ^ 2).add_mem
      ((maximalIdeal R ^ 2).mul_mem_right _ hπdiff)
      (by simpa only [pow_two] using Ideal.mul_mem_mul hπmem (hdiff a))
  have he := localAutomorphism_eq_one_of_trivial_firstOrder (ρ g) hdiff hfirst
    (Nat.card G) hcard (by rw [← map_pow, pow_card_eq_one', map_one])
  exact hρ (he.trans (map_one ρ).symm)

theorem isCyclic_of_tame_dvr_action (ρ : G →* RingAut R) (hρ : Function.Injective ρ)
    (hres : ∀ (g : G) (x : R), residue R (ρ g x) = residue R x)
    (hcard : IsUnit (Nat.card G : R)) : IsCyclic G := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  exact isCyclic_of_injective_ringHom (dvrParameterCharacter ρ π hπ hres)
    (dvrParameterCharacter_injective ρ hρ π hπ hres hcard)

theorem isCyclic_of_primeToChar_dvr_action (p : ℕ) [CharP R p] (hp : p.Prime)
    (ρ : G →* RingAut R) (hρ : Function.Injective ρ)
    (hres : ∀ (g : G) (x : R), residue R (ρ g x) = residue R x)
    (hcard : (Nat.card G).Coprime p) : IsCyclic G :=
  isCyclic_of_tame_dvr_action ρ hρ hres
    ((CharP.isUnit_natCast_iff hp).mpr (hp.coprime_iff_not_dvd.mp hcard.symm))

end Ladic
