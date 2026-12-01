/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianPairWLocal
public import Ladic.ReducedZeroFlat

@[expose] public section
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type*) [CommRing R]

/-- The ideal of the maximal-point locus is the Jacobson radical. -/
theorem vanishingIdeal_maximals :
    PrimeSpectrum.vanishingIdeal {x : PrimeSpectrum R | x.asIdeal.IsMaximal} =
      Ideal.jacobson (⊥ : Ideal R) := by
  ext r
  rw [PrimeSpectrum.mem_vanishingIdeal, Ideal.jacobson, Submodule.mem_sInf]
  constructor
  · intro h m hm
    exact h ⟨m, hm.2.isPrime⟩ hm.2
  · intro h x hx
    exact h x.asIdeal ⟨bot_le, hx⟩

/-- If the maximal-point locus is closed, the Jacobson radical cuts it out exactly. -/
theorem zeroLocus_jacobson_of_closed_maximals
    (h : IsClosed {x : PrimeSpectrum R | x.asIdeal.IsMaximal}) :
    PrimeSpectrum.zeroLocus (Ideal.jacobson (⊥ : Ideal R) : Set R) =
      {x : PrimeSpectrum R | x.asIdeal.IsMaximal} := by
  rw [← vanishingIdeal_maximals R, PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure, h.closure_eq]

/-- The Jacobson quotient of a ring with closed maximal-point locus is zero-dimensional. -/
theorem jacobson_quotient_krullDimLE_zero
    (h : IsClosed {x : PrimeSpectrum R | x.asIdeal.IsMaximal}) :
    Ring.KrullDimLE 0 (R ⧸ Ideal.jacobson (⊥ : Ideal R)) := by
  let J := Ideal.jacobson (⊥ : Ideal R)
  apply Ring.KrullDimLE.mk₀
  intro p hp
  haveI := hp
  let x : PrimeSpectrum (R ⧸ J) := ⟨p, hp⟩
  have hm : (PrimeSpectrum.comap (Ideal.Quotient.mk J) x).asIdeal.IsMaximal := by
    change PrimeSpectrum.comap (Ideal.Quotient.mk J) x ∈
      {y : PrimeSpectrum R | y.asIdeal.IsMaximal}
    rw [← zeroLocus_jacobson_of_closed_maximals R h]
    exact fun a ha => by
      change Ideal.Quotient.mk J a ∈ p
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
      exact p.zero_mem
  change (p.comap (Ideal.Quotient.mk J)).IsMaximal at hm
  haveI := hm
  have hk : RingHom.ker (Ideal.Quotient.mk J) ≤ p.comap (Ideal.Quotient.mk J) :=
    Ideal.ker_le_comap _
  have hh := Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hk
  simpa only [Ideal.map_comap_of_surjective _ Ideal.Quotient.mk_surjective] using hh

/-- The Jacobson quotient of any commutative ring is reduced. -/
theorem jacobson_quotient_isReduced : IsReduced (R ⧸ Ideal.jacobson (⊥ : Ideal R)) := by
  apply (RingHom.ker_isRadical_iff_reduced_of_surjective
    (f := Ideal.Quotient.mk (Ideal.jacobson (⊥ : Ideal R))) Ideal.Quotient.mk_surjective).mp
  simpa only [Ideal.mk_ker] using Ideal.isRadical_jacobson (⊥ : Ideal R)

/-- Bhatt–Scholze Lemma 2.2.3: every module over the Jacobson quotient
of a w-local ring is flat. -/
theorem wLocal_jacobson_quotient_flat (h : IsWLocalRing R)
    (M : Type*) [AddCommGroup M] [Module (R ⧸ Ideal.jacobson (⊥ : Ideal R)) M] :
    Module.Flat (R ⧸ Ideal.jacobson (⊥ : Ideal R)) M := by
  haveI := jacobson_quotient_isReduced R
  haveI := jacobson_quotient_krullDimLE_zero R h.1
  exact reduced_zero_flat _ M

end Ladic
