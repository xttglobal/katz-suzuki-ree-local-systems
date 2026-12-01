/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! A ring equivalence preserving the defining ideals preserves the adic
uniformities. The topologies may already be inherited from valued
fields; they need not be replaced by new topology instances. -/

@[expose] public noncomputable section
namespace Ladic
open Filter
open scoped Topology
variable {R S : Type*} [CommRing R] [CommRing S]
  [UniformSpace R] [UniformSpace S] [IsUniformAddGroup R] [IsUniformAddGroup S]

theorem adicRingHom_uniformContinuous {I : Ideal R} {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) (f : R →+* S) (hf : I.map f ≤ J) :
    UniformContinuous f :=
  uniformContinuous_of_continuousAt_zero f (by
    rw [ContinuousAt, map_zero,
      hI.hasBasis_nhds_zero.tendsto_iff hJ.hasBasis_nhds_zero]
    refine fun n _ => ⟨n, trivial, Ideal.map_le_iff_le_comap.mp ?_⟩
    simpa [Ideal.map_pow] using Ideal.pow_right_mono hf n)

def adicRingEquivUniform {I : Ideal R} {J : Ideal S}
    (hI : IsAdic I) (hJ : IsAdic J) (e : R ≃+* S)
    (he : I.map e.toRingHom = J) : R ≃ᵤ S where
  __ := e
  uniformContinuous_toFun := adicRingHom_uniformContinuous hI hJ e.toRingHom (by rw [he])
  uniformContinuous_invFun := adicRingHom_uniformContinuous hJ hI e.symm.toRingHom (by
    simp [← he])

def maximalAdicRingEquivUniform [IsLocalRing R] [IsLocalRing S]
    (hR : IsAdic (IsLocalRing.maximalIdeal R))
    (hS : IsAdic (IsLocalRing.maximalIdeal S)) (e : R ≃+* S) : R ≃ᵤ S :=
  adicRingEquivUniform hR hS e (IsLocalRing.map_ringEquiv_maximalIdeal e)

end Ladic
