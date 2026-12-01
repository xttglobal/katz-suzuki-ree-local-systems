/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FaithfullyFlatEpi
public import Ladic.FlatSurjectionDense

@[expose] public section
open TensorProduct
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.WeaklyEtale R S]

/-- The terminal diagonal argument in Olivier's proof. The geometric
fiber argument still has to establish the explicit density hypothesis. -/
theorem weaklyEtale_bijective_of_dense_diagonal [Module.FaithfullyFlat R S]
    (h : DenseRange (PrimeSpectrum.comap
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom)) :
    Function.Bijective (algebraMap R S) := by
  apply faithfullyFlat_bijective_of_diagonal_injective R S
  exact (flatSurjection_bijective_of_denseSpec _
    (Algebra.WeaklyEtale.flat_lmul' R S)
    (fun s => ⟨s ⊗ₜ[R] 1, by simp⟩) h).injective

/-- For faithfully flat weakly étale algebras, diagonal density is
equivalent to being an isomorphism. No finiteness assumptions are used. -/
theorem weaklyEtale_bijective_iff_dense_diagonal [Module.FaithfullyFlat R S] :
    Function.Bijective (algebraMap R S) ↔
      DenseRange (PrimeSpectrum.comap
        (Algebra.TensorProduct.lmul' R (S := S)).toRingHom) := by
  refine ⟨fun h => ?_, weaklyEtale_bijective_of_dense_diagonal R S⟩
  haveI := Algebra.isEpi_of_surjective_algebraMap R S h.surjective
  apply (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
  have hi : Function.Injective (Algebra.TensorProduct.lmul' R (S := S)) :=
    Algebra.IsEpi.injective_lift_mul
  rw [(RingHom.injective_iff_ker_eq_bot
    (Algebra.TensorProduct.lmul' R (S := S)).toRingHom).mp hi]
  exact bot_le

/-- Local flat maps are faithfully flat, so the terminal criterion
applies to local weakly étale algebras without an extra flatness
hypothesis. -/
theorem local_weaklyEtale_bijective_of_dense_diagonal
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (h : DenseRange (PrimeSpectrum.comap
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom)) :
    Function.Bijective (algebraMap R S) := by
  haveI := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := S)
  exact weaklyEtale_bijective_of_dense_diagonal R S h

noncomputable def local_weaklyEtale_equiv_of_dense_diagonal
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (h : DenseRange (PrimeSpectrum.comap
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom)) : R ≃ₐ[R] S :=
  AlgEquiv.ofBijective (Algebra.ofId R S)
    (local_weaklyEtale_bijective_of_dense_diagonal R S h)

end Ladic
