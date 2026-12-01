/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PurelyInseparableTensorSpectrum
public import Ladic.IntegralTensorMaximal
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Spectrum.Maximal.Basic

@[expose] public section
open TensorProduct IsLocalRing
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (A B C : Type*) [CommRing A] [CommRing B] [CommRing C]
  [IsLocalRing A] [IsLocalRing B] [IsLocalRing C]
  [Algebra A B] [Algebra A C] [Algebra.IsIntegral A C]
  [IsLocalHom (algebraMap A B)] [IsLocalHom (algebraMap A C)]

/-- Stacks 092Y: an integral local tensor product is local if either residue
extension is purely inseparable. -/
theorem integral_tensor_isLocalRing
    (h : IsPurelyInseparable (ResidueField A) (ResidueField B) ∨
      IsPurelyInseparable (ResidueField A) (ResidueField C)) :
    IsLocalRing (B ⊗[A] C) := by
  let f : B →ₐ[A] ResidueField B := IsScalarTower.toAlgHom A B _
  let g : C →ₐ[A] ResidueField C := IsScalarTower.toAlgHom A C _
  let q := Algebra.TensorProduct.map f g
  have hf : Function.Surjective f := residue_surjective
  have hg : Function.Surjective g := residue_surjective
  have hq : Function.Surjective q := Algebra.TensorProduct.map_surjective f g hf hg
  have hker (M : Ideal (B ⊗[A] C)) [M.IsMaximal] : RingHom.ker q ≤ M := by
    obtain ⟨hB, hC⟩ := integral_tensor_maximal_comap A B C M
    rw [Algebra.TensorProduct.map_ker f g hf hg]
    apply sup_le
    · rw [Ideal.map_le_iff_le_comap, hB]
      exact le_of_eq (ker_residue (R := B))
    · rw [Ideal.map_le_iff_le_comap, hC]
      exact le_of_eq (ker_residue (R := C))
  haveI := residueTensor_spectrum A B C h
  have hM (M N : MaximalSpectrum (B ⊗[A] C)) : M = N := by
    haveI : (M.asIdeal.map q).IsPrime := Ideal.map_isPrime_of_surjective hq (hker M.asIdeal)
    haveI : (N.asIdeal.map q).IsPrime := Ideal.map_isPrime_of_surjective hq (hker N.asIdeal)
    have heq : M.asIdeal.map q = N.asIdeal.map q := congrArg PrimeSpectrum.asIdeal
      (Subsingleton.elim (⟨M.asIdeal.map q, inferInstance⟩ : PrimeSpectrum _)
        ⟨N.asIdeal.map q, inferInstance⟩)
    apply MaximalSpectrum.ext
    have := congrArg (Ideal.comap q) heq
    simpa only [Ideal.comap_map_of_surjective q hq, ← RingHom.ker_eq_comap_bot,
      sup_of_le_left (hker M.asIdeal), sup_of_le_left (hker N.asIdeal)] using this
  haveI : Subsingleton (MaximalSpectrum (B ⊗[A] C)) := ⟨hM⟩
  haveI : Nontrivial (ResidueField B ⊗[ResidueField A] ResidueField C) :=
    (Algebra.TensorProduct.includeLeft_injective (S := ResidueField B)
      (algebraMap (ResidueField A) (ResidueField C)).injective).nontrivial
  haveI : Nontrivial (ResidueField B ⊗[A] ResidueField C) :=
    (residueTensorEquiv A B C).toEquiv.nontrivial
  haveI : Nontrivial (B ⊗[A] C) := q.toRingHom.domain_nontrivial
  exact IsLocalRing.of_singleton_maximalSpectrum

/-- Both maps in Stacks 092Y are local once the tensor product is local. -/
theorem integral_tensor_local_maps [IsLocalRing (B ⊗[A] C)] :
    IsLocalHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C).toRingHom ∧
    IsLocalHom (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom := by
  obtain ⟨hB, hC⟩ := integral_tensor_maximal_comap A B C (maximalIdeal (B ⊗[A] C))
  exact ⟨((local_hom_TFAE _).out 4 0).mp hB, ((local_hom_TFAE _).out 4 0).mp hC⟩

/-- The complete conclusion of Stacks 092Y, with both local structure maps. -/
theorem integral_local_tensor
    (h : IsPurelyInseparable (ResidueField A) (ResidueField B) ∨
      IsPurelyInseparable (ResidueField A) (ResidueField C)) :
    IsLocalRing (B ⊗[A] C) ∧
    IsLocalHom (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] C).toRingHom ∧
    IsLocalHom (Algebra.TensorProduct.includeRight : C →ₐ[A] B ⊗[A] C).toRingHom := by
  haveI := integral_tensor_isLocalRing A B C h
  exact ⟨inferInstance, integral_tensor_local_maps A B C⟩

end Ladic
