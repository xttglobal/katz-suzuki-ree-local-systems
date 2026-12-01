/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section

namespace Ladic

variable {K L A : Type*} [Field K] [Field L] [CommRing A]
  [Algebra K L] [Algebra K A] [Algebra.IsIntegral K L]

/-- The action on field-valued algebra points is postcomposition. -/
def krullAlgebraPointAction (σ : L ≃ₐ[K] L) (f : A →ₐ[K] L) : A →ₐ[K] L :=
  σ.toAlgHom.comp f

/-- A point of a finite algebra has a continuous orbit map for the Krull
topology, with the geometric point set given its discrete topology. The
proof uses finitely many basis coordinates and their open stabilizers. -/
theorem krullAlgebraPointAction_continuous {ι : Type*} [Finite ι]
    (b : Module.Basis ι K A) (f : A →ₐ[K] L) :
    @Continuous (L ≃ₐ[K] L) (A →ₐ[K] L) inferInstance ⊥
      (fun σ => krullAlgebraPointAction σ f) := by
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := ⟨rfl⟩
  letI : TopologicalSpace (A →ₐ[K] L) := ⊥
  letI : DiscreteTopology (A →ₐ[K] L) := ⟨rfl⟩
  letI : ContinuousSMul (L ≃ₐ[K] L) L :=
    continuousSMul_iff_stabilizer_isOpen.mpr stabilizer_isOpen_of_isIntegral
  rw [continuous_discrete_rng]
  intro g
  have he : {σ : L ≃ₐ[K] L | krullAlgebraPointAction σ f = g} =
      ⋂ i, {σ : L ≃ₐ[K] L | σ (f (b i)) = g (b i)} := by
    ext σ
    constructor
    · intro h
      exact Set.mem_iInter.mpr (fun i => congrArg (fun t : A →ₐ[K] L => t (b i)) h)
    · intro h
      apply AlgHom.toLinearMap_injective
      exact b.ext (fun i => Set.mem_iInter.mp h i)
  change IsOpen {σ : L ≃ₐ[K] L | krullAlgebraPointAction σ f = g}
  rw [he]
  apply isOpen_iInter_of_finite
  intro i
  exact (isOpen_discrete {g (b i)}).preimage
    (show Continuous (fun σ : L ≃ₐ[K] L => σ (f (b i))) from by
      change Continuous (fun σ : L ≃ₐ[K] L => σ • f (b i))
      fun_prop)

theorem krullFiniteAlgebraPointAction_continuous [Module.Finite K A]
    (f : A →ₐ[K] L) :
    @Continuous (L ≃ₐ[K] L) (A →ₐ[K] L) inferInstance ⊥
      (fun σ => krullAlgebraPointAction σ f) :=
  krullAlgebraPointAction_continuous (Module.finBasis K A) f

end Ladic
