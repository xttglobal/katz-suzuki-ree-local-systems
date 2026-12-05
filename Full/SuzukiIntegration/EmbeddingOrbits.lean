/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCompletedRigiditySource
import SuzukiGrossPlaneComponentPointsSource
import SuzukiGrossPlaneEmbeddingOrbitsSource
import Full.Mathlib.IsometricExtensionUses

/-! Isometric lifts of the automorphisms of the algebraic core act
transitively on embeddings of each finite residue field, and hence on
evaluations of any finite algebra with the same kernel. -/
noncomputable section
namespace Suzuki.GrossPlane
open GrossMonodromy Suzuki.ChartInertia
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
variable {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω]

private def algebraicEmbedding {M : Type} [Field M] [Algebra F M] [Algebra.IsAlgebraic F M]
    (i : M →ₐ[F] Ω) : M →ₐ[F] algebraicClosure F Ω :=
  i.codRestrict (algebraicClosure F Ω).toSubalgebra fun x =>
    mem_algebraicClosure_iff.mpr ((Algebra.IsAlgebraic.isAlgebraic x).algHom i)

private theorem normal_transitive {M A : Type} [Field M] [Field A] [Algebra F M] [Algebra F A]
    [Normal F A] (i j : M →ₐ[F] A) : ∃ g : A ≃ₐ[F] A, ∀ x, g (i x) = j x := by
  let e := i.equivFieldRange.symm.trans j.equivFieldRange
  refine ⟨e.liftNormal A,fun x => ?_⟩
  have hh := e.liftNormal_commutes A (i.equivFieldRange x)
  refine hh.trans ?_
  change ((j.equivFieldRange (i.equivFieldRange.symm (i.equivFieldRange x))) : A) = _
  rw [AlgEquiv.symm_apply_apply]; rfl

theorem closure_embedding_orbits_free (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) :
    FiniteEmbeddingOrbits (preserving (B := LaurentSeries GeometricConstants) C.value) := by
  intro M _ _ _ i j
  let i' := algebraicEmbedding i
  let j' := algebraicEmbedding j
  obtain ⟨g,hg⟩ := normal_transitive i' j'
  obtain ⟨s,hs⟩ := closureAlgebraicCore_lift_free n C g
  exact ⟨s,fun x => (hs (i' x)).trans (congrArg Subtype.val (hg x))⟩

variable {A : Type} [CommRing A] [Algebra F A] [Module.Finite F A]
    (H : Subgroup (Ω ≃ₐ[F] Ω)) (transitive : FiniteEmbeddingOrbits H)
end Suzuki.GrossPlane

/-! Generated copy for `Full/SuzukiIntegration`: the declarations above are those of `SuzukiGrossPlaneEmbeddingOrbitsSource.lean` with `CompleteValuationTheory` / `IsometricAutomorphismExtension` removed and the `_free` replacements threaded through (suffix `_free`). -/
