/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCompletedRigiditySource
import SuzukiGrossPlaneComponentPointsSource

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

def FiniteEmbeddingOrbits (H : Subgroup (Ω ≃ₐ[F] Ω)) : Prop :=
  ∀ (M : Type) [Field M] [Algebra F M] [FiniteDimensional F M] (i j : M →ₐ[F] Ω),
    ∃ g : H, ∀ x, g.val (i x) = j x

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

theorem closure_embedding_orbits (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n))
    (valued : CompleteValuationTheory) (extend : IsometricAutomorphismExtension) :
    FiniteEmbeddingOrbits (preserving (B := LaurentSeries GeometricConstants) C.value) := by
  intro M _ _ _ i j
  let i' := algebraicEmbedding i
  let j' := algebraicEmbedding j
  obtain ⟨g,hg⟩ := normal_transitive i' j'
  obtain ⟨s,hs⟩ := closureAlgebraicCore_lift n C valued extend g
  exact ⟨s,fun x => (hs (i' x)).trans (congrArg Subtype.val (hg x))⟩

variable {A : Type} [CommRing A] [Algebra F A] [Module.Finite F A]
    (H : Subgroup (Ω ≃ₐ[F] Ω)) (transitive : FiniteEmbeddingOrbits H)
include transitive in
theorem finite_algebra_orbits (p q : A →ₐ[F] Ω) : RingHom.ker p.toRingHom = RingHom.ker q.toRingHom ↔
    ∃ g : H, g.val.toAlgHom.comp p = q := by
  constructor
  · intro eqker
    let L := p.range
    let π : A →ₐ[F] L := p.rangeRestrict
    have onto : Function.Surjective π := p.rangeRestrict_surjective
    letI : Module.Finite F L := Module.Finite.of_surjective π.toLinearMap onto
    letI : Field L := fieldOfFiniteDimensional F L
    let i : L →ₐ[F] Ω := p.range.val
    have he : i.comp π = p := rfl
    have ker_eq : RingHom.ker π.toRingHom = RingHom.ker q.toRingHom :=
      (RingHom.ker_comp_of_injective π.toRingHom i.injective).symm.trans eqker
    let j := π.liftOfSurjective onto q ker_eq.le
    have hj : j.comp π = q := AlgHom.liftOfSurjective_comp ..
    obtain ⟨g,hg⟩ := transitive L i j
    exact ⟨g,AlgHom.ext fun x => (hg (π x)).trans (DFunLike.congr_fun hj x)⟩
  · rintro ⟨g,rfl⟩
    exact (RingHom.ker_comp_of_injective p.toRingHom g.val.injective).symm

end Suzuki.GrossPlane
