/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAffinoidPresentation
import GaussChartTateTopology

/-! An open, continuous quotient of a finite-variable Tate algebra onto the
generic chart. Its map on each coefficient of the ground valuation ring is
the one from the given chart. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial AdicCompletion Katz.FormalSpecialization Topology
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1200000

theorem localizedTateQuotient {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (surj : Function.Surjective f) (a : R) (b : S) (eq : f a = b) (U V : Type*) [CommRing U] [CommRing V]
    [Algebra R U] [Algebra S V] [IsLocalization.Away a U] [IsLocalization.Away b V] :
    letI := tateTopology a U
    letI := tateTopology b V
    ∃ g : U →+* V, Function.Surjective g ∧ Continuous g ∧ IsOpenMap g ∧
      g.comp (algebraMap R U) = (algebraMap S V).comp f := by
  subst b
  letI := tateTopology a U
  letI := tateTopology (f a) V
  letI := (tateBasis a U).toRingFilterBasis.isTopologicalRing
  letI := (tateBasis (f a) V).toRingFilterBasis.isTopologicalRing
  let g := IsLocalization.Away.map U V f a
  have comm (x : R) : g (algebraMap R U x) = algebraMap S V (f x) := IsLocalization.map_eq _ _
  have image (n : ℕ) : g '' (tateLattice a U n : Set U) = (tateLattice (f a) V n : Set V) := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨b,rfl⟩ := (mem_tateLattice a U n y).mp hy
      exact (mem_tateLattice (f a) V n _).mpr ⟨f b,by rw [comm,map_mul f,map_pow f]⟩
    · intro hz
      obtain ⟨b,rfl⟩ := (mem_tateLattice (f a) V n z).mp hz
      obtain ⟨c,rfl⟩ := surj b
      exact ⟨_,(mem_tateLattice a U n _).mpr ⟨c,rfl⟩,by rw [comm,map_mul f,map_pow f]⟩
  have nh : Filter.map g (𝓝 (0 : U)) = 𝓝 (0 : V) := by
    apply ((tateBasis a U).hasBasis_nhds_zero.map g).eq_of_same_basis
    simpa only [image] using (tateBasis (f a) V).hasBasis_nhds_zero
  refine ⟨g,(IsLocalization.Away.map_surjective_iff U V f a).mpr (fun s => ?_),?_,?_,RingHom.ext comm⟩
  · obtain ⟨r,hr⟩ := surj s
    exact ⟨r,0,by simpa using hr⟩
  · exact continuous_of_continuousAt_zero g (by simpa [ContinuousAt,Filter.Tendsto] using nh.le)
  · exact IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr nh.ge

abbrev restrictedParameter {O : Type} [CommRing O] (p : O) (n : ℕ) :=
  algebraMap (MvPolynomial (Fin n) O) (restrictedPolynomials O p n) (MvPolynomial.C p)
abbrev strictTateAlgebra {O : Type} [CommRing O] (p : O) (n : ℕ) := Localization.Away (restrictedParameter p n)

variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A]
    [CommRing D] [Algebra k[X] D] [Module.Free k[X] D] [Module.Finite k[X] D]
    {v : Valuation L NNReal} {c : k →+* L} {unit : ∀ x : k, x ≠ 0 → v (c x) = 1}
    {a : L} {r : Lˣ} (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "O" => v.valuationSubring
local notation "p" => (⟨π,small.le⟩ : O)
local notation "B" => boundedConstantPullback v c unit D
local notation "T" => finitePullback v a r A
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "par" => chartUniformizer v c unit D π small

theorem chart_strictTatePresentation :
    letI := (integralGaussConstants v c unit).toAlgebra
    letI := (chart).generic.toAlgebra
    letI := canonicalChart_generic_localization red model π nz small
    letI := tateTopology par T
    ∃ n, letI := tateTopology (restrictedParameter p n) (strictTateAlgebra p n)
         ∃ g : strictTateAlgebra p n →+* T, Function.Surjective g ∧ Continuous g ∧ IsOpenMap g ∧
           ∀ b : O, g (algebraMap (restrictedPolynomials O p n) _ (algebraMap (MvPolynomial (Fin n) O) _ (MvPolynomial.C b))) =
            (chart).generic (integralGaussCoefficient v b ⊗ₜ[k[X]] (1:D)) := by
  letI := (integralGaussConstants v c unit).toAlgebra
  letI := (chart).generic.toAlgebra
  letI := canonicalChart_generic_localization red model π nz small
  obtain ⟨n,f,hf,hc⟩ := boundedChart_restrictedPresentation v c unit D π nz small
  have hpar : f (restrictedParameter p n) = par := hc p
  obtain ⟨g,hg⟩ := localizedTateQuotient f hf (restrictedParameter p n) par hpar (strictTateAlgebra p n) T
  refine ⟨n,g,hg.1,hg.2.1,hg.2.2.1,fun b => ?_⟩
  exact (RingHom.congr_fun hg.2.2.2 _).trans (congrArg (chart).generic (hc b))
end Katz.GaussChartSpecialization
