/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationSquare
import GaussChartSmoothLevels
import Mathlib.AlgebraicGeometry.Sites.Etale
import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-! Small étale neighborhoods of the residue curve lift to all levels of
the formal chart by base change along its constant section. The
reductions are affine thickenings with nil kernel, so the usual
topological invariance theorem applies. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Polynomial Ladic Algebra.TensorProduct AlgebraicGeometry CategoryTheory
open scoped TensorProduct
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 130000
set_option maxHeartbeats 1050000

def etaleBaseChange {X Y : Scheme.{0}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  MorphismProperty.Over.pullback @Etale ⊤ f

/-- Affine nil-thickening case of Stacks, Theorem 59.45.2 (tag 04DY).
The functor is the scheme-theoretic base-change functor. -/
def EtaleNilInvariance : Prop := ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S),
  Function.Surjective f → RingHom.ker f ≤ nilradical R →
    (etaleBaseChange (Spec.map (CommRingCat.ofHom f))).IsEquivalence

variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "B" => boundedConstantPullback v c unit D
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "par" => chartUniformizer v c unit D π small
local notation "Idef" => Ideal.span {par}
local notation "level" => boundedChartLevel v c unit D π small

def residueSection : D →+* B := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact (includeRight : D →ₐ[k[X]] integralGauss v ⊗[k[X]] D).toRingHom

theorem residueSection_splits : (q).comp (residueSection (v := v) (c := c) (unit := unit) (D := D)) = RingHom.id D := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  apply RingHom.ext
  intro x
  change (Algebra.TensorProduct.lid k[X] D) ((Algebra.TensorProduct.map _ _) (1 ⊗ₜ[k[X]] x)) = x
  simp

def levelReduction (n : ℕ) : level (n+1) →+* D :=
  Ideal.Quotient.lift _ q (by
    have h : Idef ≤ RingHom.ker q := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
      (canonicalChart_uniformizer_reduces red model π small))
    exact fun x hx => h ((Ideal.pow_le_self (I := Idef) (Nat.succ_ne_zero n)) hx))

def levelResidueSection (n : ℕ) : D →+* level (n+1) :=
  (Ideal.Quotient.mk _).comp (residueSection (v := v) (c := c) (unit := unit) (D := D))

theorem levelReduction_split (n : ℕ) :
    (levelReduction red model π small n).comp (levelResidueSection (v := v) (c := c) (unit := unit) (D := D) π small n) =
      RingHom.id D := residueSection_splits red model

include nz in
theorem levelReduction_nilKernel (n : ℕ) :
    RingHom.ker (levelReduction red model π small n) ≤ nilradical (level (n+1)) := by
  intro b hb
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective b
  have zero : q x = 0 := hb
  obtain ⟨m,hm⟩ := canonicalChart_ker_le_radical red model π nz small zero
  apply mem_nilradical.mpr
  refine ⟨m*(n+1),?_⟩
  rw [← map_pow,Ideal.Quotient.eq_zero_iff_mem,pow_mul]
  exact Ideal.pow_mem_pow hm _

include nz in
theorem levelEtaleEquivalence (invariance : EtaleNilInvariance) (n : ℕ) :
    (etaleBaseChange (Spec.map (CommRingCat.ofHom (R := level (n+1)) (S := D) (levelReduction red model π small n)))).IsEquivalence := by
  apply invariance
  · intro x
    exact ⟨levelResidueSection (v := v) (c := c) (unit := unit) (D := D) π small n x,
      RingHom.congr_fun (levelReduction_split red model π small n) x⟩
  · exact levelReduction_nilKernel red model π nz small n

def residueEtaleLift (n : ℕ) : (Spec (.of D)).Etale ⥤ (Spec (.of (level (n+1)))).Etale :=
  etaleBaseChange (Spec.map (CommRingCat.ofHom (R := D) (S := level (n+1)) (levelResidueSection (v := v) (c := c) (unit := unit) (D := D) π small n)))

theorem residueEtaleLift_composite (n : ℕ) :
    Spec.map (CommRingCat.ofHom (R := level (n+1)) (S := D) (levelReduction red model π small n)) ≫
      Spec.map (CommRingCat.ofHom (R := D) (S := level (n+1)) (levelResidueSection (v := v) (c := c) (unit := unit) (D := D) π small n)) = 𝟙 _ := by
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  exact CommRingCat.hom_ext (levelReduction_split red model π small n)

end Katz.GaussChartSpecialization
