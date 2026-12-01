/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartSpecializationInput
import ReeResidueCompactification
import ReeGeometryInertia
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Apply general smooth-chart specialization to the original Ree product.
The standard one-pole Artin–Schreier and disjoint-union comparisons give
equal dimensions on the two compact cohomologies. -/

noncomputable section
namespace Ree.LaurentTower

open AlgebraicGeometry Scheme CategoryTheory CategoryTheory.Limits Polynomial Ladic
open Katz.GaussChartSpecialization
open scoped BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 180000

/-- Proper morphisms with a common target are closed under finite disjoint
unions. This is the usual separated, universally closed, finite-type
criterion, after the pullback of the disjoint union to every base. -/
def FiniteCoproductProper : Prop :=
  ∀ {ι : Type} [Fintype ι] {P : Scheme} (X : ι → Scheme)
    (f : ∀ i, X i ⟶ P), (∀ i, IsProper (f i)) → IsProper (Sigma.desc f)

/-- The compact-support statement on any dense affine open presented by a
cubic Artin–Schreier polynomial of degree prime to three. The single pole
has one point above it and different exponent twice the pole order plus
two. Localization therefore identifies compact and proper H¹, and
Riemann–Hurwitz with Betti–genus gives twice the degree minus two. -/
def OnePoleArtinSchreierCompactHOne (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] : Prop :=
  ∀ {K : Type} [Field K] [CharP K 3] [IsAlgClosed K] [NeZero (ℓ : K)]
    (F : K[X]) {U P : Scheme}
    (e : Spec (.of (PrimeASAlgebra 3 F)) ≅ U)
    (j : U ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of K)) [IsProper p] [Smooth p],
  e.hom ≫ j ≫ p =
    Spec.map (CommRingCat.ofHom (algebraMap K (PrimeASAlgebra 3 F))) →
  DenseRange j →
  ¬ 3 ∣ F.natDegree →
  Function.Bijective (compactToProperHOne E j) ∧
    Module.Finite E (CompactHOne E j) ∧
    Module.finrank E (CompactHOne E j) = 2 * (F.natDegree - 1)

/-- Étale cohomology, including extension by zero and its counit, is
computed componentwise on a finite disjoint union. -/
def FiniteDisjointCompactHOne (E : Type) [Field E]
    [TopologicalSpace E] [IsTopologicalRing E] : Prop :=
  ∀ {ι : Type} [Fintype ι] (U P : ι → Scheme)
    (j : ∀ i, U i ⟶ P i) [∀ i, IsOpenImmersion (j i)]
    {U₀ : Scheme} (e : (∐ U) ≅ U₀) (j₀ : U₀ ⟶ ∐ P) [IsOpenImmersion j₀],
  (∀ i, Sigma.ι U i ≫ e.hom ≫ j₀ = j i ≫ Sigma.ι P i) →
  (∀ i, Function.Injective (compactToProperHOne E (j i))) →
  Function.Injective (compactToProperHOne E j₀) ∧
    Nonempty (CompactHOne E j₀ ≃ₗ[E] (∀ i, CompactHOne E (j i)))

theorem gaussianOpen_compactRank
    {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (rank : OnePoleArtinSchreierCompactHOne ℓ E) :
    Function.Bijective (compactToProperHOne E
      (Ladic.GaussianProper.affineInclusion (K := k))) ∧
    Module.Finite E (CompactHOne E (Ladic.GaussianProper.affineInclusion (K := k))) ∧
    Module.finrank E (CompactHOne E (Ladic.GaussianProper.affineInclusion (K := k))) = 2 := by
  have base :
      (Ladic.GaussianProper.asAffineIso (K := k)).hom ≫
        Ladic.GaussianProper.affineInclusion ≫ Ladic.GaussianProper.structureMap =
      Spec.map (CommRingCat.ofHom (algebraMap k (Ladic.QuadraticASCurveAlgebra k))) := by
    rw [Ladic.GaussianProper.affineInclusion_structure]
    change Spec.map (CommRingCat.ofHom
      (Ladic.GaussianProper.asAffineEquiv (K := k)).symm.toRingHom) ≫ _ = _
    rw [← Spec.map_comp]
    apply congrArg (fun f : CommRingCat.of k ⟶
      CommRingCat.of (Ladic.QuadraticASCurveAlgebra k) => Spec.map f)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact (Ladic.GaussianProper.asAffineEquiv (K := k)).symm.commutes
  have degree : ((X ^ 2 : k[X])).natDegree = 2 := by simp
  have primeDegree : ¬ 3 ∣ ((X ^ 2 : k[X])).natDegree := by rw [degree]; decide
  have r := rank (X ^ 2 : k[X]) Ladic.GaussianProper.asAffineIso
    Ladic.GaussianProper.affineInclusion Ladic.GaussianProper.structureMap base
    Ladic.GaussianProper.affineInclusion_denseRange primeDegree
  rw [degree] at r
  exact r

theorem reeResidueCompactRank (n : ℕ)
    {k : Type} [Field k] [CharP k 3] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (rank : OnePoleArtinSchreierCompactHOne ℓ E) (union : FiniteDisjointCompactHOne E) :
    Function.Injective (compactToProperHOne E (reeResidueOpen n k)) ∧
    Module.Finite E (CompactHOne E (reeResidueOpen n k)) ∧
    Module.finrank E (CompactHOne E (reeResidueOpen n k)) = 2 * (2 * D n - 1) := by
  let U := fun _ : ReeGaussianLabels n => Ladic.GaussianProper.affine (K := k)
  let P := reeResidueComponents n k
  let j (i : ReeGaussianLabels n) : U i ⟶ P i := Ladic.GaussianProper.affineInclusion
  letI (i : ReeGaussianLabels n) : IsOpenImmersion (j i) :=
    inferInstanceAs (IsOpenImmersion (Ladic.GaussianProper.affineInclusion (K := k)))
  have dimension := gaussianOpen_compactRank (k := k) ℓ E rank
  have diagram (i : ReeGaussianLabels n) :
      Sigma.ι U i ≫ (reeResidueAffineUnion n k).hom ≫ reeResidueOpen n k =
        j i ≫ Sigma.ι P i := reeResidueAffineUnion_ι n k i
  obtain ⟨inj, ⟨φ⟩⟩ := union U P j (reeResidueAffineUnion n k) (reeResidueOpen n k)
    diagram (fun _ => dimension.1.1)
  letI (i : ReeGaussianLabels n) : Module.Finite E (CompactHOne E (j i)) := dimension.2.1
  letI : Module.Finite E (CompactHOne E (reeResidueOpen n k)) :=
    Module.Finite.of_injective φ.toLinearMap φ.injective
  refine ⟨inj, inferInstance, ?_⟩
  rw [φ.finrank_eq, Module.finrank_pi_fintype]
  change (∑ i : ReeGaussianLabels n, Module.finrank E (CompactHOne E
    (Ladic.GaussianProper.affineInclusion (K := k)))) = _
  rw [dimension.2.2, Finset.sum_const, Finset.card_univ, reeGaussianLabels_card, smul_eq_mul, mul_comm]

theorem reeFibreCompactRankAndForget {L : Type} [Field L] [CharP L 3] [IsAlgClosed L]
    (n : ℕ) (s : L) (hs : s ≠ 0)
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : L)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (rank : OnePoleArtinSchreierCompactHOne ℓ E) :
    Function.Bijective (compactToProperHOne E (originalGeometryFibreOpen n s hs)) ∧
    Module.Finite E (OriginalGeometryCompactHOne n s hs E) ∧
    Module.finrank E (OriginalGeometryCompactHOne n s hs E) = 2 * (2 * D n - 1) := by
  letI := InfinityChart.gluedStructure_smooth n s hs
  let f := quadraticLocalCubicPhase n s
  have base :
      (originalGeometryFibreAffineIso n s hs).inv ≫ originalGeometryFibreOpen n s hs ≫
        InfinityChart.gluedStructure n s hs =
      Spec.map (CommRingCat.ofHom (algebraMap L (PrimeASAlgebra 3 f))) := by
    simp only [originalGeometryFibreOpen, Category.assoc, Iso.inv_hom_id_assoc,
      InfinityChart.affineInclusion_structure]
    change Spec.map (CommRingCat.ofHom (algebraMap L[X] (PrimeASAlgebra 3 f))) ≫
      Spec.map (CommRingCat.ofHom (Polynomial.C : L →+* L[X])) = _
    rw [← Spec.map_comp]
    apply congrArg (fun g : CommRingCat.of L ⟶ CommRingCat.of (PrimeASAlgebra 3 f) =>
      Spec.map g)
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  have degree : f.natDegree = 2 * D n := quadraticLocalCubicPhase_natDegree n s hs
  have primeDegree : ¬ 3 ∣ f.natDegree := by
    rw [degree, Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, D_mod_three]
    decide
  have r := rank f (originalGeometryFibreAffineIso n s hs).symm
    (originalGeometryFibreOpen n s hs) (InfinityChart.gluedStructure n s hs) base
    (originalGeometryFibre_dense n s hs) primeDegree
  rw [degree] at r
  exact r

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3] [IsAlgClosed k]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v] [v.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
local notation "s" => tower (originalClusterS n)
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "c" => geometryCentres hn tower
local notation "r" => geometryScales hn v constants tower ht
local notation "A₀" => ReeChartResidue n k

/-- Full-chart specialization on the original compactified product, with
the naturality of the same comparison map. -/
theorem originalReeGeometryExhaustion
    (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (properUnion : FiniteCoproductProper)
    (nearby : SmoothNearbyCyclesComparison)
    (rank : OnePoleArtinSchreierCompactHOne ℓ E) (union : FiniteDisjointCompactHOne E)
    (charts : SmoothConstantCharts v constants c r A A₀)
    (reduction : GaussSectionReduction v constants charts.constantsUnit)
    (chosen : ∀ i, ChartModelEquiv v constants (c i) (r i) A (A₀ i)) :
    ∃ e : CompactHOne E (reeResidueOpen n k) ≃ₗ[E] OriginalGeometryCompactHOne n s hs E,
      UniformChartHOneNaturality E
        (fun i => canonicalChartModel v constants (c i) (r i) A (A₀ i)
          charts.constantsUnit reduction (chosen i))
        (reeResidueOpen n k) (originalGeometryFibreOpen n s hs) e.toLinearMap := by
  letI : IsProper (reeResidueStructure n k) :=
    properUnion (reeResidueComponents n k) (fun _ => Ladic.GaussianProper.structureMap)
      (fun _ => inferInstance)
  obtain ⟨specialize, hinj, hnatural⟩ := compactChartComparison nearby v constants c r A A₀
    charts reduction chosen ℓ E (originalGeometryFibreOpen n s hs)
    (InfinityChart.gluedStructure n s hs) (reeResidueOpen n k) (reeResidueStructure n k)
    (originalGeometryFibre_structureSquare n s hs) (reeResidueOpen_structure n k)
    (reeResidueOpen_dense n k)
  obtain ⟨inj, hfinite₀, hrank₀⟩ := reeResidueCompactRank n (k := k) ℓ E rank union
  letI : NeZero (ℓ : L) := ⟨by
    rw [← map_natCast constants ℓ]
    exact (map_ne_zero constants).mpr (NeZero.ne (ℓ : k))⟩
  obtain ⟨_, hfinite, hrank⟩ := reeFibreCompactRankAndForget n s hs ℓ E rank
  letI := hfinite₀
  letI := hfinite
  have hs' : Function.Injective specialize := by
    intro x y hxy
    let T : Submodule E (CompactHOne E (reeResidueOpen n k)) := ⊤
    have hinj₀ : Function.Injective (fun z : T => compactToProperHOne E
        (reeResidueOpen n k) z.val) :=
      fun _ _ h => Subtype.ext (inj h)
    exact congrArg Subtype.val (@hinj T hinj₀ ⟨x, Submodule.mem_top⟩
      ⟨y, Submodule.mem_top⟩ hxy)
  have hb : Function.Bijective specialize :=
    ⟨hs', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hrank₀.trans hrank.symm)).mp hs'⟩
  exact ⟨LinearEquiv.ofBijective specialize hb, hnatural⟩

end Ree.LaurentTower
