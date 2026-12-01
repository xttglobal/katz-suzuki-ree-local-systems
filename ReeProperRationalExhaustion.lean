/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CompactProperRationalSpecialization
import FiniteProperCoproduct
import ReeSignedCompletedSelection

/-! A second entry point for the original Ree Fourier character. The
geometric input is now a single injective map between the usual proper
rational cohomology groups over ℚℓ with its geometric action, independent
of the character field. Both identifications with compact coefficients,
equality of dimensions, and selection of deck characters are proved. -/
noncomputable section
namespace Katz.FiniteCompact
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Katz.GaussChartSpecialization
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {I : Type} [Fintype I] (U P : I → Scheme) (j : ∀ i, U i ⟶ P i) [∀ i, IsOpenImmersion (j i)]
    {Y : Scheme} (e : (∐ U) ≅ Y) (k : Y ⟶ ∐ P) [IsOpenImmersion k]
    (w : ∀ i, Sigma.ι U i ≫ e.hom ≫ k = j i ≫ Sigma.ι P i)
include w in
theorem finiteCompactToProper_bijective (h : ∀ i, Function.Bijective (compactToProperHOne E (j i))) :
    Function.Bijective (compactToProperHOne E k) := by
  have inj := (finiteDisjointCompactHOne E U P j e k w (fun i => (h i).1)).1
  refine ⟨inj,fun y => ?_⟩
  let f := compactCoordinates E U P j e k w
  let g := properCoordinates E P
  choose z hz using fun i => (h i).surjective (g y i)
  refine ⟨f.symm z,g.injective (funext fun i => ?_)⟩
  change properCoordinates E P (compactToProperHOne E k (f.symm z)) i = _
  rw [compactCoordinates_toProper E U P j e k w]
  change compactToProperHOne E (j i) (f (f.symm z) i) = _
  rw [LinearEquiv.apply_symm_apply]
  exact hz i
end Katz.FiniteCompact

namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Katz Katz.GaussChartSpecialization
open Katz.FiniteCoefficients Ree.LaurentTower
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 130000
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "k₀" => LaurentTower.Constants n
local notation "s" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "j₀" => reeResidueOpen n k₀
local notation "j" => originalGeometryFibreOpen n (s : L₁) (s).ne_zero
local notation "p₀" => reeResidueStructure n k₀
local notation "p" => InfinityChart.gluedStructure n (s : L₁) (s).ne_zero
local notation "E" => primeCoefficientField 3 ℓ
local instance : Algebra ℤ_[ℓ] (primeCoefficientField 3 ℓ) :=
  ((algebraMap ℚ_[ℓ] (primeCoefficientField 3 ℓ)).comp (algebraMap ℤ_[ℓ] ℚ_[ℓ])).toAlgebra
local instance : IsScalarTower ℤ_[ℓ] ℚ_[ℓ] (primeCoefficientField 3 ℓ) :=
  IsScalarTower.of_algebraMap_eq' rfl

/-- Ordinary rational proper cohomology of the Gaussian components and
the original signed curve, with their pullbacks. -/
def SignedProperRationalSpecialization : Prop :=
  ∃ sp : ProperRationalHOne ℓ (reeResidueProper n k₀) →ₗ[ℚ_[ℓ]]
      ProperRationalHOne ℓ (InfinityChart.gluedCurve n (s : L₁) (s).ne_zero),
    Function.Injective sp ∧
    ∀ (t : ChartModelTransition (signedCompletedChartModels hn std)) (a : CompactPairAut j₀) (b : CompactPairAut j),
    a.affine.hom = Spec.map (CommRingCat.ofHom t.residual.toRingHom) →
    b.affine.hom = Spec.map (CommRingCat.ofHom t.ambient.toRingHom) →
    sp.comp (rationalProperAction ℓ a.proper) = (rationalProperAction ℓ b.proper).comp sp

theorem signedCompletedSelectionOfProperRational [h₀ : NeZero (ℓ : k₀)] [h₁ : NeZero (ℓ : L₁)]
    (nearby : SignedProperRationalSpecialization hn std ℓ) (rank : OnePoleArtinSchreierCompactHOne ℓ E) :
    ∃ S : SignedSelectedComparison hn (reeSignedCompletion hn std).embed ℓ k₀, SignedCompletedNaturality hn std ℓ S := by
  obtain ⟨sp,injective,natural⟩ := nearby
  letI : IsProper (reeResidueStructure n k₀) :=
    Katz.FiniteProperCoproduct.finiteCoproduct_proper (reeResidueComponents n k₀)
      (fun _ => Ladic.GaussianProper.structureMap) (fun _ => inferInstance)
  let fields := gaussianOpen_compactRank (k := k₀) ℓ E rank
  let U := fun _ : ReeGaussianLabels n => Ladic.GaussianProper.affine (K := k₀)
  let P := reeResidueComponents n k₀
  let jj (i : ReeGaussianLabels n) : U i ⟶ P i := Ladic.GaussianProper.affineInclusion
  letI (i : ReeGaussianLabels n) : IsOpenImmersion (jj i) := inferInstanceAs (IsOpenImmersion (Ladic.GaussianProper.affineInclusion (K := k₀)))
  have diagram (i : ReeGaussianLabels n) : Sigma.ι U i ≫ (reeResidueAffineUnion n k₀).hom ≫ j₀ =
    jj i ≫ Sigma.ι P i := reeResidueAffineUnion_ι n k₀ i
  have bij₀ := Katz.FiniteCompact.finiteCompactToProper_bijective E U P jj (reeResidueAffineUnion n k₀) j₀ diagram (fun _ => fields.1)
  obtain ⟨bij,ft,dim⟩ := reeFibreCompactRankAndForget n (s : L₁) (s).ne_zero ℓ E rank
  obtain ⟨_,ft₀,dim₀⟩ := reeResidueCompactRank n (k := k₀) ℓ E rank (Katz.FiniteCompact.finiteDisjointCompactHOne E)
  letI := ft
  letI := ft₀
  let f := rationalSpecializationOnCompact ℓ E j₀ p₀ bij₀ j p bij sp
  have hf := rationalSpecializationOnCompact_injective ℓ E j₀ p₀ bij₀ j p bij sp injective
  have bijective : Function.Bijective f := ⟨hf,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (dim₀.trans dim.symm)).mp hf⟩
  refine signedSelectedOfWhole hn std ℓ (LinearEquiv.ofBijective f bijective) (fun t a b ha hb => ?_)
  exact rationalSpecializationOnCompact_natural ℓ E j₀ p₀ bij₀ j p bij sp a b (natural t a b ha hb)

end Ree.RationalEquationField
