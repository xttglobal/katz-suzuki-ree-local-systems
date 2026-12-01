/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSignedSelectedComparison
import ReeSignedCompletedModels
import ReeChosenDeck
import ReeGeometrySelectedPairs
import ReeResidualCompactCompatibility

/-! Construct the selected comparison on the same completed charts used for
inertia. The two eigenspace conditions use the deck actions. -/

noncomputable section
namespace Ree.RationalEquationField
open Ladic Ree.LaurentTower Ree.FourierGrossStalk
open Katz Katz.GaussChartSpecialization

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory)
local notation "C" => reeSignedCompletion hn std
local notation "k₀" => LaurentTower.Constants n
local notation "v₀" => (C).v
local notation "constants₀" => signedCompletedConstants hn std
local notation "tower₀" => signedCompletedValuedTower hn std
local notation "ht₀" => signedCompletedValuedTower_firstField hn std
local notation "units₀" => signedCompletedConstants_unit hn std
local notation "red₀" => signedCompletedGaussReduction hn std
local notation "sv₀" => signedChartCompleteUnit hn (C).embed
local notation "e₀" => originalReeChosenModels hn v₀ constants₀ tower₀ ht₀

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "E₀" => primeCoefficientField 3 ℓ
local notation "j" => originalGeometryFibreOpen n (sv₀ : (C).L) (sv₀).ne_zero

/-- Selection of both deck eigenspaces from any equivariant comparison
on the entire compact cohomology. -/
theorem signedSelectedOfWhole
    (e : CompactHOne E₀ (reeResidueOpen n k₀) ≃ₗ[E₀] OriginalGeometryCompactHOne n (sv₀ : (C).L) (sv₀).ne_zero E₀)
    (natural : UniformChartHOneNaturality E₀ (signedCompletedChartModels hn std) (reeResidueOpen n k₀) j e.toLinearMap) :
    ∃ S : SignedSelectedComparison hn (C).embed ℓ k₀,
      UniformChartHOneNaturality E₀ (signedCompletedChartModels hn std)
        (reeResidueOpen n k₀) j S.whole.toLinearMap := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  letI := reeSignedCompletion_nontrivial hn std
  obtain ⟨tq, hqa, hqr⟩ := originalReeDeckChartTransition hn v₀ constants₀ tower₀ ht₀ units₀ red₀ true 0
  obtain ⟨tc, hca, hcr⟩ := originalReeDeckChartTransition hn v₀ constants₀ tower₀ ht₀ units₀ red₀ false 1
  let q := originalReeDeckResidue n true 0
  let c := originalReeDeckResidue n false 1
  obtain ⟨f, hf⟩ := originalReeSelected_forPairs n (sv₀ : (C).L) (sv₀).ne_zero E₀
    (signedCompletedChartModels hn std) e natural (q.compactPair (k := k₀)) (c.compactPair (k := k₀))
    (q.compactPair_affine_eq k₀) (c.compactPair_affine_eq k₀) tq tc hqa hca hqr hcr (signedCubicEigenvalue ℓ)
  exact ⟨⟨e, f, hf⟩, natural⟩

/-- The full specialization on the signed geometric Fourier fibre restricts
to the selected cubic and quadratic character. The full comparison retains
naturality for all transitions of the same chosen charts. -/
theorem signedSelectedComparison_exists
    [hℓ : NeZero (ℓ : LaurentTower.Constants n)]
    (properUnion : FiniteCoproductProper) (nearby : SmoothNearbyCyclesComparison)
    (rank : OnePoleArtinSchreierCompactHOne ℓ E₀) (union : FiniteDisjointCompactHOne E₀) :
    ∃ S : SignedSelectedComparison hn (C).embed ℓ k₀,
      UniformChartHOneNaturality E₀ (signedCompletedChartModels hn std)
        (reeResidueOpen n k₀) j S.whole.toLinearMap := by
  letI := signedCompletedFirstAlgebra hn std
  letI := signedCompletedFirst_hasExtension hn std
  letI := reeSignedCompletion_nontrivial hn std
  let charts := originalReeSmoothConstantCharts hn v₀ constants₀ tower₀ ht₀ units₀
    ⟨(C).residue, signedCompletedConstants_residue hn std⟩
  obtain ⟨e, natural⟩ := @originalReeGeometryExhaustion n hn (C).L k₀
    inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
    v₀ inferInstance inferInstance inferInstance constants₀ tower₀ ht₀
    (sv₀).ne_zero ℓ inferInstance hℓ E₀ inferInstance inferInstance inferInstance properUnion nearby rank union charts red₀ e₀
  exact signedSelectedOfWhole hn std ℓ e natural

end Ree.RationalEquationField
