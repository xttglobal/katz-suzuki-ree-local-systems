/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ReeChartImage.ProperModelReduction
import ReeAlgebraicChartAction
import ReeAlgebraicChartGabber
import ReeAlgebraicProperSpecialization

/-! # The Ree simultaneous chart restriction from a proper model

`SignedAlgebraicChartImage` (the paper's simultaneous restriction lemma,
`ReeAlgebraicProperSpecialization.lean`) follows from

* `Ree.ChartImage.ProperHenselianFiniteHOne` (Stacks Project, Lemma 59.85.1,
  Tag 0A5G, read in pro-étale cohomology through Tag 099W): standard;
* `AffineHenselianFiniteHOne` (Gabber, Stacks Theorem 59.82.7, Tag 09ZI):
  standard, already a hypothesis of the library endpoint;
* `SignedProperChartModelExists` below: paper-specific geometry, **BLOCKED**.

The generic reduction is `Ree.ChartImage.chartImage_of_properModel`
(`Full/ReeChartImage/ProperModelReduction.lean`); it is family-agnostic and
applies to the Ree chart models verbatim, since `signedAlgebraicSpecialMap` and
`signedAlgebraicGenericMap` are by definition `algebraicSpecialMap` and
`algebraicGenericMap` of the signed chart models.
-/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Katz.FiniteCoefficients
  Katz.GaussChartSpecialization Ree.LaurentTower
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option Elab.async false
variable {n : ℕ} (hn : 1 ≤ n) (std : LaurentCompletionTheory) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "k₀" => LaurentTower.Constants n
local notation "L₁" => (reeSignedCompletion hn std).L
local notation "sv" => signedChartCompleteUnit hn (reeSignedCompletion hn std).embed
local notation "m" => signedCompletedChartModels hn std
local notation "j₀" => reeResidueOpen n k₀
local notation "j₁" => originalGeometryFibreOpen n (sv : L₁) (sv).ne_zero

/-- **BLOCKED** (paper-specific geometry; not formalised, not a published theorem).

There is a proper model of the generic Ree curve `Q = InfinityChart.gluedCurve`
over a Henselian local ring through which all signed charts factor, and whose
closed fibre carries every finite class of the proper residue curves. Precisely,
a `Ree.ChartImage.ProperChartModel` for the signed chart models
`signedCompletedChartModels`, the residue open `reeResidueOpen` and the affine
open `originalGeometryFibreOpen : Spec A → Q`:

* `Base` a Henselian local ring and `total = 𝒬` proper over it (intended: the
  valuation ring `O_{L₁}` of the complete algebraically closed field `L₁`, which is
  Henselian, and `𝒬` the stable model of `Q` over it);
* `generic : Q → 𝒬` (intended: the generic fibre inclusion);
* `chart i : Spec B_i → 𝒬` for the bounded chart ring
  `B_i = O⟨Z⟩ ⊗_{k₀[Z]} D_i` (`boundedConstantPullback`), agreeing with
  `Spec C_i → Spec A → Q → 𝒬` on the generic chart, and sending the reduction
  `Spec D_i` into the closed fibre `𝒬₀`;
* `extend`: every class `x ∈ H¹(P₀, ℤ/ℓ^r)` has a class on `𝒬₀` whose restriction
  to each `Spec D_i` is `x|Spec D_i`.

Why it is true (mathematics, see `NOTES.md` §2): `Q` has semistable reduction
over `O_{L₁}`. The affinoid charts `U_i = Spa C_i` have good reduction `D_i`
(the library's chart isomorphisms), so their Shilov points are type-2 points of
positive genus; by Baker–Payne–Rabinoff (arXiv:1404.0279, Thm 4.6 and
Remarks 4.17–4.18) they lie in every semistable vertex set and the corresponding
components of `𝒬₀` are the smooth proper residue curves `E_i ⊃ D_i`. The genus of
`Q` is `2D − 1`, the sum of the genera of the `E_i` (paper; library
`ReeGeometryExhaustion`), so every other component is rational and the dual
graph is a tree. Hence `H¹(𝒬₀, Λ) → ⊕ H¹(E_i, Λ)` is surjective (normalisation
sequence `0 → Λ → ν_*Λ → ⊕_{nodes} Λ → 0`, whose `H⁰`-map is onto for a tree),
which gives `extend`. The maps `chart i` come from the affine opens of `𝒬` whose
generic fibre is `Q` minus points reducing outside `E_i`: their rings map to the
power-bounded subring of `C_i`, which is the image of `B_i` (good reduction).

What is missing in Lean: the construction of `𝒬` and its chart maps (explicit
stable reduction of a curve of genus `2q(q−1)+1`; or a published semistable
reduction theorem stated over Mathlib schemes, which needs nodal curves), and
the normalisation sequence for `extend`. Neither is in Mathlib or the library. -/
def SignedProperChartModelExists : Prop :=
  Nonempty (Ree.ChartImage.ProperChartModel m j₀ j₁ ℓ)

/-- **The Ree simultaneous chart restriction from a proper model.** -/
theorem signedAlgebraicChartImage_of_properModel
    (properBaseChange : Ree.ChartImage.ProperHenselianFiniteHOne ℓ)
    (gabber : AffineHenselianFiniteHOne ℓ)
    (model : SignedProperChartModelExists hn std ℓ) :
    SignedAlgebraicChartImage hn std ℓ := by
  intro r x
  exact Ree.ChartImage.chartImage_of_properModel ℓ (signedAlgebraicSection hn std)
    (signedAlgebraicSection_splits hn std) properBaseChange
    (fun i r => (signedAlgebraicReduction_bijective hn std ℓ gabber i r).injective)
    model.some r x

end Ree.RationalEquationField
