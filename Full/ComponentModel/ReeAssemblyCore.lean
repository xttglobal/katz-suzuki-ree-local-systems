/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyNu
import Full.ComponentModel.ReeAssemblyResidue
import Full.ComponentModel.ResidueIdentifyRee

/-! # Ree endgame: `ν` and the residue charts, over an abstract completion

Over an abstract `C : LaurentAlgebraicCompletion w` with constants field `k`
(`O = C.v.valuationSubring`), an integral phase `F ∈ O[X]` with `F̄ = X²`, and
`M = m' + 1`:

* `nuC = nuM ≫ (completionClosedFibreIso C M F hF hred h₂).hom :
  GaussianProper.curve ⟶ closedFibre (asStructure O 3 M F hF)`, integral, universally
  injective and surjective (`nuC_isIntegralHom`, `nuC_universallyInjective`, `nuC_surjective`);
* `affineChart_nuC`: the Gaussian chart `Spec B → E → 𝒞₀ → 𝒞` is the reduction map of the
  affine chart, `Spec (completionAffineReduction) ≫ asAffineChart`;
* `infinityPoint_nuC`: the point at infinity of `E` goes to the cusp of the chart at
  infinity, `Spec (cuspRingM ∘ completionInfinityReduction) ≫ asInfinityChart`.

Stated over `C` (not `reeSignedCompletion hn std`) to keep elaboration away from the
Ree completion (whnf timeouts reported for binders over its valuation ring).
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Ree.ComponentModel.Nu Katz
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance reeAssemblyFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {k A : Type} [Field k] [CharP k 3] [Field A] [Algebra (LaurentSeries k) A]
  {w : Valuation (LaurentSeries k) NNReal} (C : LaurentAlgebraicCompletion (A := A) w)
  (m' M : ℕ) (hM : m' + 1 = M) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * M)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)
  (h₂ : (X ^ 2 : k[X]).natDegree ≤ 3 * M)

/-- `Spec B ⟶ Spec (AffineAlgebra)` (as `gaussianChartIso n` for `k = Constants n`). -/
abbrev gaussChart (k : Type) [Field k] [CharP k 3] :
    Spec (CommRingCat.of (QuadraticASCurveAlgebra k)) ⟶ GaussianProper.affine (K := k) :=
  Spec.map (CommRingCat.ofHom (GaussianProper.asAffineEquiv (K := k)).symm.toAlgHom.toRingHom)

/-- `ν : E ⟶ 𝒞₀`. -/
def nuC : GaussianProper.curve (K := k) ⟶
    Ree.ChartImage.closedFibre (asStructure C.v.valuationSubring 3 M F hF) :=
  nuM k m' M hM h₂ ≫ (completionClosedFibreIso C M F hF hred h₂).hom

theorem nuC_isIntegralHom : IsIntegralHom (nuC C m' M hM F hF hred h₂) := by
  haveI := nuM_isIntegralHom k m' M hM h₂
  unfold nuC
  infer_instance

theorem nuC_universallyInjective : UniversallyInjective (nuC C m' M hM F hF hred h₂) := by
  haveI := nuM_universallyInjective k m' M hM h₂
  haveI : UniversallyInjective (completionClosedFibreIso C M F hF hred h₂).hom :=
    MorphismProperty.of_isIso @UniversallyInjective _
  exact MorphismProperty.comp_mem @UniversallyInjective _ _ ‹_› ‹_›

theorem nuC_surjective : Surjective (nuC C m' M hM F hF hred h₂) := by
  haveI := nuM_surjective k m' M hM h₂
  unfold nuC
  infer_instance

theorem gaussChart_affineIsoMap :
    gaussChart k ≫ affineIsoMap k = 𝟙 _ := by
  rw [affineIsoMap_eq, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (GaussianProper.asAffineEquiv (K := k)).symm_apply_apply x

theorem affineChart_nuC :
    gaussChart k ≫ GaussianProper.affineInclusion ≫ nuC C m' M hM F hF hred h₂ ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (completionAffineReduction C F hred)) ≫
        asAffineChart C.v.valuationSubring 3 M F hF := by
  have e : GaussianProper.affineInclusion ≫ nuC C m' M hM F hF hred h₂ ≫
      Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      affineIsoMap k ≫ asAffineChart k 3 M (X ^ 2) h₂ ≫
        (completionClosedFibreIso C M F hF hred h₂).hom ≫
          Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) := by
    rw [nuC, ← Category.assoc, ← Category.assoc, affine_nuM]
    simp only [Category.assoc]
  rw [e, completionClosedFibreIso_affineChart, ← Category.assoc (gaussChart k),
    gaussChart_affineIsoMap, Category.id_comp]

/-- The cusp of the closed fibre as a ring map out of the chart at infinity of `𝒞`. -/
def cuspReduction : asInfinityRing C.v.valuationSubring 3 M F →+* k :=
  (cuspRingM k M).comp (completionInfinityReduction C M F hred)

theorem infinityPoint_nuC :
    Ree.LaurentTower.gaussianInfinityPoint (K := k) ≫ nuC C m' M hM F hF hred h₂ ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (cuspReduction C M F hred)) ≫
        asInfinityChart C.v.valuationSubring 3 M F hF := by
  have key : Spec.map (CommRingCat.ofHom (cuspRingM k M)) ≫
      Spec.map (CommRingCat.ofHom (completionInfinityReduction C M F hred)) =
      Spec.map (CommRingCat.ofHom (cuspReduction C M F hred)) := by
    rw [← Spec.map_comp]
    rfl
  rw [← key, Category.assoc, nuC, Category.assoc (nuM k m' M hM h₂),
    ← Category.assoc Ree.LaurentTower.gaussianInfinityPoint (nuM k m' M hM h₂),
    gaussianInfinityPoint_nuM, Category.assoc (Spec.map (CommRingCat.ofHom (cuspRingM k M))),
    completionClosedFibreIso_infinityChart]

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.nuC_isIntegralHom
#print axioms Ree.ComponentModel.Assembly.affineChart_nuC
#print axioms Ree.ComponentModel.Assembly.infinityPoint_nuC
