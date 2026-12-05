/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyCore
import Full.ComponentModel.ReeChartMaps

/-! # Bridges: chart-agent reductions ⟶ Ree assembly targets

Over an abstract `C : LaurentAlgebraicCompletion w` (constants `k`, `O = C.v.valuationSubring`,
`e = completionResidueEquiv C : κ(O) ≃ k`), `F ∈ O[X]` with `F̄ = X²`:

* **cusp** (`cusp_bridge`): for `c : k →+* D` and `κ = c ∘ e`,
  `(Spec κ ≫ asCuspFibre) ≫ closedFibreInclusion = Spec (c ∘ cuspReduction) ≫ asInfinityChart`
  (ring identity `cuspReduction_eq : cuspReduction = e ∘ asCuspRing residue`).
  `cuspTarget … i` is the case `c = algebraMap k[X] D_i ∘ C`; the split chart's other sheet is
  `c = algebraMap k Bk`.
* **affine** (`affine_bridge`): for `ρ : κ(O)[Z][W]/(W³ − W − F̄) →+* S` and `t : k[Z][W]/(W³ − W − Z²) →+* S`
  agreeing on constants (through `e`), `Z` and `W`,
  `(Spec ρ ≫ asAffineFibreChart) ≫ closedFibreInclusion = Spec (t ∘ completionAffineReduction) ≫ asAffineChart`.
  The origin target is `t = originResidueGaussianEquiv.symm`; the split self sheet is `t = id`.
* `*_comp` variants with an extra `Spec π` in front (sheet projections), and
  `affineData_bridge` for `ρ = d.residue` of an `AffineData` (hypotheses on `R.κ`, `R.q (chartRing Z)`,
  `R.q (chartRing W)`).
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Katz
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance reeBridgeFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {k A : Type} [Field k] [CharP k 3] [Field A] [Algebra (LaurentSeries k) A]
  {w : Valuation (LaurentSeries k) NNReal} (C : LaurentAlgebraicCompletion (A := A) w)
  (M : ℕ) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * M)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)

/-- `e : κ(O) → k` as a ring map. -/
abbrev eC : IsLocalRing.ResidueField C.v.valuationSubring →+* k :=
  (completionResidueEquiv C : IsLocalRing.ResidueField C.v.valuationSubring →+* k)

/-! ## The cusp -/

/-- **`cuspReduction` is the cusp of the closed fibre**, read through `e`. -/
theorem cuspReduction_eq (hF' : F.natDegree < 3 * M) :
    cuspReduction C M F hred =
      (eC C).comp (asCuspRing (p := 3) hF' (IsLocalRing.residue C.v.valuationSubring)) := by
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      simp only [RingHom.comp_apply, cuspReduction, completionInfinityReduction,
        asInfinityBaseChangeTo, rootMap_of, coe_mapRingHom, map_C, Nu.cuspRingM, AdjoinRoot.lift_of,
        coe_evalRingHom, eval_C, residueMap, asCuspRing, asInfinityLift, coe_eval₂RingHom, eval₂_C]
    · simp only [RingHom.comp_apply, cuspReduction, completionInfinityReduction,
        asInfinityBaseChangeTo, rootMap_of, coe_mapRingHom, map_X, Nu.cuspRingM, AdjoinRoot.lift_of,
        coe_evalRingHom, eval_X, asCuspRing, asInfinityLift, coe_eval₂RingHom, eval₂_X, map_zero]
  · simp only [RingHom.comp_apply, cuspReduction, completionInfinityReduction,
      asInfinityBaseChangeTo, rootMap_root, Nu.cuspRingM, AdjoinRoot.lift_root, asCuspRing,
      asInfinityLift, map_zero]

/-- **Cusp bridge.** -/
theorem cusp_bridge (hF' : F.natDegree < 3 * M) {D : Type} [CommRing D] (c : k →+* D)
    (κ : IsLocalRing.ResidueField C.v.valuationSubring →+* D) (hκ : κ = c.comp (eC C)) :
    (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M F hF hF') ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (c.comp (cuspReduction C M F hred))) ≫
        asInfinityChart C.v.valuationSubring 3 M F hF := by
  rw [Category.assoc, asCuspFibre_inclusion, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, cuspReduction_eq C M F hred hF', hκ]
  rfl

/-- Cusp bridge behind a further ring map `π : D → S` (e.g. a sheet projection). -/
theorem cusp_bridge_comp (hF' : F.natDegree < 3 * M) {D S : Type} [CommRing D] [CommRing S]
    (π : D →+* S) (c : k →+* S)
    (κ : IsLocalRing.ResidueField C.v.valuationSubring →+* D) (hκ : π.comp κ = c.comp (eC C)) :
    Spec.map (CommRingCat.ofHom π) ≫ (Spec.map (CommRingCat.ofHom κ) ≫ asCuspFibre M F hF hF') ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (c.comp (cuspReduction C M F hred))) ≫
        asInfinityChart C.v.valuationSubring 3 M F hF := by
  refine Eq.trans ?_ (cusp_bridge C M F hF hred hF' c (π.comp κ) hκ)
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]

/-! ## The affine chart -/

/-- **The affine ring identity**: `ρ ∘ asAffineFibreMap = t ∘ completionAffineReduction` when
`ρ` and `t` agree on constants (through `e`), `Z` and `W`. -/
theorem affine_ring_bridge {S : Type} [CommRing S]
    (ρ : asAffineFibreRing F →+* S) (t : asAffineRing k 3 (X ^ 2 : k[X]) →+* S)
    (hc : ∀ x, ρ (asAffineFibreConstants F x) =
      t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) (Polynomial.C (eC C x))))
    (hZ : ρ (algebraMap (IsLocalRing.ResidueField C.v.valuationSubring)[X]
        (asAffineFibreRing F) X) = t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) X))
    (hW : ρ (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring))) =
      t (primeASGenerator 3 (X ^ 2 : k[X]))) :
    ρ.comp (asAffineFibreMap F) = t.comp (completionAffineReduction C F hred) := by
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      have h := hc (IsLocalRing.residue C.v.valuationSubring o)
      simp only [RingHom.comp_apply, asAffineFibreMap, asAffineLift, AdjoinRoot.lift_of,
        coe_eval₂RingHom, eval₂_C, completionAffineReduction, asAffineBaseChangeTo, rootMap_of,
        coe_mapRingHom, map_C, residueMap] at h ⊢
      rw [h, AdjoinRoot.algebraMap_eq]
    · simp only [RingHom.comp_apply, asAffineFibreMap, asAffineLift, AdjoinRoot.lift_of,
        coe_eval₂RingHom, eval₂_X, completionAffineReduction, asAffineBaseChangeTo, rootMap_of,
        coe_mapRingHom, map_X]
      rw [hZ, AdjoinRoot.algebraMap_eq]
  · simp only [RingHom.comp_apply, asAffineFibreMap, asAffineLift, AdjoinRoot.lift_root,
      completionAffineReduction, asAffineBaseChangeTo, rootMap_root]
    exact hW

/-- **Affine bridge.** -/
theorem affine_bridge {S : Type} [CommRing S]
    (ρ : asAffineFibreRing F →+* S) (t : asAffineRing k 3 (X ^ 2 : k[X]) →+* S)
    (hc : ∀ x, ρ (asAffineFibreConstants F x) =
      t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) (Polynomial.C (eC C x))))
    (hZ : ρ (algebraMap (IsLocalRing.ResidueField C.v.valuationSubring)[X]
        (asAffineFibreRing F) X) = t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) X))
    (hW : ρ (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring))) =
      t (primeASGenerator 3 (X ^ 2 : k[X]))) :
    (Spec.map (CommRingCat.ofHom ρ) ≫ asAffineFibreChart M F hF) ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (t.comp (completionAffineReduction C F hred))) ≫
        asAffineChart C.v.valuationSubring 3 M F hF := by
  have h := affine_ring_bridge C F hred ρ t hc hZ hW
  calc (Spec.map (CommRingCat.ofHom ρ) ≫ asAffineFibreChart M F hF) ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF)
      = Spec.map (CommRingCat.ofHom ρ) ≫ Spec.map (CommRingCat.ofHom (asAffineFibreMap F)) ≫
          asAffineChart C.v.valuationSubring 3 M F hF := by
        rw [Category.assoc, asAffineFibreChart_inclusion]
    _ = Spec.map (CommRingCat.ofHom (ρ.comp (asAffineFibreMap F))) ≫
          asAffineChart C.v.valuationSubring 3 M F hF := by
        rw [CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc]
    _ = _ := by rw [h]

/-- Affine bridge behind a further ring map `π : D → S` (e.g. a sheet projection). -/
theorem affine_bridge_comp {D S : Type} [CommRing D] [CommRing S] (π : D →+* S)
    (ρ : asAffineFibreRing F →+* D) (t : asAffineRing k 3 (X ^ 2 : k[X]) →+* S)
    (hc : ∀ x, π (ρ (asAffineFibreConstants F x)) =
      t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) (Polynomial.C (eC C x))))
    (hZ : π (ρ (algebraMap (IsLocalRing.ResidueField C.v.valuationSubring)[X]
        (asAffineFibreRing F) X)) = t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) X))
    (hW : π (ρ (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring)))) =
      t (primeASGenerator 3 (X ^ 2 : k[X]))) :
    Spec.map (CommRingCat.ofHom π) ≫ (Spec.map (CommRingCat.ofHom ρ) ≫ asAffineFibreChart M F hF) ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (t.comp (completionAffineReduction C F hred))) ≫
        asAffineChart C.v.valuationSubring 3 M F hF := by
  refine Eq.trans ?_ (affine_bridge C M F hF hred (π.comp ρ) t hc hZ hW)
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  simp only [Category.assoc]

/-! ## `AffineData.residue` values -/

section Data
variable {B T D : Type} [CommRing B] [CommRing T] [CommRing D]
  {R : ChartRings C.v.valuationSubring B T D}

theorem AffineData_residue_constants (d : AffineData R F)
    (x : IsLocalRing.ResidueField C.v.valuationSubring) :
    d.residue (asAffineFibreConstants F x) = R.κ x := by
  simp only [AffineData.residue, asAffineFibreConstants, RingHom.comp_apply,
    AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, coe_eval₂RingHom, eval₂_C]

theorem AffineData_residue_Z (d : AffineData R F) :
    d.residue (algebraMap (IsLocalRing.ResidueField C.v.valuationSubring)[X]
        (asAffineFibreRing F) X) = R.q (d.chartRing (algebraMap C.v.valuationSubring[X] _ X)) := by
  simp only [AffineData.residue, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of, coe_eval₂RingHom,
    eval₂_X]

theorem AffineData_residue_W (d : AffineData R F) :
    d.residue (primeASGenerator 3 (F.map (IsLocalRing.residue C.v.valuationSubring))) =
      R.q (d.chartRing (primeASGenerator 3 F)) :=
  AdjoinRoot.lift_root _

/-- **Affine bridge for an `AffineData`**, behind `π : D → S` (`π = RingHom.id` for no projection). -/
theorem affineData_bridge {S : Type} [CommRing S] (π : D →+* S) (d : AffineData R F)
    (t : asAffineRing k 3 (X ^ 2 : k[X]) →+* S)
    (hκ : ∀ x, π (R.κ x) =
      t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) (Polynomial.C (eC C x))))
    (hZ : π (R.q (d.chartRing (algebraMap C.v.valuationSubring[X] _ X))) =
      t (algebraMap k[X] (asAffineRing k 3 (X ^ 2 : k[X])) X))
    (hW : π (R.q (d.chartRing (primeASGenerator 3 F))) = t (primeASGenerator 3 (X ^ 2 : k[X]))) :
    Spec.map (CommRingCat.ofHom π) ≫
        (Spec.map (CommRingCat.ofHom d.residue) ≫ asAffineFibreChart M F hF) ≫
        Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF) =
      Spec.map (CommRingCat.ofHom (t.comp (completionAffineReduction C F hred))) ≫
        asAffineChart C.v.valuationSubring 3 M F hF :=
  affine_bridge_comp C M F hF hred π d.residue t
    (fun x => by rw [AffineData_residue_constants]; exact hκ x)
    (by rw [AffineData_residue_Z]; exact hZ) (by rw [AffineData_residue_W]; exact hW)

end Data

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.cuspReduction_eq
#print axioms Ree.ComponentModel.Assembly.cusp_bridge
#print axioms Ree.ComponentModel.Assembly.cusp_bridge_comp
#print axioms Ree.ComponentModel.Assembly.affine_ring_bridge
#print axioms Ree.ComponentModel.Assembly.affine_bridge
#print axioms Ree.ComponentModel.Assembly.affine_bridge_comp
#print axioms Ree.ComponentModel.Assembly.affineData_bridge
