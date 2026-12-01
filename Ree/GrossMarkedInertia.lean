/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossQuotientCurve
public import Ree.RationalInertia

@[expose] public noncomputable section

/-! The valuation decomposition subgroup for the full invariant-field extension
is exactly the embedded Borel. Its residue action is trivial, so its whole
decomposition group is inertia. These are Mathlib's valuation decomposition
and inertia groups, not replacement abstract groups.

The bridge from valuations to the curve is proved using the local-to-global
morphism and uniqueness into the separated curve. The result concerns the
marked point of the full quotient constructed in `GrossQuotientCurve`, as in
Gross §1, Corollary (d). It does not identify the other branch point or
assert that the remaining open is Gm.
-/

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

/-- A compatible automorphism of the marked valuation ring forces the
global constant-field automorphism to fix its marked point. -/
theorem constantAutomorphism_fixes_marked_of_integral (n : ℕ)
    (τ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n)
    (a : valuationRing n ≃+* valuationRing n)
    (ha : ∀ x : valuationRing n, (a x : embeddedField n) = τ x) :
    (curveConstantAutomorphism n τ).hom (markedPoint n) = markedPoint n := by
  let aSpec : localScheme n ⟶ localScheme n :=
    Spec.map (CommRingCat.ofHom a.toRingHom)
  let τSpec := Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)
  have hg : genericPointMap n ≫ aSpec = τSpec ≫ genericPointMap n := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    apply RingHom.ext
    exact ha
  have hl : localToGlued n ≫ (curveConstantAutomorphism n τ).hom =
      aSpec ≫ localToGlued n := by
    apply Ladic.hom_eq_of_injective_specMap
      (R := .of (valuationRing n)) (S := .of (embeddedField n))
      (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)))
      (IsFractionRing.injective (valuationRing n) (embeddedField n))
    change genericPointMap n ≫ (localToGlued n ≫ _) =
      genericPointMap n ≫ (aSpec ≫ localToGlued n)
    calc
      _ = equationGenericPoint n ≫ (curveConstantAutomorphism n τ).hom := by
        rw [← Category.assoc, localToGlued_generic]
      _ = τSpec ≫ equationGenericPoint n := curveConstantAutomorphism_generic n τ
      _ = (τSpec ≫ genericPointMap n) ≫ localToGlued n := by
        rw [Category.assoc, localToGlued_generic]
      _ = _ := by rw [← hg, Category.assoc]
  have haClosed : aSpec (IsLocalRing.closedPoint (valuationRing n)) =
      IsLocalRing.closedPoint (valuationRing n) := by
    letI : IsLocalHom a.toRingHom := isLocalHom_toRingHom a
    exact IsLocalRing.comap_closedPoint a.toRingHom
  have hp := congrArg (fun f : localScheme n ⟶ gluedScheme n =>
    f (IsLocalRing.closedPoint (valuationRing n))) hl
  change (curveConstantAutomorphism n τ).hom
      (localToGlued n (IsLocalRing.closedPoint (valuationRing n))) =
    localToGlued n (aSpec (IsLocalRing.closedPoint (valuationRing n))) at hp
  rw [haClosed] at hp
  exact hp

theorem reeInvariantGaloisEquiv_inv_apply (n : ℕ) (g : ReeMatrixGroup n)
    (x : embeddedField n) :
    (reeInvariantGaloisEquiv n g)⁻¹ x = (matrixFieldAction n g)⁻¹ x := by
  simpa only [map_inv] using reeInvariantGaloisEquiv_apply n g⁻¹ x

/-- The full-extension valuation decomposition group is the Borel
subgroup, under the proved full Ree–Galois identification. -/
theorem reeMarked_decomposition_mem_iff (n : ℕ) (g : ReeMatrixGroup n) :
    reeInvariantGaloisEquiv n g ∈
        (valuationRing n).decompositionSubgroup (reeInvariantField n) ↔
      g ∈ (matrixGroupBorel n).range := by
  constructor
  · intro hg
    let σ : (valuationRing n).decompositionSubgroup (reeInvariantField n) :=
      ⟨reeInvariantGaloisEquiv n g, hg⟩
    let a : valuationRing n ≃+* valuationRing n :=
      MulSemiringAction.toRingAut
        ((valuationRing n).decompositionSubgroup (reeInvariantField n))
        (valuationRing n) σ⁻¹
    have ha : ∀ x : valuationRing n, (a x : embeddedField n) =
        (matrixFieldAction n g)⁻¹ x := by
      intro x
      exact reeInvariantGaloisEquiv_inv_apply n g x
    apply (matrixCurveAction_fixes_markedPoint_iff n g).mp
    exact constantAutomorphism_fixes_marked_of_integral n (matrixFieldAction n g)⁻¹ a ha
  · rintro ⟨b, rfl⟩
    change reeInvariantGaloisEquiv n (matrixGroupBorel n b) • valuationRing n = valuationRing n
    ext x
    rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem]
    change (reeInvariantGaloisEquiv n (matrixGroupBorel n b))⁻¹ x ∈ valuationRing n ↔
      x ∈ valuationRing n
    rw [reeInvariantGaloisEquiv_inv_apply, matrixFieldAction_borel]
    exact automorphism_mem_valuationRing n (borelGaloisEquiv n b)⁻¹ x

theorem reeMarked_decomposition_comap (n : ℕ) :
    ((valuationRing n).decompositionSubgroup (reeInvariantField n)).comap
        (reeInvariantGaloisEquiv n).toMonoidHom = (matrixGroupBorel n).range := by
  ext g
  exact reeMarked_decomposition_mem_iff n g

/-- A decomposition automorphism is one of the previously constructed Borel
automorphisms, on equation-field elements. -/
theorem reeMarked_decomposition_borel (n : ℕ)
    (σ : (valuationRing n).decompositionSubgroup (reeInvariantField n)) :
    ∃ b : BorelGroup n, ∀ x : embeddedField n, σ.val x = borelGaloisEquiv n b x := by
  let g := (reeInvariantGaloisEquiv n).symm σ.val
  have hg : g ∈ (matrixGroupBorel n).range := by
    apply (reeMarked_decomposition_mem_iff n g).mp
    change reeInvariantGaloisEquiv n ((reeInvariantGaloisEquiv n).symm σ.val) ∈ _
    rw [MulEquiv.apply_symm_apply]
    exact σ.property
  obtain ⟨b, hb⟩ := hg
  refine ⟨b, fun x => ?_⟩
  have he : reeInvariantGaloisEquiv n (matrixGroupBorel n b) = σ.val := by
    exact (congrArg (reeInvariantGaloisEquiv n) hb).trans
      ((reeInvariantGaloisEquiv n).apply_symm_apply σ.val)
  calc
    σ.val x = reeInvariantGaloisEquiv n (matrixGroupBorel n b) x :=
      congrArg (fun τ : embeddedField n ≃ₐ[reeInvariantField n] embeddedField n => τ x)
        he.symm
    _ = matrixFieldAction n (matrixGroupBorel n b) x :=
      reeInvariantGaloisEquiv_apply n (matrixGroupBorel n b) x
    _ = borelGaloisEquiv n b x := by rw [matrixFieldAction_borel]; rfl

/-- Over the full invariant field, every decomposition automorphism acts
trivially on the residue field at the marked point. -/
theorem reeMarked_residue_fixed (n : ℕ)
    (σ : (valuationRing n).decompositionSubgroup (reeInvariantField n))
    (x : valuationRing n) :
    IsLocalRing.residue (valuationRing n) (σ • x) =
      IsLocalRing.residue (valuationRing n) x :=
  (reeMarked_decomposition_borel n σ).elim fun b hb =>
    (congrArg (IsLocalRing.residue (valuationRing n))
      (show σ • x = integralAutomorphism n (borelGaloisEquiv n b) x from
        Subtype.ext (hb x))).trans (automorphism_residue n (borelGaloisEquiv n b) x)

/-- Inertia is the entire decomposition group; the preceding comap theorem
identifies that group with the concrete Borel. -/
theorem reeMarked_inertia_eq_top (n : ℕ) :
    (valuationRing n).inertiaSubgroup (reeInvariantField n) = ⊤ :=
  Ladic.inertiaSubgroup_eq_top_of_residue_fixed (reeInvariantField n) (valuationRing n)
    (reeMarked_residue_fixed n)

end Ree.RationalEquationField
