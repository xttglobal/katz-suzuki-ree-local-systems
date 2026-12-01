/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossBorelAffineCoordinates
public import Ree.GrossWildAffineAction

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem matrixCurveAction_borel_infinity (n : ℕ) (b : BorelGroup n) :
    infinityToGlued n ≫ (matrixCurveAction n (matrixGroupBorel n b)).hom =
      Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom) ≫
        infinityToGlued n := by
  rw [matrixCurveAction_borel]
  exact curveGaloisAutomorphism_infinity n ((borelGaloisEquiv n b)⁻¹)

theorem infinityBorel_fixed_fieldPoint_parameter_zero (n : ℕ) (b : BorelGroup n)
    (hb : b ≠ 1) {K : Type} [Field K] (p : Spec (.of K) ⟶ infinityChart n)
    (he : (p ≫ infinityToGlued n) ≫ (matrixCurveAction n (matrixGroupBorel n b)).hom =
      p ≫ infinityToGlued n) (z : Spec (.of K)) :
    infinityParameter n ∈ (p z).asIdeal := by
  let σ : infinityChart n ⟶ infinityChart n :=
    Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom)
  have he' : p ≫ σ = p := (cancel_mono (infinityToGlued n)).mp
    ((Category.assoc p σ (infinityToGlued n)).trans
      ((congrArg (fun k => p ≫ k) (matrixCurveAction_borel_infinity n b).symm).trans
        ((Category.assoc p (infinityToGlued n)
          (matrixCurveAction n (matrixGroupBorel n b)).hom).symm.trans he)))
  obtain ⟨χ, rfl⟩ := Spec.map_surjective p
  have he'' : Spec.map (CommRingCat.ofHom (infinityBorelAutomorphism n b).toRingHom ≫ χ) =
      Spec.map χ := (Spec.map_comp _ _).trans he'
  have hz := infinityBorel_fixed_character_parameter_zero n b hb χ.hom
    (congrArg CommRingCat.Hom.hom (Spec.map_injective he''))
  change χ.hom (infinityParameter n) ∈ z.asIdeal
  rw [hz]
  exact z.asIdeal.zero_mem

end Ree.RationalEquationField
