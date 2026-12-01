/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartAlgebraization
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-! The algebraic valuation-ring models have a common smooth proper
compactification, obtained by base change of the supplied residue
compactification. All arrows act on the specified constant charts. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000
set_option maxHeartbeats 850000

theorem properBaseChangeOfAffineOpen {k O D : Type} [CommRing k] [CommRing O] [CommRing D]
    [Algebra k O] [Algebra k D] {P : Scheme} (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p]
    (j : Spec (.of D) ⟶ P) [IsOpenImmersion j]
    (square : j ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k D))) :
    let π := Spec.map (CommRingCat.ofHom (algebraMap k O))
    ∃ J : Spec (.of (O ⊗[k] D)) ⟶ pullback π p, IsOpenImmersion J ∧
      IsProper (pullback.fst π p) ∧ Smooth (pullback.fst π p) ∧
      J ≫ pullback.fst π p = Spec.map (CommRingCat.ofHom (algebraMap O (O ⊗[k] D))) := by
  let π := Spec.map (CommRingCat.ofHom (algebraMap k O))
  let d := Spec.map (CommRingCat.ofHom (algebraMap k D))
  let a := pullback.map π d π p (𝟙 _) j (𝟙 _) (by simp) (by simpa [d] using square.symm)
  let iso := pullbackSpecIso k O D
  refine ⟨iso.inv ≫ a, inferInstance, inferInstance, inferInstance, ?_⟩
  change (iso.inv ≫ pullback.map ..) ≫ pullback.fst π p = _
  rw [Category.assoc, pullback.lift_fst, Category.comp_id]
  exact pullbackSpecIso_inv_fst k O D

variable {L k : Type} [Field L] [Field k] {ι : Type} [Fintype ι]
    (v : Valuation L NNReal) (c : k →+* L) (unit : ∀ x : k, x ≠ 0 → v (c x) = 1)
    (D : ι → Type) [∀ i, CommRing (D i)] [∀ i, Algebra k[X] (D i)]
    {P : Scheme} (j : Spec (.of (∀ i, D i)) ⟶ P) [IsOpenImmersion j]
    (p : P ⟶ Spec (.of k)) [IsProper p] [Smooth p]

/-- A single proper model contains all the algebraic charts whose
completions are the bounded affinoid models. -/
theorem chartComponents_properAlgebraicModel
    (overField : j ≫ p = Spec.map (CommRingCat.ofHom
      (RingHom.pi fun i => (algebraMap k[X] (D i)).comp C))) :
    letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
    let π := Spec.map (CommRingCat.ofHom (algebraMap k v.valuationSubring))
    ∀ i, ∃ J : Spec (.of (constantAlgebraicChart v c unit (D i))) ⟶ pullback π p,
      IsOpenImmersion J ∧ IsProper (pullback.fst π p) ∧ Smooth (pullback.fst π p) := by
  letI : Algebra k v.valuationSubring := (chartConstantLift v c unit).toAlgebra
  dsimp only
  intro i
  letI : Algebra k (D i) := ((algebraMap k[X] (D i)).comp C).toAlgebra
  let f := Spec.map (CommRingCat.ofHom (Pi.evalRingHom D i))
  have square : (f ≫ j) ≫ p = Spec.map (CommRingCat.ofHom (algebraMap k (D i))) := by
    rw [Category.assoc, overField, ← Spec.map_comp]
    rfl
  obtain ⟨J,h,proper,smooth,_⟩ := properBaseChangeOfAffineOpen (O := v.valuationSubring) p (f ≫ j) square
  exact ⟨J,h,proper,smooth⟩

end Katz.GaussChartSpecialization
