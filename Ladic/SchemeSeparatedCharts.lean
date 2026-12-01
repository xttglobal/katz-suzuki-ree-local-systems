/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeBinaryDescent
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem separated_of_chartMaps {X S : Scheme} (f : X ⟶ S) (C : X.OpenCover)
    (H : ∀ i j, IsClosedImmersion (pullback.mapDesc (C.f i) (C.f j) f)) : IsSeparated f := by
  constructor
  apply IsZariskiLocalAtTarget.of_openCover (Scheme.Pullback.openCoverOfLeftRight C C f f)
  intro ⟨i, j⟩
  change IsClosedImmersion (pullback.snd (pullback.diagonal f)
    (pullback.map (C.f i ≫ f) (C.f j ≫ f) f f (C.f i) (C.f j) (𝟙 _)
      (Category.comp_id _) (Category.comp_id _)))
  apply (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion)
    (pullbackDiagonalMapIdIso (C.f i) (C.f j) f).inv _).mp
  convert H i j using 1
  apply pullback.hom_ext <;>
    simp [pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd]

private theorem selfChart_closed {X Z S : Scheme} (i : X ⟶ Z) (f : Z ⟶ S)
    [Mono i] [IsSeparated (i ≫ f)] : IsClosedImmersion (pullback.mapDesc i i f) := by
  have h : pullback.mapDesc i i f = pullback.fst i i ≫ pullback.diagonal (i ≫ f) := by
    apply pullback.hom_ext <;>
      simp [pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd,
        fst_eq_snd_of_mono_eq]
  rw [h]
  infer_instance

private theorem swappedChart_closed {X Y Z S : Scheme} (i : X ⟶ Z) (j : Y ⟶ Z) (f : Z ⟶ S)
    [IsClosedImmersion (pullback.mapDesc i j f)] :
    IsClosedImmersion (pullback.mapDesc j i f) := by
  have h : pullback.mapDesc j i f = (pullbackSymmetry j i).hom ≫
      pullback.mapDesc i j f ≫ (pullbackSymmetry (i ≫ f) (j ≫ f)).hom := by
    apply pullback.hom_ext <;>
      simp [pullback.mapDesc, pullback.map, pullback.lift_fst, pullback.lift_snd]
  rw [h]
  infer_instance

theorem separated_of_binaryCover {X Y Z S : Scheme} (i : X ⟶ Z) (j : Y ⟶ Z)
    [IsOpenImmersion i] [IsOpenImmersion j]
    (cover : ∀ z : Z, (∃ x, i x = z) ∨ (∃ y, j y = z)) (f : Z ⟶ S)
    [IsSeparated (i ≫ f)] [IsSeparated (j ≫ f)]
    (mixed : IsClosedImmersion (pullback.mapDesc i j f)) : IsSeparated f := by
  letI := mixed
  apply separated_of_chartMaps f (binaryOpenCover i j cover)
  intro a b
  cases a <;> cases b
  · exact selfChart_closed i f
  · exact mixed
  · exact swappedChart_closed i j f
  · exact selfChart_closed j f

end Ladic
