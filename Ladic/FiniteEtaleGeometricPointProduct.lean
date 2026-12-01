/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Noetherian

/-! Finite frames are built on finite étale fibre products over the
selected cover. Every coordinate is a point of the same original geometric
fibre. The construction includes the chosen point and its exact projection
identities, for the connected-component argument. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω]
  (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X)
  (p : (finiteEtaleGeometricFiber ξ).obj Y)
  {I : Type v} (V : I → FiniteEtaleOver X)
  (r : ∀ i, (finiteEtaleGeometricFiber ξ).obj (V i))

/-- Every finite cover of a Noetherian scheme is Noetherian. In
particular, the frame products below have open connected components. -/
theorem finiteCoverSource_isNoetherian {Z T : Scheme.{u}}
    (h : Z ⟶ T) [IsFinite h] [IsNoetherian T] : IsNoetherian Z := by
  letI : CompactSpace Z := QuasiCompact.compactSpace_of_compactSpace h
  exact { __ := LocallyOfFiniteType.isLocallyNoetherian h }

/-- Simultaneously realize any finite list of labelled original geometric
points on one finite étale cover of Y. -/
theorem finiteEtaleGeometricPointProduct_exists (J : Finset I) :
    ∃ (Z : Scheme.{u}) (h : Z ⟶ Y.left), IsFinite h ∧ Etale h ∧
      ∃ z : Spec (.of Ω) ⟶ Z, z ≫ h = p.val ∧
        ∃ π : ∀ i ∈ J, Z ⟶ (V i).left,
          (∀ i (hi : i ∈ J), π i hi ≫ (V i).hom = h ≫ Y.hom) ∧
          (∀ i (hi : i ∈ J), z ≫ π i hi = (r i).val) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
      refine ⟨Y.left, 𝟙 Y.left, inferInstance, inferInstance, p.val,
        Category.comp_id _, (fun i hi => by simp at hi), ?_, ?_⟩
      · intro i hi
        simp at hi
      · intro i hi
        simp at hi
  | @insert i J hi ih =>
      obtain ⟨Z, h, hhFinite, hhEtale, z, hz, π, hπ, hzπ⟩ := ih
      letI : IsFinite h := hhFinite
      letI : Etale h := hhEtale
      letI : IsFinite (V i).hom := (V i).prop.1
      letI : Etale (V i).hom := (V i).prop.2
      let W : Scheme.{u} := pullback (h ≫ Y.hom) (V i).hom
      let a : W ⟶ Z := pullback.fst _ _
      let b : W ⟶ (V i).left := pullback.snd _ _
      let k : W ⟶ Y.left := a ≫ h
      letI : IsFinite a := inferInstance
      letI : Etale a := inferInstance
      letI : IsFinite k := inferInstance
      letI : Etale k := inferInstance
      have hzr : z ≫ (h ≫ Y.hom) = (r i).val ≫ (V i).hom := by
        rw [← Category.assoc, hz, p.property, (r i).property]
      let w : Spec (.of Ω) ⟶ W := pullback.lift z (r i).val hzr
      have hwa : w ≫ a = z := pullback.lift_fst _ _ _
      have hwb : w ≫ b = (r i).val := pullback.lift_snd _ _ _
      let τ (j : I) (hj : j ∈ insert i J) : W ⟶ (V j).left :=
        if he : j = i then he.symm ▸ b else a ≫ π j (by
          exact (Finset.mem_insert.mp hj).resolve_left he)
      refine ⟨W, k, inferInstance, inferInstance, w, ?_, τ, ?_, ?_⟩
      · calc
          w ≫ (a ≫ h) = (w ≫ a) ≫ h := (Category.assoc _ _ _).symm
          _ = z ≫ h := congrArg (fun f => f ≫ h) hwa
          _ = p.val := hz
      · intro j hj
        by_cases he : j = i
        · subst j
          change τ i hj ≫ (V i).hom = (a ≫ h) ≫ Y.hom
          simp only [τ, dif_pos rfl]
          exact (pullback.condition (f := h ≫ Y.hom) (g := (V i).hom)).symm.trans
            (Category.assoc a h Y.hom).symm
        · change τ j hj ≫ (V j).hom = (a ≫ h) ≫ Y.hom
          simp only [τ, dif_neg he]
          rw [Category.assoc, hπ, ← Category.assoc]
      · intro j hj
        by_cases he : j = i
        · subst j
          simpa only [τ, dif_pos rfl] using hwb
        · simp only [τ, dif_neg he]
          rw [← Category.assoc, hwa]
          exact hzπ j _

end Ladic
