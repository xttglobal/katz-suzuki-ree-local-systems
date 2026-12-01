/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor

/-! Descent of a map which is constant on each inhabited fiber. Local
inhabitation, rather than a choice of global sections, supplies the cover. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- A natural map out of a locally inhabited sheaf, constant on each
section set, uniquely determines compatible sections of the target. -/
theorem sheaf_locallyConstantMap_exists_sections
    (P B : Sheaf J (Type w))
    (hP : ∀ U, sheafSectionsSieve P U ∈ J U)
    (α : P.obj ⟶ B.obj)
    (hα : ∀ U (p q : P.obj.obj U), α.app U p = α.app U q) :
    ∃ b : ∀ U : Cᵒᵖ, B.obj.obj U,
      (∀ {U V : Cᵒᵖ} (f : U ⟶ V), B.obj.map f (b U) = b V) ∧
      ∀ U (p : P.obj.obj U), α.app U p = b U := by
  classical
  have hB : Presieve.IsSheaf J B.obj :=
    (isSheaf_iff_isSheaf_of_type J B.obj).mp B.property
  have hex (U : C) : ∃! b : B.obj.obj (op U),
      ∀ (V : C) (f : V ⟶ U) (p : P.obj.obj (op V)),
        B.obj.map f.op b = α.app (op V) p := by
    let T := sheafSectionsSieve P U
    let a : Presieve.FamilyOfElements B.obj (T : Presieve U) :=
      fun V _ hf => α.app (op V) (Classical.choice hf)
    have ha : a.Compatible := by
      intro V W Z g h f k hf hk _
      change Nonempty (P.obj.obj (op V)) at hf
      change Nonempty (P.obj.obj (op W)) at hk
      exact (ConcreteCategory.congr_hom (α.naturality g.op)
        (Classical.choice hf)).symm.trans
          ((hα _ _ _).trans
            (ConcreteCategory.congr_hom (α.naturality h.op) (Classical.choice hk)))
    let b := (hB T (hP U)).amalgamate a ha
    refine ⟨b, ?_, ?_⟩
    · intro V f p
      exact ((hB T (hP U)).valid_glue ha f ⟨p⟩).trans (hα _ _ p)
    · intro c hc
      apply (hB T (hP U)).isSeparatedFor.ext
      intro V f hf
      exact (hc V f (Classical.choice hf)).trans
        ((hB T (hP U)).valid_glue ha f hf).symm
  let b : ∀ U : Cᵒᵖ, B.obj.obj U := fun U => (hex U.unop).choose
  have hb (U : C) (V : C) (f : V ⟶ U) (p : P.obj.obj (op V)) :
      B.obj.map f.op (b (op U)) = α.app (op V) p :=
    (hex U).choose_spec.1 V f p
  refine ⟨b, ?_, ?_⟩
  · intro U V f
    apply (hex V.unop).choose_spec.2
    intro W g p
    calc
      B.obj.map g.op (B.obj.map f (b U)) =
          B.obj.map (g ≫ f.unop).op (b U) := by
        rw [op_comp, CategoryTheory.Functor.map_comp]
        rfl
      _ = α.app (op W) p := hb U.unop W (g ≫ f.unop) p
  · intro U p
    have h := hb U.unop U.unop (𝟙 U.unop) p
    simpa only [op_id, CategoryTheory.Functor.map_id, types_id_apply] using h.symm

end Ladic
