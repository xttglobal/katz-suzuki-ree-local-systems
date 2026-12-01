/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor
public import Ladic.CounitHomDescent

/-! Equivariant morphisms descend whenever carrier morphisms descend and
restriction detects equations on the action domain. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
universe u v w u' v'
namespace Ladic
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}

theorem AbelianSheafTorsor.Hom.ext {A : Sheaf K Ab.{w}}
    {P Q : AbelianSheafTorsor A} {f g : AbelianSheafTorsor.Hom P Q}
    (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The action as a morphism of set sheaves. -/
def AbelianSheafTorsor.actionMap {A : Sheaf K Ab.{w}} (P : AbelianSheafTorsor A) :
    (sheafCompose K (forget Ab.{w})).obj A ⊗ P.carrier ⟶ P.carrier where
  hom := {
    app U := ↾fun p => P.act p.1 p.2
    naturality {U V} f := by
      apply ConcreteCategory.ext_apply
      intro p
      exact (P.act_naturality f p.1 p.2).symm }

/-- Recover an equivariant morphism from restricted carrier data. The two
map hypotheses concern ordinary set-sheaf morphisms, not torsors. -/
theorem torsorHom_existsUnique_of_restricted
    (F : C ⥤ D) [F.IsContinuous J K] {A : Sheaf K Ab.{w}}
    (P Q : AbelianSheafTorsor A)
    (hset : Function.Bijective
      ((F.sheafPushforwardContinuous (Type w) J K).map :
        (P.carrier ⟶ Q.carrier) → _))
    (hact : Function.Injective
      ((F.sheafPushforwardContinuous (Type w) J K).map :
        ((sheafCompose K (forget Ab.{w})).obj A ⊗ P.carrier ⟶ Q.carrier) → _))
    (f : (F.sheafPushforwardContinuous (Type w) J K).obj P.carrier ⟶
      (F.sheafPushforwardContinuous (Type w) J K).obj Q.carrier)
    (hf : ∀ (U : Cᵒᵖ) (a : A.obj.obj (F.op.obj U))
      (p : P.carrier.obj.obj (F.op.obj U)),
      f.hom.app U (P.act a p) = Q.act a (f.hom.app U p)) :
    ∃! h : AbelianSheafTorsor.Hom P Q,
      (F.sheafPushforwardContinuous (Type w) J K).map h.hom = f := by
  obtain ⟨t, ht⟩ := hset.2 f
  have ht' (U : Cᵒᵖ) (p : P.carrier.obj.obj (F.op.obj U)) :
      t.hom.app (F.op.obj U) p = f.hom.app U p :=
    congrArg (fun k => k.hom.app U p) ht
  have he : P.actionMap ≫ t = (𝟙 _ ⊗ₘ t) ≫ Q.actionMap := by
    apply hact
    ext U p
    change A.obj.obj (F.op.obj U) × P.carrier.obj.obj (F.op.obj U) at p
    change t.hom.app (F.op.obj U) (P.act p.1 p.2) =
      Q.act p.1 (t.hom.app (F.op.obj U) p.2)
    rw [ht', ht']
    exact hf U p.1 p.2
  let h : AbelianSheafTorsor.Hom P Q := {
    hom := t
    equivariant {U} a p :=
      congrArg (fun k : (sheafCompose K (forget Ab.{w})).obj A ⊗ P.carrier ⟶
        Q.carrier => k.hom.app U (a, p)) he }
  refine ⟨h, ht, ?_⟩
  intro k hk
  have hkt : k.hom = h.hom := hset.1 (hk.trans ht.symm)
  exact AbelianSheafTorsor.Hom.ext hkt

end Ladic
