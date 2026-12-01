/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorHomRestriction

/-! Action laws are equations of sheaf morphisms. A restriction faithful
on their domains detects these equations. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory Opposite
universe u v w u' v'
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (A : Sheaf K Ab.{w}) (P : Sheaf K (Type w))
  (m : (sheafCompose K (forget Ab.{w})).obj A ⊗ P ⟶ P)

/-- The endomorphism that acts by zero. -/
def sheafActionZeroMap : P ⟶ P where
  hom := {
    app U := ↾fun p => m.hom.app U ((0 : A.obj.obj U), p)
    naturality {U V} f := by
      apply ConcreteCategory.ext_apply
      intro p
      have h := congrArg (fun k => k ((0 : A.obj.obj U), p)) (m.hom.naturality f)
      change m.hom.app V (((A.obj.map f).hom (0 : A.obj.obj U)), P.obj.map f p) =
        P.obj.map f (m.hom.app U ((0 : A.obj.obj U), p)) at h
      change m.hom.app V ((0 : A.obj.obj V), P.obj.map f p) =
        P.obj.map f (m.hom.app U ((0 : A.obj.obj U), p))
      simpa only [map_zero] using h }

/-- Acting by the sum on the right-associated triple product. -/
def sheafActionAddMap :
    (sheafCompose K (forget Ab.{w})).obj A ⊗
      ((sheafCompose K (forget Ab.{w})).obj A ⊗ P) ⟶ P where
  hom := {
    app U := ↾fun (p : A.obj.obj U × (A.obj.obj U × P.obj.obj U)) =>
      m.hom.app U (p.1 + p.2.1, p.2.2)
    naturality {U V} f := by
      apply ConcreteCategory.ext_apply
      intro p
      change A.obj.obj U × (A.obj.obj U × P.obj.obj U) at p
      have h := congrArg (fun k => k (p.1 + p.2.1, p.2.2)) (m.hom.naturality f)
      change m.hom.app V ((A.obj.map f).hom (p.1 + p.2.1), P.obj.map f p.2.2) =
        P.obj.map f (m.hom.app U (p.1 + p.2.1, p.2.2)) at h
      change m.hom.app V ((A.obj.map f).hom p.1 + (A.obj.map f).hom p.2.1,
          P.obj.map f p.2.2) = P.obj.map f (m.hom.app U (p.1 + p.2.1, p.2.2))
      simpa only [map_add] using h }

/-- Iterated action on the same right-associated triple product. -/
def sheafActionIteratedMap :
    (sheafCompose K (forget Ab.{w})).obj A ⊗
      ((sheafCompose K (forget Ab.{w})).obj A ⊗ P) ⟶ P where
  hom := {
    app U := ↾fun (p : A.obj.obj U × (A.obj.obj U × P.obj.obj U)) =>
      m.hom.app U (p.1, m.hom.app U (p.2.1, p.2.2))
    naturality {U V} f := by
      apply ConcreteCategory.ext_apply
      intro p
      change A.obj.obj U × (A.obj.obj U × P.obj.obj U) at p
      have hm (a : A.obj.obj U) (q : P.obj.obj U) :
          m.hom.app V ((A.obj.map f).hom a, P.obj.map f q) =
            P.obj.map f (m.hom.app U (a, q)) :=
        congrArg (fun k => k (a, q)) (m.hom.naturality f)
      change m.hom.app V ((A.obj.map f).hom p.1,
          m.hom.app V ((A.obj.map f).hom p.2.1, P.obj.map f p.2.2)) =
        P.obj.map f (m.hom.app U (p.1, m.hom.app U (p.2.1, p.2.2)))
      rw [hm p.2.1 p.2.2]
      exact hm p.1 (m.hom.app U (p.2.1, p.2.2)) }

/-- Detect the zero-action law through restriction of endomorphisms. -/
theorem sheafAction_zero_of_restriction
    (F : C ⥤ D) [F.IsContinuous J K]
    (hfaith : Function.Injective
      ((F.sheafPushforwardContinuous (Type w) J K).map : (P ⟶ P) → _))
    (hzero : ∀ (U : Cᵒᵖ) (p : P.obj.obj (F.op.obj U)),
      m.hom.app (F.op.obj U) ((0 : A.obj.obj (F.op.obj U)), p) = p) :
    ∀ (V : Dᵒᵖ) (p : P.obj.obj V), m.hom.app V ((0 : A.obj.obj V), p) = p := by
  have h : sheafActionZeroMap A P m = 𝟙 P := by
    apply hfaith
    ext U p
    change m.hom.app (F.op.obj U) ((0 : A.obj.obj (F.op.obj U)), p) = p
    exact hzero U p
  intro V p
  exact congrArg (fun g : P ⟶ P => g.hom.app V p) h

/-- Detect associativity of the additive action through restriction of
maps out of its triple-product domain. -/
theorem sheafAction_add_of_restriction
    (F : C ⥤ D) [F.IsContinuous J K]
    (hfaith : Function.Injective
      ((F.sheafPushforwardContinuous (Type w) J K).map :
        ((sheafCompose K (forget Ab.{w})).obj A ⊗
          ((sheafCompose K (forget Ab.{w})).obj A ⊗ P) ⟶ P) → _))
    (hadd : ∀ (U : Cᵒᵖ) (a b : A.obj.obj (F.op.obj U))
        (p : P.obj.obj (F.op.obj U)),
      m.hom.app (F.op.obj U) (a + b, p) =
        m.hom.app (F.op.obj U) (a, m.hom.app (F.op.obj U) (b, p))) :
    ∀ (V : Dᵒᵖ) (a b : A.obj.obj V) (p : P.obj.obj V),
      m.hom.app V (a + b, p) = m.hom.app V (a, m.hom.app V (b, p)) := by
  have h : sheafActionAddMap A P m = sheafActionIteratedMap A P m := by
    apply hfaith
    ext U p
    change A.obj.obj (F.op.obj U) ×
      (A.obj.obj (F.op.obj U) × P.obj.obj (F.op.obj U)) at p
    change m.hom.app (F.op.obj U) (p.1 + p.2.1, p.2.2) =
      m.hom.app (F.op.obj U) (p.1, m.hom.app (F.op.obj U) (p.2.1, p.2.2))
    exact hadd U p.1 p.2.1 p.2.2
  intro V a b p
  exact congrArg (fun g : (sheafCompose K (forget Ab.{w})).obj A ⊗
    ((sheafCompose K (forget Ab.{w})).obj A ⊗ P) ⟶ P => g.hom.app V (a, (b, p))) h

end Ladic
