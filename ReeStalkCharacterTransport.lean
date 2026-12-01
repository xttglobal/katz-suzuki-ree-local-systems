/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointDescent

/-! Equivariance of a comparison along an isomorphism of coefficient
sheaves. Prove it before specializing the stalk functor and the curve. -/
noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory
universe u v w
variable {E : Type} [Field E] {D : Type u} [Category.{v} D]
  (S : D ⥤ ModuleCat.{w} E) {A B : D} (e : A ≅ B)

def viaCharacter {W : Type*} [AddCommGroup W] [Module E W] (g : S.obj B ≃ₗ[E] W) :
    S.obj A ≃ₗ[E] W := (S.mapIso e).toLinearEquiv.trans g

theorem characterPointwise (a : S ⟶ S) (x : S.obj A) :
    (S.map e.hom) ((a.app A) x) = (a.app B) ((S.map e.hom) x) :=
  ConcreteCategory.congr_hom (a.naturality e.hom).symm x

theorem viaCharacter_equivariant {W H : Type*} [AddCommGroup W] [Module E W]
    (g : S.obj B ≃ₗ[E] W) (a : S ⟶ S) (includeW : W → H) (b : H → H)
    (h : ∀ z : S.obj B, includeW (g ((a.app B) z)) = b (includeW (g z)))
    (x : S.obj A) :
    includeW (viaCharacter S e g ((a.app A) x)) = b (includeW (viaCharacter S e g x)) :=
  (congrArg (fun z => includeW (g z)) (characterPointwise S e a x)).trans (h _)

/-- Naturality, kept in the functor category until after specialization. -/
def SectionsCommute (a : S ⟶ S) : Prop := ∀ x : S.obj A,
  (S.map e.hom) ((a.app A) x) = (a.app B) ((S.map e.hom) x)

theorem sectionsCommute (a : S ⟶ S) : SectionsCommute S e a := characterPointwise S e a

def FillingCompatible {W H : Type*} [AddCommGroup W] [Module E W]
    (g : S.obj A ≃ₗ[E] W) (a : S ⟶ S) (includeW : W → H) (b : H → H) : Prop :=
  ∀ x : S.obj A, includeW (g ((a.app A) x)) = b (includeW (g x))

theorem fillingCompatible_viaCharacter {W H : Type*} [AddCommGroup W] [Module E W]
    (g : S.obj B ≃ₗ[E] W) (a : S ⟶ S) (includeW : W → H) (b : H → H)
    (h : FillingCompatible S g a includeW b) :
    FillingCompatible S (viaCharacter S e g) a includeW b :=
  viaCharacter_equivariant S e g a includeW b h

end Ree.FourierGrossStalk
