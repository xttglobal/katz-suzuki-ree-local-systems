/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorHomRestriction
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

/-! Simple transitivity is exactly invertibility of the action graph. This lets
inverse image transport torsors using finite products and epimorphisms, without
introducing a separate notion of cohomology or assuming classification. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (A : Sheaf J Ab.{w}) (P : Sheaf J (Type w))

/-- The action graph `(a,p) ↦ (a • p,p)` of a natural action. -/
def sheafActionGraph
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P) :
    (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P ⊗ P :=
  lift m (snd _ _)

@[simp] theorem sheafActionGraph_app
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P)
    (U : Cᵒᵖ) (a : A.obj.obj U) (p : P.obj.obj U) :
    (sheafActionGraph A P m).hom.app U (a, p) = (m.hom.app U (a, p), p) := rfl

/-- An invertible action graph gives the unique element carrying p to q. -/
theorem sheafActionGraph_existsUnique
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P)
    [IsIso (sheafActionGraph A P m)] (U : Cᵒᵖ) (p q : P.obj.obj U) :
    ∃! a : A.obj.obj U, m.hom.app U (a, p) = q := by
  have hb := ConcreteCategory.bijective_of_isIso ((sheafActionGraph A P m).hom.app U)
  obtain ⟨⟨a, t⟩, hat⟩ := hb.2 (q, p)
  have ht : t = p := congrArg Prod.snd hat
  subst t
  have ha : m.hom.app U (a, p) = q := congrArg Prod.fst hat
  refine ⟨a, ha, ?_⟩
  intro b hb'
  have he : (sheafActionGraph A P m).hom.app U (b, p) =
      (sheafActionGraph A P m).hom.app U (a, p) :=
    Prod.ext (hb'.trans ha.symm) rfl
  exact congrArg Prod.fst (hb.1 he)

/-- Pointwise simple transitivity makes the sheaf action graph invertible. -/
theorem sheafActionGraph_isIso
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P)
    (h : ∀ (U : Cᵒᵖ) (p q : P.obj.obj U),
      ∃! a : A.obj.obj U, m.hom.app U (a, p) = q) :
    IsIso (sheafActionGraph A P m) := by
  haveI (U : Cᵒᵖ) : IsIso ((sheafActionGraph A P m).hom.app U) := by
    apply (CategoryTheory.isIso_iff_bijective _).mpr
    constructor
    · rintro ⟨a, p⟩ ⟨b, q⟩ hab
      have hp : p = q := congrArg Prod.snd hab
      subst q
      have ha : a = b := (h U p (m.hom.app U (a, p))).unique rfl
        (congrArg Prod.fst hab).symm
      exact Prod.ext ha rfl
    · rintro ⟨q, p⟩
      obtain ⟨a, ha, _⟩ := h U p q
      exact ⟨(a, p), Prod.ext ha rfl⟩
  haveI : IsIso (sheafActionGraph A P m).hom := NatIso.isIso_of_isIso_app _
  exact (ObjectProperty.isIso_hom_iff _).mp inferInstance

/-- The graph criterion does not impose global nonemptiness. -/
theorem sheafActionGraph_isIso_iff
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P) :
    IsIso (sheafActionGraph A P m) ↔
      ∀ (U : Cᵒᵖ) (p q : P.obj.obj U),
        ∃! a : A.obj.obj U, m.hom.app U (a, p) = q := by
  constructor
  · intro hm
    letI := hm
    exact sheafActionGraph_existsUnique A P m
  · exact sheafActionGraph_isIso A P m

/-- Package a natural action as a torsor using its action-graph
isomorphism and the local section condition. -/
def torsorOfActionGraphIso
    (m : (sheafCompose J (forget Ab.{w})).obj A ⊗ P ⟶ P)
    (hzero : ∀ (U : Cᵒᵖ) (p : P.obj.obj U),
      m.hom.app U ((0 : A.obj.obj U), p) = p)
    (hadd : ∀ (U : Cᵒᵖ) (a b : A.obj.obj U) (p : P.obj.obj U),
      m.hom.app U (a + b, p) = m.hom.app U (a, m.hom.app U (b, p)))
    [IsIso (sheafActionGraph A P m)]
    (hloc : ∀ U, sheafSectionsSieve P U ∈ J U) : AbelianSheafTorsor A where
  carrier := P
  act {U} a p := m.hom.app U (a, p)
  zero_act {U} p := hzero U p
  add_act {U} a b p := hadd U a b p
  act_naturality {U V} f a p :=
    (congrArg (fun k => k (a, p)) (m.hom.naturality f)).symm
  existsUnique_act {U} p q := sheafActionGraph_existsUnique A P m U p q
  locally_nonempty := hloc

/-- Torsors satisfy the action-graph criterion. -/
theorem AbelianSheafTorsor.actionGraph_isIso (T : AbelianSheafTorsor A) :
    IsIso (sheafActionGraph A T.carrier T.actionMap) :=
  sheafActionGraph_isIso A T.carrier T.actionMap (fun _ p q => T.existsUnique_act p q)

end Ladic
