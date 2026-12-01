/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Extensive

@[expose] public section

/-! # Splitting the torsor over its own cover

For every object V over a finite torsor U, the local deck graphs identify
U × V as a coproduct of copies of V. This follows by pulling back the
canonical torsor coproduct in schemes; all graph squares are proved to be
pullbacks. It will give the coefficient trivialization over U.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
section Category
variable {C : Type u} [Category.{v} C] [HasBinaryProducts C]
  {U V : C} {G : Type w} [Group G]

noncomputable def localDeckGraph (a : G →* Aut U) (f : V ⟶ U) (g : G) : V ⟶ U ⨯ V :=
  prod.lift (f ≫ (a g).hom) (𝟙 V)

theorem localDeckGraph_isPullback (a : G →* Aut U) (f : V ⟶ U) (g : G) :
    IsPullback (localDeckGraph a f g) (f ≫ (a g).hom)
      (prod.map (𝟙 U) f) (prod.lift (𝟙 U) (a g).inv) := by
  have hcomm : localDeckGraph a f g ≫ prod.map (𝟙 U) f =
      (f ≫ (a g).hom) ≫ prod.lift (𝟙 U) (a g).inv := by
    apply prod.hom_ext <;> simp [localDeckGraph, Category.assoc]
  apply IsPullback.of_isLimit (c := PullbackCone.mk _ _ hcomm)
  refine PullbackCone.IsLimit.mk hcomm (fun s => s.fst ≫ prod.snd) ?_ ?_ ?_
  · intro s
    have h₁ := s.condition =≫ prod.fst
    have h₂ := s.condition =≫ prod.snd
    simp only [Category.assoc, prod.map_fst, prod.map_snd, prod.lift_fst,
      prod.lift_snd, Category.comp_id] at h₁ h₂
    apply prod.hom_ext
    · simp only [localDeckGraph, Category.assoc, prod.lift_fst]
      have hh := h₂ =≫ (a g).hom
      simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id, h₁] using hh
    · simp only [localDeckGraph, Category.assoc, prod.lift_snd, Category.comp_id]
  · intro s
    have h₂ := s.condition =≫ prod.snd
    simp only [Category.assoc, prod.map_snd, prod.lift_snd] at h₂
    have hh := h₂ =≫ (a g).hom
    simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using hh
  · intro s m hm hn
    have h := hm =≫ prod.snd
    simpa only [localDeckGraph, Category.assoc, prod.lift_snd, Category.comp_id] using h

end Category

section Schemes
variable {X : Scheme.{u}} {U V : X.ProEt} {G : Type w} [Group G] [Finite G]
set_option backward.isDefEq.respectTransparency false

noncomputable def localDeckCofan (a : G →* Aut U) (f : V ⟶ U) :
    Cofan (fun _ : G => V.left) :=
  Cofan.mk (U ⨯ V).left (fun g => (localDeckGraph a f g).left)

noncomputable def localDeckCofanIsColimit (a : G →* Aut U)
    [IsIso (proetaleDeckMap a)] (f : V ⟶ U) : IsColimit (localDeckCofan a f) := by
  let c : Cofan (fun _ : G => U.left) :=
    Cofan.mk (U ⨯ U).left (fun g => (prod.lift (𝟙 U) (a g).inv).left)
  haveI : IsIso (Sigma.desc c.inj) :=
    inferInstanceAs (IsIso (proetaleDeckMap a))
  have hc : IsColimit c := Cofan.isColimitOfIsIsoSigmaDesc c
  have hu := FinitaryPreExtensive.isUniversal_finiteCoproducts hc
  apply Classical.choice
  apply hu (localDeckCofan a f) (Discrete.natTrans (fun g => (f ≫ (a g.as).hom).left))
    (prod.map (𝟙 U) f).left
  · ext ⟨g⟩
    exact ((ProEt.forget X ⋙ Over.forget X).congr_map
      (localDeckGraph_isPullback a f g).w).symm
  · exact .of_discrete _
  · intro ⟨g⟩
    exact (localDeckGraph_isPullback a f g).map (ProEt.forget X ⋙ Over.forget X)

end Schemes
end Ladic
