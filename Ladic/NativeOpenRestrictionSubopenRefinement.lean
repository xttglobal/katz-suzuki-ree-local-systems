/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeOpenRestrictionSubopenHom
import Ladic.NativeOpenRestrictionPullbackComposition

/-! Restricting a chart morphism to a finer open chart retains its maps
on original subopens. The proof uses the section transport and the
original restriction composition comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X Y Z : Scheme.{u}} (j : Y ⟶ X) (r : Z ⟶ Y)
  [IsOpenImmersion j] [IsOpenImmersion r]

theorem nativeOpenRefinedChartPreimage (W : X.Opens)
    (hW : W ≤ (r ≫ j).opensRange) :
    r ''ᵁ r ⁻¹ᵁ j ⁻¹ᵁ W = j ⁻¹ᵁ W := by
  have he : j ⁻¹ᵁ (r ≫ j).opensRange = r.opensRange := by
    rw [Scheme.Hom.opensRange_comp, j.preimage_image_eq]
  have hs : j ⁻¹ᵁ W ≤ r.opensRange :=
    (j.preimage_mono hW).trans he.le
  exact (r.image_preimage_eq_opensRange_inf _).trans (inf_eq_right.mpr hs)

theorem nativeOpenRestrictionSubopenHom_refinement {M N : X.Modules}
    (p : M.restrict j ⟶ N.restrict j) (W : X.Opens)
    (hW : W ≤ (r ≫ j).opensRange) (hJ : W ≤ j.opensRange) :
    (nativeOpenRestrictionSubopenHom (r ≫ j)
      (((Scheme.Modules.restrictFunctorComp r j).app M).hom ≫
        (Scheme.Modules.restrictFunctor r).map p ≫
          ((Scheme.Modules.restrictFunctorComp r j).app N).inv)).app
        (op ⟨W, hW⟩) =
      (nativeOpenRestrictionSubopenHom j p).app (op ⟨W, hJ⟩) := by
  let V : Z.Opens := r ⁻¹ᵁ j ⁻¹ᵁ W
  let A : Y.Opens := r ''ᵁ V
  let B : Y.Opens := j ⁻¹ᵁ W
  have e : A = B := nativeOpenRefinedChartPreimage j r W hW
  let a := (eqToHom (nativeOpenChartImagePreimage (r ≫ j) W hW)).op
  let b := (eqToHom (Scheme.Hom.comp_image r j V).symm).op
  let c := (eqToHom (nativeOpenChartImagePreimage j W hJ)).op
  let d := (eqToHom e).op
  let dx := (j.opensFunctor.map d.unop).op
  let C := Scheme.Modules.restrictFunctorComp r j
  let J₁ : Γ(M.restrict (r ≫ j), V) ≅ Γ((M.restrict j).restrict r, V) :=
    ((Scheme.Modules.toPresheaf Z).mapIso (C.app M)).app (op V)
  let J₂ : Γ(N.restrict (r ≫ j), V) ≅ Γ((N.restrict j).restrict r, V) :=
    ((Scheme.Modules.toPresheaf Z).mapIso (C.app N)).app (op V)
  let S₁ := nativeOpenRestrictionSubopenSectionIso (r ≫ j) M W hW
  let S₂ := nativeOpenRestrictionSubopenSectionIso (r ≫ j) N W hW
  let T₁ := nativeOpenRestrictionSubopenSectionIso j M W hJ
  let T₂ := nativeOpenRestrictionSubopenSectionIso j N W hJ
  let D₁ : Γ(M.restrict j, B) ≅ Γ(M.restrict j, A) :=
    (M.restrict j).presheaf.mapIso (eqToIso e).op
  let D₂ : Γ(N.restrict j, B) ≅ Γ(N.restrict j, A) :=
    (N.restrict j).presheaf.mapIso (eqToIso e).op
  have hJ₁ : J₁.hom = M.presheaf.map b := by
    change ((Scheme.Modules.restrictFunctorComp r j).hom.app M).app V = _
    rw [Scheme.Modules.restrictFunctorComp_hom_app_app]
  have hJ₂ : J₂.hom = N.presheaf.map b := by
    change ((Scheme.Modules.restrictFunctorComp r j).hom.app N).app V = _
    rw [Scheme.Modules.restrictFunctorComp_hom_app_app]
  have h₁ : S₁ ≪≫ J₁ = T₁ ≪≫ D₁ := by
    apply Iso.ext
    change M.presheaf.map a ≫ J₁.hom = M.presheaf.map c ≫ M.presheaf.map dx
    rw [hJ₁]
    have hab : a ≫ b = c ≫ dx := Subsingleton.elim _ _
    exact (M.presheaf.map_comp a b).symm.trans
      ((congrArg (fun t => M.presheaf.map t) hab).trans (M.presheaf.map_comp c dx))
  have h₂ : S₂ ≪≫ J₂ = T₂ ≪≫ D₂ := by
    apply Iso.ext
    change N.presheaf.map a ≫ J₂.hom = N.presheaf.map c ≫ N.presheaf.map dx
    rw [hJ₂]
    have hab : a ≫ b = c ≫ dx := Subsingleton.elim _ _
    exact (N.presheaf.map_comp a b).symm.trans
      ((congrArg (fun t => N.presheaf.map t) hab).trans (N.presheaf.map_comp c dx))
  have h₁h : S₁.hom ≫ J₁.hom = T₁.hom ≫ D₁.hom := congrArg Iso.hom h₁
  have h₂i : J₂.inv ≫ S₂.inv = D₂.inv ≫ T₂.inv := congrArg Iso.inv h₂
  have hp := p.mapPresheaf.naturality d
  change D₁.hom ≫ p.app A = p.app B ≫ D₂.hom at hp
  change S₁.hom ≫
      (J₁.hom ≫ p.app A ≫ J₂.inv) ≫ S₂.inv = T₁.hom ≫ p.app B ≫ T₂.inv
  calc
    _ = (S₁.hom ≫ J₁.hom) ≫ p.app A ≫ (J₂.inv ≫ S₂.inv) := by
      simp only [Category.assoc]
    _ = (T₁.hom ≫ D₁.hom) ≫ p.app A ≫ (D₂.inv ≫ T₂.inv) := by rw [h₁h, h₂i]
    _ = T₁.hom ≫ p.app B ≫ T₂.inv := by
      have he := congrArg (fun t => T₁.hom ≫ t ≫ D₂.inv ≫ T₂.inv) hp
      simpa only [Category.assoc, Iso.hom_inv_id_assoc] using he

theorem nativeOpenRestrictionSubopenHom_equalChart {X Y : Scheme.{u}}
    {f g : Y ⟶ X} [IsOpenImmersion f] [IsOpenImmersion g] (h : f = g)
    {M N : X.Modules} (p : M.restrict g ⟶ N.restrict g)
    (W : X.Opens) (hF : W ≤ f.opensRange) (hG : W ≤ g.opensRange) :
    (nativeOpenRestrictionSubopenHom f
      (((Scheme.Modules.restrictFunctorCongr h).app M).hom ≫ p ≫
        ((Scheme.Modules.restrictFunctorCongr h).app N).inv)).app (op ⟨W, hF⟩) =
      (nativeOpenRestrictionSubopenHom g p).app (op ⟨W, hG⟩) := by
  subst g
  have hc : (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).hom =
      𝟙 (Scheme.Modules.restrictFunctor f) := by
    apply NatTrans.ext
    funext P
    apply Scheme.Modules.hom_ext
    intro U
    rw [Scheme.Modules.restrictFunctorCongr_hom_app_app]
    change P.presheaf.map (eqToHom (rfl : f ''ᵁ U = f ''ᵁ U)).op = 𝟙 _
    rw [eqToHom_refl, CategoryTheory.op_id, P.presheaf.map_id]
  have hi : (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).inv =
      𝟙 (Scheme.Modules.restrictFunctor f) := by
    calc
      _ = (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).inv ≫
          (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).hom := by
        rw [hc, Category.comp_id]
      _ = 𝟙 _ := (Scheme.Modules.restrictFunctorCongr (rfl : f = f)).inv_hom_id
  have hm : ((Scheme.Modules.restrictFunctorCongr (rfl : f = f)).app M).hom =
      𝟙 (M.restrict f) := congrArg (fun t => t.app M) hc
  have hn : ((Scheme.Modules.restrictFunctorCongr (rfl : f = f)).app N).inv =
      𝟙 (N.restrict f) := congrArg (fun t => t.app N) hi
  have hp : ((Scheme.Modules.restrictFunctorCongr (rfl : f = f)).app M).hom ≫ p ≫
      ((Scheme.Modules.restrictFunctorCongr (rfl : f = f)).app N).inv = p := by
    rw [hm, hn, Category.id_comp, Category.comp_id]
  exact congrArg (fun t => (nativeOpenRestrictionSubopenHom f t).app (op ⟨W, hF⟩)) hp

end Ladic
