/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.RingedAdjointPresheaf
public import Ladic.AdjunctionFaithfulHomEquiv
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Adjunction.Restrict

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
universe uC vC uD vD r m
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
  {H : D ⥤ C} {F : C ⥤ D} (adj : H ⊣ F)
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (S : Sheaf J RingCat.{r}) (R : Sheaf K RingCat.{r}) (ψ : H.op ⋙ S.obj ⟶ R.obj)
  [Presheaf.IsLocallyInjective K ψ] [Presheaf.IsLocallySurjective K ψ]
  [HasWeakSheafify K Ab.{m}] [K.WEqualsLocallyBijective Ab.{m}]

/-- Sheafification along the canonical locally bijective coefficient map,
after precomposition with the site left adjoint. -/
noncomputable def ringedAdjointPresheafToSheaf :
    PresheafOfModules.{m} S.obj ⥤ SheafOfModules.{m} R := by
  let _ := adj
  exact PresheafOfModules.pushforward₀ H S.obj ⋙ PresheafOfModules.sheafification ψ

noncomputable def ringedAdjointPresheafToSheafHomEquiv
    (M : PresheafOfModules.{m} S.obj) (N : SheafOfModules.{m} R) :
    ((ringedAdjointPresheafToSheaf adj S R ψ).obj M ⟶ N) ≃
      (M ⟶ (PresheafOfModules.pushforward
        (adjointPresheafRingMap adj S.obj R.obj ψ)).obj N.val) :=
  (PresheafOfModules.sheafificationHomEquiv ψ).trans
    (adjointModulePresheafHomEquiv adj S.obj R.obj ψ M N.val)

/-- Compatibility retains the additive adjunction, including its
specified unit, rather than only comparing the underlying objects. -/
theorem ringedAdjointPresheafToSheafHomEquiv_forget
    (M : PresheafOfModules.{m} S.obj) (N : SheafOfModules.{m} R)
    (f : (ringedAdjointPresheafToSheaf adj S R ψ).obj M ⟶ N) :
    (PresheafOfModules.toPresheaf S.obj).map
        (ringedAdjointPresheafToSheafHomEquiv adj S R ψ M N f) =
      (((adj.op).whiskerLeft Ab.{m}).comp
        (sheafificationAdjunction K Ab.{m})).homEquiv M.presheaf
          ((SheafOfModules.toSheaf R).obj N) ((SheafOfModules.toSheaf R).map f) := by
  rw [Adjunction.comp_homEquiv]
  change ((adj.op).whiskerLeft Ab.{m}).homEquiv M.presheaf N.val.presheaf
      ((PresheafOfModules.toPresheaf _).map
        (PresheafOfModules.sheafificationHomEquiv ψ f)) = _
  rw [PresheafOfModules.toPresheaf_map_sheafificationHomEquiv]
  rfl

theorem ringedAdjointPresheafToSheafHomEquiv_symm_forget
    (M : PresheafOfModules.{m} S.obj) (N : SheafOfModules.{m} R)
    (g : M ⟶ (PresheafOfModules.pushforward
      (adjointPresheafRingMap adj S.obj R.obj ψ)).obj N.val) :
    (SheafOfModules.toSheaf R).map
        ((ringedAdjointPresheafToSheafHomEquiv adj S R ψ M N).symm g) =
      ((((adj.op).whiskerLeft Ab.{m}).comp
        (sheafificationAdjunction K Ab.{m})).homEquiv M.presheaf
          ((SheafOfModules.toSheaf R).obj N)).symm
            ((PresheafOfModules.toPresheaf S.obj).map g) := by
  apply ((((adj.op).whiskerLeft Ab.{m}).comp
    (sheafificationAdjunction K Ab.{m})).homEquiv M.presheaf
      ((SheafOfModules.toSheaf R).obj N)).injective
  rw [← ringedAdjointPresheafToSheafHomEquiv_forget, Equiv.apply_symm_apply,
    Equiv.apply_symm_apply]

/-- The ringed inverse-image construction is left adjoint to the specified
module direct image already before restricting the source to sheaves. -/
noncomputable def ringedAdjointPresheafToSheafAdjunction :
    ringedAdjointPresheafToSheaf adj S R ψ ⊣
      SheafOfModules.forget R ⋙ PresheafOfModules.pushforward
        (adjointPresheafRingMap adj S.obj R.obj ψ) :=
  adjunctionOfFaithfulHomEquiv
    (ringedAdjointPresheafToSheaf adj S R ψ)
    (SheafOfModules.forget R ⋙ PresheafOfModules.pushforward
      (adjointPresheafRingMap adj S.obj R.obj ψ))
    (PresheafOfModules.toPresheaf S.obj) (SheafOfModules.toSheaf R)
    (((adj.op).whiskerLeft Ab.{m}).comp (sheafificationAdjunction K Ab.{m}))
    (Iso.refl _) (Iso.refl _)
    (ringedAdjointPresheafToSheafHomEquiv adj S R ψ)
    (fun M N f => by
      simp only [Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
        Category.comp_id, Category.id_comp]
      exact ringedAdjointPresheafToSheafHomEquiv_forget adj S R ψ M N f)

variable [F.IsContinuous J K]

def ringedAdjointSheafRingMap : S ⟶ (F.sheafPushforwardContinuous RingCat.{r} J K).obj R :=
  ⟨adjointPresheafRingMap adj S.obj R.obj ψ⟩

noncomputable def ringedAdjointSheafPullback :
    SheafOfModules.{m} S ⥤ SheafOfModules.{m} R :=
  SheafOfModules.forget S ⋙ ringedAdjointPresheafToSheaf adj S R ψ

noncomputable def ringedAdjointSheafAdjunction :
    ringedAdjointSheafPullback adj S R ψ ⊣
      SheafOfModules.pushforward (ringedAdjointSheafRingMap adj S R ψ) :=
  (ringedAdjointPresheafToSheafAdjunction adj S R ψ).restrictFullyFaithful
    (SheafOfModules.fullyFaithfulForget S) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

/-- The explicit module inverse image forgets to precomposition followed
by ordinary additive sheafification, with no scalar-extension remainder. -/
noncomputable def ringedAdjointSheafPullbackForgetIso :
    ringedAdjointSheafPullback adj S R ψ ⋙ SheafOfModules.toSheaf R ≅
      SheafOfModules.toSheaf S ⋙ sheafToPresheaf J Ab.{m} ⋙
        (Functor.whiskeringLeft _ _ Ab.{m}).obj H.op ⋙ presheafToSheaf K Ab.{m} :=
  Iso.refl _

/-- The canonical module unit, after forgetting scalars and sheaf structure,
is exactly the unit of precomposition followed by additive sheafification. -/
theorem ringedAdjointSheafAdjunction_unit_forget
    (M : SheafOfModules.{m} S) :
    (PresheafOfModules.toPresheaf S.obj).map
        (((ringedAdjointSheafAdjunction adj S R ψ).unit.app M).val) =
      (((adj.op).whiskerLeft Ab.{m}).comp
        (sheafificationAdjunction K Ab.{m})).unit.app M.val.presheaf := by
  change (PresheafOfModules.toPresheaf S.obj).map
    ((SheafOfModules.forget S).map
      ((ringedAdjointSheafAdjunction adj S R ψ).unit.app M)) = _
  rw [ringedAdjointSheafAdjunction, Adjunction.map_restrictFullyFaithful_unit_app]
  simp only [Iso.refl_hom, NatTrans.id_app, Functor.map_id, Category.comp_id]
  change (PresheafOfModules.toPresheaf S.obj).map
    (ringedAdjointPresheafToSheafHomEquiv adj S R ψ M.val _ (𝟙 _)) = _
  rw [ringedAdjointPresheafToSheafHomEquiv_forget,
    (SheafOfModules.toSheaf R).map_id]
  exact (((adj.op).whiskerLeft Ab.{m}).comp
    (sheafificationAdjunction K Ab.{m})).homEquiv_id M.val.presheaf

end Ladic
