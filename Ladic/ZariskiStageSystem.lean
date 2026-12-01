/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ZariskiStageCover
public import Ladic.StagePushoutDiagram
public import Ladic.EtaleKanFilteredColimit

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An affine Zariski cover of an étale algebra consists of étale R-algebras. -/
theorem commAlg_zariskiCover_etale (R : Type u) [CommRing R]
    {B : CommAlgCat.{u} R} (hB : Algebra.Etale R B)
    {K : Type u} (A : K → CommAlgCat.{u} R) (q : ∀ k, B ⟶ A k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (A k)))
      (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of B))) :
    ∀ k, Algebra.Etale R (A k) ∧ (q k).hom.toRingHom.Etale := by
  intro k
  haveI : IsOpenImmersion (Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) :=
    ((ofArrows_mem_precoverage_iff _).mp hcover).2 k
  have he : (q k).hom.toRingHom.Etale :=
    (HasRingHomProperty.Spec_iff (P := @Etale)
      (φ := CommRingCat.ofHom (q k).hom.toRingHom)).mp inferInstance
  have hh := RingHom.Etale.stableUnderComposition (algebraMap R B)
    (q k).hom.toRingHom (RingHom.etale_algebraMap.mpr hB) he
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hh
  exact ⟨RingHom.etale_algebraMap.mp hh, he⟩

/-- Every stage of the base-changed family is again a Zariski cover. -/
theorem stagePushout_zariskiCover (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R) (i : J)
    {K : Type u} (A : K → CommAlgCat.{u} R) (q : ∀ k, F.obj i ⟶ A k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (A k)))
      (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of (F.obj i)))) (j : Under i) :
    Presieve.ofArrows
      (fun k => Spec (.of ((stagePushoutDiagram F i (q k)).obj j)))
      (fun k => Spec.map (CommRingCat.ofHom ((stagePushoutMap F i (q k)).app j).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of (F.obj j.right))) := by
  apply Precoverage.mem_coverings_of_isPullback _ hcover
    (Spec.map (CommRingCat.ofHom (F.map j.hom).hom.toRingHom)) _
    (fun k => Spec.map (CommRingCat.ofHom (pushout.inr (F.map j.hom) (q k)).hom.toRingHom))
  intro k
  exact (Scheme.Spec.map_isPullback
    ((forget₂ (CommAlgCat R) CommRingCat).map_isPushout
      (IsPushout.of_hasPushout (F.map j.hom) (q k))).op).flip

/-- The components of a Zariski covering tail are all étale over R. -/
theorem stagePushout_zariskiCover_etale (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)
    (hF : ∀ j, Algebra.Etale R (F.obj j)) (i : J)
    {K : Type u} (A : K → CommAlgCat.{u} R) (q : ∀ k, F.obj i ⟶ A k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (A k)))
      (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of (F.obj i)))) (j : Under i) :
    ∀ k, Algebra.Etale R ((stagePushoutDiagram F i (q k)).obj j) :=
  fun k => (commAlg_zariskiCover_etale R (hF j.right) _ _
    (stagePushout_zariskiCover R F i A q hcover j) k).1

/-- A descended component has its target algebra as a filtered colimit
of the base-changed stage family. -/
noncomputable def stagePushoutCoconeAtTarget (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)
    (c : Cocone F) (i : J) {A T : CommAlgCat.{u} R}
    (q : F.obj i ⟶ A) (g : c.pt ⟶ T) (t : A ⟶ T)
    (h : IsPushout (c.ι.app i) q g t) : Cocone (stagePushoutDiagram F i q) :=
  (stagePushoutCocone F i q c).extend h.isoPushout.inv

noncomputable def stagePushoutCoconeAtTarget_isColimit (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommAlgCat.{u} R)
    (c : Cocone F) (hc : IsColimit c) (i : J) {A T : CommAlgCat.{u} R}
    (q : F.obj i ⟶ A) (g : c.pt ⟶ T) (t : A ⟶ T)
    (h : IsPushout (c.ι.app i) q g t) :
    IsColimit (stagePushoutCoconeAtTarget R F c i q g t h) :=
  IsColimit.extendIso (s := stagePushoutCocone F i q c) h.isoPushout.inv
    (stagePushoutCocone_isColimit F i q c hc)

/-- The component colimit cocone retains the original covering map. -/
theorem stagePushoutCoconeAtTarget_compatibility (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] (F : J ⥤ CommAlgCat.{u} R)
    (c : Cocone F) (i : J) {A T : CommAlgCat.{u} R}
    (q : F.obj i ⟶ A) (g : c.pt ⟶ T) (t : A ⟶ T)
    (h : IsPushout (c.ι.app i) q g t) (j : Under i) :
    c.ι.app j.right ≫ g = (stagePushoutMap F i q).app j ≫
      (stagePushoutCoconeAtTarget R F c i q g t h).ι.app j := by
  change c.ι.app j.right ≫ g = (stagePushoutMap F i q).app j ≫
    ((stagePushoutCocone F i q c).ι.app j ≫ h.isoPushout.inv)
  rw [← Category.assoc, ← stagePushoutCocone_compatibility F i q c j,
    Category.assoc, h.inl_isoPushout_inv]
  rfl

/-- The presheaf extension evaluates each descended component by the
filtered colimit of its covering-stage values. -/
noncomputable def etaleKan_zariskiComponent_isColimit (R : Type u) [CommRing R]
    (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ CommAlgCat.{u} R)
    (c : Cocone F) (hc : IsColimit c) (i : J) {A T : CommAlgCat.{u} R}
    (q : F.obj i ⟶ A) (g : c.pt ⟶ T) (t : A ⟶ T)
    (h : IsPushout (c.ι.app i) q g t) :
    IsColimit (((etaleAlgebraInclusion R).leftKanExtension P).mapCocone
      (stagePushoutCoconeAtTarget R F c i q g t h)) :=
  etaleKan_isColimit R P _ (stagePushoutCoconeAtTarget_isColimit R F c hc i q g t h)

end Ladic
