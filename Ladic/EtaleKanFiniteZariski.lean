/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FamilyCechFiltered
public import Ladic.ZariskiStageSystem

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Finite Zariski descent of the affine extension reduces to the
classical finite-family sheaf cones. The reduction supplies the stage
covers and all pairwise overlaps and their maps. -/
noncomputable def etaleKan_finite_zariskiCover_from_classical
    (R : Type u) [CommRing R] (P : EtaleAlgebra R ⥤ Type (u + 1))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (hF : ∀ j, Algebra.Etale R (F.obj j))
    (c : Cocone F) (hc : IsColimit c)
    {K : Type u} [Finite K] (T : K → CommAlgCat.{u} R) (g : ∀ k, c.pt ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of c.pt)))
    (h : ∀ (X : CommAlgCat.{u} R), Algebra.Etale R X →
      ∀ (Y : K → CommAlgCat.{u} R), (∀ k, Algebra.Etale R (Y k)) →
      ∀ q : ∀ k, X ⟶ Y k,
      Presieve.ofArrows (fun k => Spec (.of (Y k)))
        (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
          zariskiPrecoverage (Spec (.of X)) →
        IsLimit (((etaleAlgebraInclusion R).leftKanExtension P).mapCone (familyCechCone q))) :
    IsLimit (((etaleAlgebraInclusion R).leftKanExtension P).mapCone (familyCechCone g)) := by
  apply Classical.choice
  obtain ⟨i, A, q, t, hq, hp⟩ := commAlg_finite_zariskiCover_descends R F c hc T g hcover
  refine ⟨familyCechCone_isLimit_of_filtered_cocones _
    (fun k => stagePushoutMap F i (q k)) (c.whisker (Under.forget i))
    (fun k => stagePushoutCoconeAtTarget R F c i (q k) (g k) (t k) (hp k))
    ((Functor.Final.isColimitWhiskerEquiv (Under.forget i) c).symm hc)
    (fun k => stagePushoutCoconeAtTarget_isColimit R F c hc i (q k) (g k) (t k) (hp k))
    g (fun j k => stagePushoutCoconeAtTarget_compatibility R F c i (q k) (g k) (t k) (hp k) j)
    (fun j => h (F.obj j.right) (hF j.right) _
      (stagePushout_zariskiCover_etale R F hF i A q hq j) _
      (stagePushout_zariskiCover R F i A q hq j))⟩

end Ladic
