/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FamilyCechComparison
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Data.Fintype.Prod

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The full finite-family Čech limit passes through a filtered colimit,
including the equations on all pairwise overlaps. -/
noncomputable def familyCechCone_isLimit_of_filtered
    {C : Type v} [Category.{u} C] [HasPushouts C]
    (Q : C ⥤ Type (u + 1)) [PreservesFilteredColimitsOfSize.{u, u} Q]
    {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
    {K : Type u} [Finite K] {F : J ⥤ C} {B : K → J ⥤ C}
    (α : ∀ k, F ⟶ B k)
    (h : ∀ j, IsLimit (Q.mapCone (familyCechCone (fun k => (α k).app j)))) :
    IsLimit (Q.mapCone (familyCechCone (fun k => colimMap (α k)))) := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  letI : Fintype (MulticospanShape.prod K).L := inferInstanceAs (Fintype K)
  letI : Fintype (MulticospanShape.prod K).R := inferInstanceAs (Fintype (K × K))
  haveI : FinCategory (WalkingMulticospan (MulticospanShape.prod K)) := inferInstance
  let G := (Functor.whiskeringRight J C (Type (u + 1))).obj Q
  have hk : IsLimit (G.mapCone (familyCechCone α)) := by
    apply evaluationJointlyReflectsLimits
    intro j
    exact (familyCechCone_mapIsLimitEquiv Q ((evaluation J C).obj j) α).symm (h j)
  have ht := isLimitOfPreserves (colim : (J ⥤ Type (u + 1)) ⥤ Type (u + 1)) hk
  have hcomp : IsLimit ((G ⋙ colim).mapCone (familyCechCone α)) :=
    ht.ofIsoLimit (Functor.mapConeMapCone _)
  have hc : IsLimit (((colim : (J ⥤ C) ⥤ C) ⋙ Q).mapCone (familyCechCone α)) :=
    IsLimit.mapConeEquiv (preservesColimitNatIso (J := J) Q).symm hcomp
  exact familyCechCone_mapIsLimitEquiv Q (colim : (J ⥤ C) ⥤ C) α hc

/-- The finite-family result on specified colimit points and compatible
covering maps, retaining the original algebras rather than chosen colimits. -/
noncomputable def familyCechCone_isLimit_of_filtered_cocones
    {C : Type v} [Category.{u} C] [HasPushouts C]
    (Q : C ⥤ Type (u + 1)) [PreservesFilteredColimitsOfSize.{u, u} Q]
    {J : Type u} [SmallCategory J] [IsFiltered J] [HasColimitsOfShape J C]
    {K : Type u} [Finite K] {F : J ⥤ C} {B : K → J ⥤ C}
    (α : ∀ k, F ⟶ B k)
    (c : Cocone F) (d : ∀ k, Cocone (B k)) (hc : IsColimit c) (hd : ∀ k, IsColimit (d k))
    (f : ∀ k, c.pt ⟶ (d k).pt)
    (hf : ∀ j k, c.ι.app j ≫ f k = (α k).app j ≫ (d k).ι.app j)
    (h : ∀ j, IsLimit (Q.mapCone (familyCechCone (fun k => (α k).app j)))) :
    IsLimit (Q.mapCone (familyCechCone f)) := by
  let e := (colimit.isColimit F).coconePointUniqueUpToIso hc
  let eB k := (colimit.isColimit (B k)).coconePointUniqueUpToIso (hd k)
  have w k : e.hom ≫ f k = colimMap (α k) ≫ (eB k).hom := by
    apply colimit.hom_ext
    intro j
    simpa [e, eB] using hf j k
  exact familyCechCone_isoIsLimitEquiv Q (fun k => colimMap (α k)) f e eB w
    (familyCechCone_isLimit_of_filtered Q α h)

end Ladic
