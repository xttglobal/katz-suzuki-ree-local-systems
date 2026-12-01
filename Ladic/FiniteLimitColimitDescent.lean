/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Limits.FilteredColimitCommutesFiniteLimit
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A finite limit of set-valued functors carries a filtered cocone to
a colimit whenever every functor in its limiting diagram does so. -/
noncomputable def finiteLimitColimitDescent
    {C : Type v} [Category.{u} C]
    {K : Type u} [SmallCategory K] [FinCategory K]
    (D : K ⥤ C ⥤ Type (u + 1)) (s : Cone D) (hs : IsLimit s)
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ C} (c : Cocone F)
    (h : ∀ k, IsColimit ((D.obj k).mapCocone c)) :
    IsColimit (s.pt.mapCocone c) := by
  let W := (Functor.whiskeringLeft J C (Type (u + 1))).obj F
  let E := (evaluation C (Type (u + 1))).obj c.pt
  let ε : D ⋙ W ⋙ colim ⟶ D ⋙ E :=
    { app := fun k => colimit.desc (F ⋙ D.obj k) ((D.obj k).mapCocone c)
      naturality := by
        intro k l f
        apply colimit.hom_ext
        intro j
        change colimit.ι (F ⋙ D.obj k) j ≫
            (colimMap (Functor.whiskerLeft F (D.map f)) ≫
              colimit.desc (F ⋙ D.obj l) ((D.obj l).mapCocone c)) =
          colimit.ι (F ⋙ D.obj k) j ≫
            (colimit.desc (F ⋙ D.obj k) ((D.obj k).mapCocone c) ≫
              (D.map f).app c.pt)
        rw [ι_colimMap_assoc, colimit.ι_desc, colimit.ι_desc_assoc]
        exact ((D.map f).naturality (c.ι.app j)).symm }
  haveI (k : K) : IsIso (ε.app k) :=
    ((colimit.isColimit (F ⋙ D.obj k)).nonempty_isColimit_iff_isIso_desc).mp ⟨h k⟩
  haveI : IsIso ε := NatIso.isIso_of_isIso_app ε
  let e := asIso ε
  let t := (Cone.postcompose ε).obj (colim.mapCone (W.mapCone s))
  have ht : IsLimit t := (IsLimit.postcomposeHomEquiv e _).symm
    (isLimitOfPreserves colim (isLimitOfPreserves W hs))
  have he := isLimitOfPreserves E hs
  let d := colimit.desc (F ⋙ s.pt) (s.pt.mapCocone c)
  have hd : d = (ht.conePointUniqueUpToIso he).hom := by
    apply he.hom_ext
    intro k
    rw [ht.conePointUniqueUpToIso_hom_comp he k]
    apply colimit.hom_ext
    intro j
    change colimit.ι (F ⋙ s.pt) j ≫ (d ≫ (s.π.app k).app c.pt) =
      colimit.ι (F ⋙ s.pt) j ≫
        (colimMap (Functor.whiskerLeft F (s.π.app k)) ≫ ε.app k)
    dsimp only [d]
    rw [colimit.ι_desc_assoc, ι_colimMap_assoc]
    change s.pt.map (c.ι.app j) ≫ (s.π.app k).app c.pt =
      (s.π.app k).app (F.obj j) ≫
        colimit.ι (F ⋙ D.obj k) j ≫ colimit.desc _ ((D.obj k).mapCocone c)
    rw [colimit.ι_desc]
    exact (s.π.app k).naturality (c.ι.app j)
  haveI : IsIso d := hd.symm ▸ (ht.conePointUniqueUpToIso he).isIso_hom
  haveI : IsIso ((colimit.isColimit (F ⋙ s.pt)).desc (s.pt.mapCocone c)) :=
    inferInstanceAs (IsIso d)
  exact (colimit.isColimit (F ⋙ s.pt)).ofPointIso

end Ladic
