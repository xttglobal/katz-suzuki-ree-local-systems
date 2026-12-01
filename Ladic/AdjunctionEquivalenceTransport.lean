/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Adjunction.Unique

@[expose] public section
open CategoryTheory
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Transport an adjunction across equivalences and a specified comparison
of the right adjoints. Kept abstract to avoid expanding geometric functors
while constructing adjunction coherence. -/
noncomputable def adjunctionEquivalenceTransport
    {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
    (E : C ≌ C') (E' : D ≌ D') {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    (G' : D' ⥤ C') (e : G' ⋙ E.inverse ≅ E'.inverse ⋙ G) :
    (E.inverse ⋙ L ⋙ E'.functor) ⊣ G' :=
  (E.symm.toAdjunction.comp (adj.comp E'.toAdjunction)).ofNatIsoRight
    (Functor.isoWhiskerRight e.symm E.functor ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G' E.counitIso ≪≫
        Functor.rightUnitor G')

/-- Evaluation of the unit survives the above adjunction transport. -/
theorem evaluated_unit_equivalence_transport
    {C D C' D' T : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] [Category* T]
    (E : C ≌ C') (E' : D ≌ D') {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G)
    (G' : D' ⥤ C') (e : G' ⋙ E.inverse ≅ E'.inverse ⋙ G)
    (V : C ⥤ T) (X : C') [IsIso (V.map (adj.unit.app (E.inverse.obj X)))] :
    IsIso ((E.inverse ⋙ V).map
      ((adjunctionEquivalenceTransport E E' adj G' e).unit.app X)) := by
  let W := E.functor ⋙ E.inverse ⋙ V
  haveI : IsIso (W.map (adj.unit.app (E.inverse.obj X))) :=
    (NatIso.isIso_map_iff (Functor.isoWhiskerRight E.unitIso V)
      (adj.unit.app (E.inverse.obj X))).mp (by
        change IsIso (V.map (adj.unit.app (E.inverse.obj X)))
        infer_instance)
  haveI : IsIso (E'.toAdjunction.unit.app (L.obj (E.inverse.obj X))) := by
    change IsIso (E'.unitIso.hom.app _)
    infer_instance
  haveI : IsIso (E.symm.toAdjunction.unit.app X) := by
    change IsIso (E.symm.unitIso.hom.app X)
    infer_instance
  haveI : IsIso (W.map ((adj.comp E'.toAdjunction).unit.app (E.inverse.obj X))) := by
    rw [Adjunction.comp_unit_app, Functor.map_comp]
    infer_instance
  haveI : IsIso ((E.inverse ⋙ V).map
      ((E.symm.toAdjunction.comp (adj.comp E'.toAdjunction)).unit.app X)) := by
    rw [Adjunction.comp_unit_app, Functor.map_comp]
    change IsIso ((E.inverse ⋙ V).map (E.symm.toAdjunction.unit.app X) ≫
      W.map ((adj.comp E'.toAdjunction).unit.app (E.inverse.obj X)))
    infer_instance
  let θ := Functor.isoWhiskerRight e.symm E.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft G' E.counitIso ≪≫
      Functor.rightUnitor G'
  change IsIso ((E.inverse ⋙ V).map
    ((E.symm.toAdjunction.comp (adj.comp E'.toAdjunction)).unit.app X ≫
      θ.hom.app ((E.inverse ⋙ L ⋙ E'.functor).obj X)))
  rw [Functor.map_comp]
  infer_instance

end Ladic
