/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.TildePullbackSectionsComparison
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! The geometric restriction map and its compatibility with the
adjunction unit. This is proved using the mate of the standard pullback
composition isomorphism. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open AlgebraicGeometry CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section
variable {C D : Type*} [Category* C] [Category* D]
  {F F' : C ⥤ D} {G G' : D ⥤ C}

private theorem adjunctionUnit_iso (a : F ⊣ G) (b : F' ⊣ G')
    (e : F ≅ F') (d : G ≅ G')
    (h : conjugateEquiv a b e.inv = d.hom) (M : C) :
    a.unit.app M ≫ G.map (e.hom.app M) ≫ d.hom.app (F'.obj M) = b.unit.app M := by
  have hu : a.unit.app M ≫ d.hom.app (F.obj M) =
      b.unit.app M ≫ G'.map (e.inv.app M) :=
    (congrArg (fun t => a.unit.app M ≫ t.app (F.obj M)) h).symm.trans
      (unit_conjugateEquiv a b e.inv M)
  calc
    _ = a.unit.app M ≫ d.hom.app (F.obj M) ≫ G'.map (e.hom.app M) :=
      congrArg (fun k => a.unit.app M ≫ k) (d.hom.naturality (e.hom.app M))
    _ = (b.unit.app M ≫ G'.map (e.inv.app M)) ≫ G'.map (e.hom.app M) := by
      rw [← Category.assoc, hu]
    _ = b.unit.app M := by
      rw [Category.assoc, ← G'.map_comp, Iso.inv_hom_id_app, G'.map_id]
      exact Category.comp_id (b.unit.app M)
end

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}} (h : Y ⟶ X) (f : X ⟶ Spec R)

/-- Pull a section back along h, then use the geometric composition
isomorphism to regard it as a section of (h ≫ f)*. -/
def geometricPullbackRestriction (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullback f).obj (tilde M) ⟶
      (Scheme.Modules.pushforward h).obj
        ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M)) :=
  (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app
      ((Scheme.Modules.pullback f).obj (tilde M)) ≫
    (Scheme.Modules.pushforward h).map
      ((Scheme.Modules.pullbackComp h f).hom.app (tilde M))

/-- The restriction on global sections, with its semilinear scalar action. -/
def geometricPullbackSectionsRestriction (M : ModuleCat.{u} R) :
    (SheafOfModules.evaluation X.ringCatSheaf (op ⊤)).obj
        ((Scheme.Modules.pullback f).obj (tilde M)) ⟶
      (ModuleCat.restrictScalars h.appTop.hom).obj
        ((SheafOfModules.evaluation Y.ringCatSheaf (op ⊤)).obj
          ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M))) :=
  (geometricPullbackRestriction h f M).val.app (op ⊤)

/-- The composite geometric unit agrees with successive restriction. -/
theorem geometricPullbackRestriction_unit (M : ModuleCat.{u} R) :
    (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M) ≫
        (Scheme.Modules.pushforward f).map (geometricPullbackRestriction h f M) ≫
        (Scheme.Modules.pushforwardComp h f).hom.app
          ((Scheme.Modules.pullback (h ≫ f)).obj (tilde M)) =
      (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ f)).unit.app (tilde M) := by
  have hu := adjunctionUnit_iso
    ((Scheme.Modules.pullbackPushforwardAdjunction f).comp
      (Scheme.Modules.pullbackPushforwardAdjunction h))
    (Scheme.Modules.pullbackPushforwardAdjunction (h ≫ f))
    (Scheme.Modules.pullbackComp h f) (Scheme.Modules.pushforwardComp h f)
    (Scheme.Modules.conjugateEquiv_pullbackComp_inv h f) (tilde M)
  rw [Adjunction.comp_unit_app] at hu
  simpa only [geometricPullbackRestriction, Functor.map_comp, Functor.comp_map,
    Category.assoc] using hu

/-- The transported tilde/pullback unit, evaluated as a section. -/
theorem tildePullbackSectionsAdjunction_unit_apply (M : ModuleCat.{u} R) (m : M) :
    (tildePullbackSectionsAdjunction f).unit.app M m =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).val.app
        (op ⊤) ((tilde.adjunction (R := R)).unit.app M m) := by
  have hc := Adjunction.comp_unit_app (tilde.adjunction (R := R))
    (Scheme.Modules.pullbackPushforwardAdjunction f) M
  have ht : (tildePullbackSectionsAdjunction f).unit.app M =
      (tilde.adjunction (R := R)).unit.app M ≫
        (moduleSpecΓFunctor (R := R)).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)) ≫
        (affinePushforwardSectionsIso f).hom.app
          ((Scheme.Modules.pullback f).obj (tilde M)) := by
    exact (congrArg (fun k => k ≫ (affinePushforwardSectionsIso f).hom.app
      ((Scheme.Modules.pullback f).obj (tilde M))) hc).trans (Category.assoc _ _ _)
  exact congrArg (fun k => k m) ht

/-- The canonical module generator is compatible with geometric restriction. -/
theorem geometricPullbackSectionsRestriction_unit_apply (M : ModuleCat.{u} R) (m : M) :
    geometricPullbackSectionsRestriction h f M
        ((tildePullbackSectionsAdjunction f).unit.app M m) =
      (tildePullbackSectionsAdjunction (h ≫ f)).unit.app M m := by
  have hv := congrArg (fun k => k.val.app (op ⊤)
    ((tilde.adjunction (R := R)).unit.app M m))
      (geometricPullbackRestriction_unit h f M)
  have hv' : geometricPullbackSectionsRestriction h f M
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (tilde M)).val.app
        (op ⊤) ((tilde.adjunction (R := R)).unit.app M m)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction (h ≫ f)).unit.app (tilde M)).val.app
        (op ⊤) ((tilde.adjunction (R := R)).unit.app M m) := hv
  exact (congrArg (fun z => geometricPullbackSectionsRestriction h f M z)
    (tildePullbackSectionsAdjunction_unit_apply f M m)).trans
      (hv'.trans (tildePullbackSectionsAdjunction_unit_apply (h ≫ f) M m).symm)

end Ladic
