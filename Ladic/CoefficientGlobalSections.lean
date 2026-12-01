/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientHigherDirectImageCore
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (L : Type u) [CommRing L]
  [TopologicalSpace L] [IsTopologicalRing L]

/-- Constant coefficient scalars on a pro-etale object. -/
def largeCoefficientConstantMap (U : X.ProEt) :
    L →+* (largeCoefficientRing X L).obj.obj (op U) where
  toFun c := ContinuousMap.const U.left (ULift.up c)
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Sections with their original coefficient-module structure. -/
def largeCoefficientSections (U : X.ProEt) :
    SheafOfModules.{u + 1} (largeCoefficientRing X L) ⥤ ModuleCat.{u + 1} L :=
  SheafOfModules.evaluation (largeCoefficientRing X L) (op U) ⋙
    ModuleCat.restrictScalars (largeCoefficientConstantMap L U)

instance largeCoefficientSections_additive (U : X.ProEt) :
    (largeCoefficientSections L U).Additive where
  map_add := by intros; rfl

/-- Restriction of sections is linear over constant coefficients. -/
def largeCoefficientSectionsMap {U V : X.ProEt} (g : V ⟶ U) :
    largeCoefficientSections L U ⟶ largeCoefficientSections L V where
  app M := ModuleCat.ofHom
    (X := (largeCoefficientSections L U).obj M)
    (Y := (largeCoefficientSections L V).obj M)
    { toFun := M.val.map g.op
      map_add' := map_add _
      map_smul' c x := by
        change M.val.map g.op ((largeCoefficientConstantMap L U c) •
          (show M.val.obj (op U) from x)) =
          (largeCoefficientConstantMap L V c) •
            (show M.val.obj (op V) from M.val.map g.op x)
        rw [M.val.map_smul]
        rfl }
  naturality {M N} φ := by
    ext x
    exact (ConcreteCategory.congr_hom (φ.val.naturality g.op) x).symm

/-- Isomorphic site objects give naturally isomorphic coefficient sections. -/
def largeCoefficientSectionsIso {U V : X.ProEt} (e : U ≅ V) :
    largeCoefficientSections L U ≅ largeCoefficientSections L V where
  hom := largeCoefficientSectionsMap L e.inv
  inv := largeCoefficientSectionsMap L e.hom
  hom_inv_id := by
    ext M x
    change M.val.presheaf.map e.hom.op (M.val.presheaf.map e.inv.op x) = x
    rw [← Functor.map_comp_apply]
    simp
  inv_hom_id := by
    ext M x
    change M.val.presheaf.map e.inv.op (M.val.presheaf.map e.hom.op x) = x
    rw [← Functor.map_comp_apply]
    simp

/-- Global sections, defined before any derived direct-image comparison. -/
def largeCoefficientGlobalSections (X : Scheme.{u}) :
    SheafOfModules.{u + 1} (largeCoefficientRing X L) ⥤ ModuleCat.{u + 1} L :=
  largeCoefficientSections L (ProEt.mk (𝟙 X))

instance largeCoefficientGlobalSections_additive (X : Scheme.{u}) :
    (largeCoefficientGlobalSections L X).Additive :=
  largeCoefficientSections_additive L _

/-- Right-derived global sections in the category of coefficient modules.
Comparison with abelian-sheaf cohomology is a separate assertion. -/
def largeCoefficientGlobalCohomology (X : Scheme.{u}) (i : ℕ) :
    SheafOfModules.{u + 1} (largeCoefficientRing X L) ⥤ ModuleCat.{u + 1} L :=
  (largeCoefficientGlobalSections L X).rightDerived i

instance largeCoefficientGlobalCohomology_additive (X : Scheme.{u}) (i : ℕ) :
    (largeCoefficientGlobalCohomology L X i).Additive := by
  unfold largeCoefficientGlobalCohomology
  infer_instance

/-- Pushforward sections are sections on the base-changed object. The
constant-scalar structures agree under the coefficient-ring map. -/
def largeCoefficientPushforwardSectionsIso (f : X ⟶ Y) (U : Y.ProEt) :
    largeCoefficientPushforward L f ⋙ largeCoefficientSections L U ≅
      largeCoefficientSections L ((proetaleBaseChange f).obj U) :=
  NatIso.ofComponents (fun _ =>
    ModuleCat.isoMk (Iso.refl _) (by
      intro c
      ext x
      rfl)) (by
        intro M N φ
        ext x
        rfl)

/-- The identity object is terminal in the small pro-etale site. -/
def proetaleIdentityIsTerminal (X : Scheme.{u}) :
    IsTerminal (ProEt.mk (𝟙 X)) :=
  IsTerminal.ofUniqueHom
    (fun V => MorphismProperty.Over.homMk V.hom) (by
      intro V f
      apply MorphismProperty.Over.Hom.ext
      simpa using MorphismProperty.Over.w f)

/-- Ordinary direct image commutes with defined global sections. -/
def largeCoefficientPushforwardGlobalSectionsIso (f : X ⟶ Y) :
    largeCoefficientPushforward L f ⋙ largeCoefficientGlobalSections L Y ≅
      largeCoefficientGlobalSections L X :=
  largeCoefficientPushforwardSectionsIso L f (ProEt.mk (𝟙 Y)) ≪≫
    largeCoefficientSectionsIso L
      ((IsTerminal.isTerminalObj (proetaleBaseChange f) (ProEt.mk (𝟙 Y))
        (proetaleIdentityIsTerminal Y)).uniqueUpToIso
        (proetaleIdentityIsTerminal X))

end Ladic
