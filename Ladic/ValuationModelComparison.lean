/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeCurveExtension

/-! Proper integral models with valuation stalks are determined by their
generic fiber over a fixed separated base. This comparison applies over
an affine base as well as over a field. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

private theorem inverse_of_generic_model_inverse {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] [X.IsSeparated]
    (e : Spec X.functionField ≅ Spec Y.functionField) (g : X ⟶ Y) (h : Y ⟶ X)
    (hg : X.fromSpecStalk (genericPoint X) ≫ g =
      e.hom ≫ Y.fromSpecStalk (genericPoint Y))
    (hh : Y.fromSpecStalk (genericPoint Y) ≫ h =
      e.inv ≫ X.fromSpecStalk (genericPoint X)) : g ≫ h = 𝟙 X := by
  apply hom_eq_of_generic_eq
  rw [← Category.assoc, hg, Category.assoc, hh]
  simp

theorem proper_valuation_models_iso {X Y S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sX] [IsProper sY]
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (e : Spec X.functionField ≅ Spec Y.functionField)
    (he : e.hom ≫ (Y.fromSpecStalk (genericPoint Y) ≫ sY) =
      X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ E : X ≅ Y,
      X.fromSpecStalk (genericPoint X) ≫ E.hom =
        e.hom ≫ Y.fromSpecStalk (genericPoint Y) ∧ E.hom ≫ sY = sX := by
  have hei : e.inv ≫ (X.fromSpecStalk (genericPoint X) ≫ sX) =
      Y.fromSpecStalk (genericPoint Y) ≫ sY := by
    have h := congrArg (fun t => e.inv ≫ t) he
    simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using h.symm
  obtain ⟨g, ⟨hg, hgS⟩, _⟩ := proper_genericMap_extends_unique sX sY hX
    (e.hom ≫ Y.fromSpecStalk (genericPoint Y)) (by simpa only [Category.assoc] using he)
  obtain ⟨h, ⟨hh, _⟩, _⟩ := proper_genericMap_extends_unique sY sX hY
    (e.inv ≫ X.fromSpecStalk (genericPoint X)) (by simpa only [Category.assoc] using hei)
  exact ⟨⟨g, h, inverse_of_generic_model_inverse e g h hg hh,
    inverse_of_generic_model_inverse e.symm h g hh hg⟩, hg, hgS⟩

theorem proper_identified_models_iso {X Y U S : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    [X.IsSeparated] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [IsProper sX] [IsProper sY]
    (hX : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (hY : ∀ y : Y, ValuationRing (Y.presheaf.stalk y))
    (dX : U ≅ Spec X.functionField) (dY : U ≅ Spec Y.functionField)
    (he : (dX.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ sX =
      (dY.hom ≫ Y.fromSpecStalk (genericPoint Y)) ≫ sY) :
    ∃ E : X ≅ Y,
      (dX.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ E.hom =
        dY.hom ≫ Y.fromSpecStalk (genericPoint Y) ∧ E.hom ≫ sY = sX := by
  let e := dX.symm ≪≫ dY
  have he' : e.hom ≫ (Y.fromSpecStalk (genericPoint Y) ≫ sY) =
      X.fromSpecStalk (genericPoint X) ≫ sX := by
    have h := congrArg (fun t => dX.inv ≫ t) he
    simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Category.assoc dX.inv dX.hom, dX.inv_hom_id, Category.id_comp] using h.symm
  obtain ⟨E, hE, hS⟩ := proper_valuation_models_iso sX sY hX hY e he'
  refine ⟨E, ?_, hS⟩
  have h := congrArg (fun t => dX.hom ≫ t) hE
  simpa only [e, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← Category.assoc dX.hom dX.inv, dX.hom_inv_id, Category.id_comp] using h

end Ladic
