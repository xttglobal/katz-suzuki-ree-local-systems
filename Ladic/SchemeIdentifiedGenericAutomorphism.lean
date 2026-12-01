/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeCurveAutomorphism

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

theorem hom_eq_of_iso_generic_eq {X U : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    (d : U ≅ Spec X.functionField) (f g : X ⟶ X)
    (h : (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ f =
      (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ g) : f = g := by
  apply hom_eq_of_generic_eq
  apply (cancel_epi d.hom).mp
  simpa only [Category.assoc] using h

/-- Extend a generic automorphism expressed in any specified copy of the
generic field, retaining its map to the model. -/
theorem proper_identifiedGenericIso_extends {X U S : Scheme.{u}} [IsIntegral X]
    [X.IsSeparated] [S.IsSeparated] (sX : X ⟶ S) [IsProper sX]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (d : U ≅ Spec X.functionField) (e : U ≅ U)
    (he : e.hom ≫ ((d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ sX) =
      (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ sX) :
    ∃ E : X ≅ X,
      (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ E.hom =
        e.hom ≫ (d.hom ≫ X.fromSpecStalk (genericPoint X)) ∧ E.hom ≫ sX = sX := by
  let a := d.symm ≪≫ e ≪≫ d
  have ha : a.hom ≫ (X.fromSpecStalk (genericPoint X) ≫ sX) =
      X.fromSpecStalk (genericPoint X) ≫ sX := by
    have h := congrArg (fun t => d.inv ≫ t) he
    simpa only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Category.assoc d.inv d.hom, d.inv_hom_id, Category.id_comp] using h
  obtain ⟨E, hE, hS⟩ := proper_genericIso_extends sX hvaluation a ha
  refine ⟨E, ?_, hS⟩
  have h := congrArg (fun t => d.hom ≫ t) hE
  simpa only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← Category.assoc d.hom d.inv, d.hom_inv_id, Category.id_comp] using h

theorem square_of_identifiedGeneric_square {X U : Scheme.{u}}
    [IsIntegral X] [X.IsSeparated] (d : U ≅ Spec X.functionField)
    (e : U ⟶ U) (g : X ⟶ X)
    (hg : (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ g =
      e ≫ (d.hom ≫ X.fromSpecStalk (genericPoint X)))
    (he : e ≫ e = 𝟙 U) : g ≫ g = 𝟙 X := by
  apply hom_eq_of_iso_generic_eq d
  let η := d.hom ≫ X.fromSpecStalk (genericPoint X)
  calc
    η ≫ (g ≫ g) = (η ≫ g) ≫ g := (Category.assoc _ _ _).symm
    _ = (e ≫ η) ≫ g := congrArg (fun t => t ≫ g) hg
    _ = e ≫ (η ≫ g) := Category.assoc _ _ _
    _ = e ≫ (e ≫ η) := congrArg (fun t => e ≫ t) hg
    _ = (e ≫ e) ≫ η := (Category.assoc _ _ _).symm
    _ = (𝟙 U) ≫ η := congrArg (fun t => t ≫ η) he
    _ = η ≫ 𝟙 X := (Category.id_comp _).trans (Category.comp_id _).symm

end Ladic
