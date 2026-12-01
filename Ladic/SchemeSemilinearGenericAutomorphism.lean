/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.SchemeIdentifiedGenericAutomorphism

/-! Semilinear automorphisms of a proper valuation-stalk model. The
coefficient-base automorphism is retained in the structural square; the
generic function-field action is extended. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
universe u

theorem proper_genericIso_semilinear_extends {X S : Scheme.{u}} [IsIntegral X]
    [X.IsSeparated] [S.IsSeparated] (s : X ⟶ S) [IsProper s]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (e : Spec X.functionField ≅ Spec X.functionField) (b : S ≅ S)
    (he : e.hom ≫ (X.fromSpecStalk (genericPoint X) ≫ s) =
      (X.fromSpecStalk (genericPoint X) ≫ s) ≫ b.hom) :
    ∃ E : X ≅ X,
      X.fromSpecStalk (genericPoint X) ≫ E.hom =
        e.hom ≫ X.fromSpecStalk (genericPoint X) ∧ E.hom ≫ s = s ≫ b.hom := by
  have hei : e.inv ≫ (X.fromSpecStalk (genericPoint X) ≫ s) =
      (X.fromSpecStalk (genericPoint X) ≫ s) ≫ b.inv := by
    have h := congrArg (fun t => e.inv ≫ t) he
    have h' : X.fromSpecStalk (genericPoint X) ≫ s =
        (e.inv ≫ (X.fromSpecStalk (genericPoint X) ≫ s)) ≫ b.hom := by
      simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using h
    have h'' := congrArg (fun t => t ≫ b.inv) h'
    simpa only [Category.assoc, b.hom_inv_id, Category.comp_id] using h''.symm
  obtain ⟨g, ⟨hg, hgS⟩, _⟩ := proper_genericMap_extends_unique (s ≫ b.hom) s hvaluation
    (e.hom ≫ X.fromSpecStalk (genericPoint X))
    (by simpa only [Category.assoc] using he)
  obtain ⟨h, ⟨hh, _⟩, _⟩ := proper_genericMap_extends_unique (s ≫ b.inv) s hvaluation
    (e.inv ≫ X.fromSpecStalk (genericPoint X))
    (by simpa only [Category.assoc] using hei)
  exact ⟨⟨g, h, inverse_of_generic_inverse e g h hg hh,
    inverse_of_generic_inverse e.symm h g hh hg⟩, hg, hgS⟩

theorem proper_identifiedGenericIso_semilinear_extends {X U S : Scheme.{u}} [IsIntegral X]
    [X.IsSeparated] [S.IsSeparated] (s : X ⟶ S) [IsProper s]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (d : U ≅ Spec X.functionField) (e : U ≅ U) (b : S ≅ S)
    (he : e.hom ≫ ((d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ s) =
      ((d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ s) ≫ b.hom) :
    ∃ E : X ≅ X,
      (d.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ E.hom =
        e.hom ≫ (d.hom ≫ X.fromSpecStalk (genericPoint X)) ∧ E.hom ≫ s = s ≫ b.hom := by
  let a := d.symm ≪≫ e ≪≫ d
  have ha : a.hom ≫ (X.fromSpecStalk (genericPoint X) ≫ s) =
      (X.fromSpecStalk (genericPoint X) ≫ s) ≫ b.hom := by
    have h := congrArg (fun t => d.inv ≫ t) he
    simpa only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      ← Category.assoc d.inv d.hom, d.inv_hom_id, Category.id_comp] using h
  obtain ⟨E, hE, hS⟩ := proper_genericIso_semilinear_extends s hvaluation a b ha
  refine ⟨E, ?_, hS⟩
  have h := congrArg (fun t => d.hom ≫ t) hE
  simpa only [a, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    ← Category.assoc d.hom d.inv, d.hom_inv_id, Category.id_comp] using h

end Ladic
