/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeCurveExtension

@[expose] public noncomputable section

namespace Ladic

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

/-- Inverse generic maps have inverse extensions to a separated integral model. -/
theorem inverse_of_generic_inverse {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated]
    (e : Spec X.functionField ≅ Spec X.functionField) (g h : X ⟶ X)
    (hg : X.fromSpecStalk (genericPoint X) ≫ g =
      e.hom ≫ X.fromSpecStalk (genericPoint X))
    (hh : X.fromSpecStalk (genericPoint X) ≫ h =
      e.inv ≫ X.fromSpecStalk (genericPoint X)) : g ≫ h = 𝟙 X := by
  apply hom_eq_of_generic_eq
  calc
    X.fromSpecStalk (genericPoint X) ≫ (g ≫ h) =
        (X.fromSpecStalk (genericPoint X) ≫ g) ≫ h := (Category.assoc _ _ _).symm
    _ = (e.hom ≫ X.fromSpecStalk (genericPoint X)) ≫ h := congrArg (fun t => t ≫ h) hg
    _ = e.hom ≫ (X.fromSpecStalk (genericPoint X) ≫ h) := Category.assoc _ _ _
    _ = e.hom ≫ (e.inv ≫ X.fromSpecStalk (genericPoint X)) := congrArg (fun t => e.hom ≫ t) hh
    _ = X.fromSpecStalk (genericPoint X) ≫ 𝟙 X := by simp

/-- Extend an automorphism of the generic point preserving the base map
to an automorphism of the entire proper model. -/
theorem proper_genericIso_extends {X S : Scheme.{u}} [IsIntegral X]
    [X.IsSeparated] [S.IsSeparated] (sX : X ⟶ S) [IsProper sX]
    (hvaluation : ∀ x : X, ValuationRing (X.presheaf.stalk x))
    (e : Spec X.functionField ≅ Spec X.functionField)
    (he : e.hom ≫ (X.fromSpecStalk (genericPoint X) ≫ sX) =
      X.fromSpecStalk (genericPoint X) ≫ sX) :
    ∃ E : X ≅ X,
      X.fromSpecStalk (genericPoint X) ≫ E.hom =
        e.hom ≫ X.fromSpecStalk (genericPoint X) ∧ E.hom ≫ sX = sX := by
  have hei : e.inv ≫ (X.fromSpecStalk (genericPoint X) ≫ sX) =
      X.fromSpecStalk (genericPoint X) ≫ sX := by
    have h := congrArg (fun t => e.inv ≫ t) he
    simpa only [← Category.assoc, e.inv_hom_id, Category.id_comp] using h.symm
  obtain ⟨g, ⟨hg, hgS⟩, _⟩ := proper_genericMap_extends_unique sX sX hvaluation
    (e.hom ≫ X.fromSpecStalk (genericPoint X)) (by simpa only [Category.assoc] using he)
  obtain ⟨h, ⟨hh, _⟩, _⟩ := proper_genericMap_extends_unique sX sX hvaluation
    (e.inv ≫ X.fromSpecStalk (genericPoint X)) (by simpa only [Category.assoc] using hei)
  exact ⟨⟨g, h, inverse_of_generic_inverse e g h hg hh,
    inverse_of_generic_inverse e.symm h g hh hg⟩, hg, hgS⟩

end Ladic
