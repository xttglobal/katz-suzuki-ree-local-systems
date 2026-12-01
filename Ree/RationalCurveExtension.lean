/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCurveStalks
public import Ree.RationalProper
public import Ladic.SchemeCurveExtension

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

instance constantsScheme_separated (n : ℕ) : (constantsScheme n).IsSeparated :=
  inferInstanceAs ((Spec (.of (LaurentTower.Constants n))).IsSeparated)

instance gluedScheme_separated (n : ℕ) : (gluedScheme n).IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (equationStructure n)]
  infer_instance

instance gluedBaseScheme_separated (n : ℕ) : (gluedBaseScheme n).IsSeparated := by
  rw [Scheme.isSeparated_iff, ← terminal.comp_from (baseStructure n)]
  infer_instance

theorem equation_genericMap_extends_unique (n : ℕ)
    (f : Spec (gluedScheme n).functionField ⟶ gluedScheme n)
    (hf : f ≫ equationStructure n =
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ equationStructure n) :
    ∃! g : gluedScheme n ⟶ gluedScheme n,
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ g = f ∧
      g ≫ equationStructure n = equationStructure n :=
  Ladic.proper_genericMap_extends_unique (equationStructure n) (equationStructure n)
    (gluedScheme_stalk_valuationRing n) f hf

theorem base_genericMap_extends_unique (n : ℕ)
    (f : Spec (gluedBaseScheme n).functionField ⟶ gluedBaseScheme n)
    (hf : f ≫ baseStructure n =
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) ≫ baseStructure n) :
    ∃! g : gluedBaseScheme n ⟶ gluedBaseScheme n,
      (gluedBaseScheme n).fromSpecStalk (genericPoint (gluedBaseScheme n)) ≫ g = f ∧
      g ≫ baseStructure n = baseStructure n :=
  Ladic.proper_genericMap_extends_unique (baseStructure n) (baseStructure n)
    (gluedBaseScheme_stalk_valuationRing n) f hf

end Ree.RationalEquationField
