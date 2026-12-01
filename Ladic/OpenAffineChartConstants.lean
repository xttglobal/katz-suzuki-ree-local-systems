/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenAffineChartSections
public import Ladic.StructuralAdditiveScalarAction

/-! Structure-morphism constants under the section coordinates of an affine open chart. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
variable {K A : CommRingCat.{u}} {X : Scheme.{u}}

def schemeGlobalConstants (p : X ⟶ Spec K) : K →+* Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso K).inv ≫ p.appTop).hom

theorem openAffineChartSectionsIso_constant
    (f : Spec A ⟶ X) [IsOpenImmersion f] (p : X ⟶ Spec K) (r : K ⟶ A)
    (w : f ≫ p = Spec.map r) (a : K) :
    (openAffineChartSectionsIso f).hom
      (structuralConstantSection X (schemeGlobalConstants p) f.opensRange a) = r a := by
  change (((Scheme.ΓSpecIso K).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE le_top).op ≫
    (IsOpenImmersion.ΓIsoTop f).inv ≫ (Scheme.ΓSpecIso A).hom) a) = r a
  rw [← Category.assoc _ (IsOpenImmersion.ΓIsoTop f).inv,
    openImmersionGammaIsoTop_global]
  rw [← Scheme.Hom.comp_appTop_assoc, w]
  simp only [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

end Ladic
