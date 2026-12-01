/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenImmersionSectionsRestriction
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

/-! Coordinates of structural restrictions between affine open charts. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
variable {A B : CommRingCat.{u}} {X : Scheme.{u}}

def openAffineChartSectionsIso (f : Spec A ⟶ X) [IsOpenImmersion f] :
    Γ(X, f.opensRange) ≅ A :=
  (IsOpenImmersion.ΓIsoTop f).symm ≪≫ Scheme.ΓSpecIso A

theorem openAffineChartSectionsIso_restrict
    (f : Spec A ⟶ X) (h : Spec B ⟶ X) (r : A ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion h] [IsOpenImmersion (Spec.map r)]
    (w : Spec.map r ≫ f = h) (i : h.opensRange ⟶ f.opensRange) :
    X.presheaf.map i.op ≫ (openAffineChartSectionsIso h).hom =
      (openAffineChartSectionsIso f).hom ≫ r := by
  change (_ ≫ (IsOpenImmersion.ΓIsoTop h).inv ≫ (Scheme.ΓSpecIso B).hom) = _
  rw [← Category.assoc, openImmersionGammaIsoTop_restrict f (Spec.map r) h w i,
    Category.assoc]
  exact congrArg (fun k => (IsOpenImmersion.ΓIsoTop f).inv ≫ k)
    (Scheme.ΓSpecIso_naturality r)

/-- A version retaining the named chart morphism and its open-immersion instance. -/
theorem openAffineChartSectionsIso_restrict_of_map
    (f : Spec A ⟶ X) (g : Spec B ⟶ Spec A) (h : Spec B ⟶ X) (r : A ⟶ B)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    (hg : g = Spec.map r) (w : g ≫ f = h) (i : h.opensRange ⟶ f.opensRange) :
    X.presheaf.map i.op ≫ (openAffineChartSectionsIso h).hom =
      (openAffineChartSectionsIso f).hom ≫ r := by
  change (_ ≫ (IsOpenImmersion.ΓIsoTop h).inv ≫ (Scheme.ΓSpecIso B).hom) = _
  rw [← Category.assoc, openImmersionGammaIsoTop_restrict f g h w i, Category.assoc]
  have hn : g.appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso A).hom ≫ r := by
    rw [hg]
    exact Scheme.ΓSpecIso_naturality r
  exact congrArg (fun k => (IsOpenImmersion.ΓIsoTop f).inv ≫ k) hn

end Ladic
