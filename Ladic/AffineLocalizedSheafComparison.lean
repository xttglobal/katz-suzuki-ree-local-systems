/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineLocalizedPresheafUniversal
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-! An affine module sheafification is the tilde sheaf of its coefficient
module when the canonical basic-open maps are localizations. The comparison
is fixed by the universal coefficient map. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {R : CommRingCat.{u}}
variable (P : (Spec R).PresheafOfModules) (M : ModuleCat R)
  (ι : (Functor.const (Spec R).Opensᵒᵖ).obj M ⟶ affineModulePresheafCoefficients P)
  (hl : ∀ r : R, IsLocalizedModule (.powers r)
    (ι.app (.op (PrimeSpectrum.basicOpen r))).hom)

def affineLocalizedSheafHomEquiv (N : (Spec R).Modules) :
    ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).obj P ⟶ N) ≃
      (M ⟶ moduleSpecΓFunctor.obj N) :=
  (PresheafOfModules.sheafificationHomEquiv (𝟙 (Spec R).ringCatSheaf.obj)).trans
    (affineLocalizedPresheafHomEquiv P M ι hl N)

theorem affineLocalizedSheafHomEquiv_naturality (N N' : (Spec R).Modules)
    (f : (PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).obj P ⟶ N)
    (g : N ⟶ N') :
    affineLocalizedSheafHomEquiv P M ι hl N' (f ≫ g) =
      affineLocalizedSheafHomEquiv P M ι hl N f ≫ moduleSpecΓFunctor.map g := by
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 (Spec R).ringCatSheaf.obj)
  have h := adj.homEquiv_naturality_right f g
  change ι.app (.op ⊤) ≫
    (affineModulePresheafCoefficientsMap (adj.homEquiv _ _ (f ≫ g))).app (.op ⊤) = _
  rw [h]
  ext x
  rfl

def affineLocalizedSheafCorepresentation :
    (moduleSpecΓFunctor (R := R) ⋙ coyoneda.obj (.op M)).CorepresentableBy
      ((PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).obj P) where
  homEquiv := affineLocalizedSheafHomEquiv P M ι hl _
  homEquiv_comp g f := affineLocalizedSheafHomEquiv_naturality P M ι hl _ _ f g

def affineTildeCorepresentation :
    (moduleSpecΓFunctor (R := R) ⋙ coyoneda.obj (.op M)).CorepresentableBy (tilde M) where
  homEquiv := (tilde.adjunction (R := R)).homEquiv M _
  homEquiv_comp g f := (tilde.adjunction (R := R)).homEquiv_naturality_right f g

def affineLocalizedSheafIso :
    (PresheafOfModules.sheafification (𝟙 (Spec R).ringCatSheaf.obj)).obj P ≅ tilde M :=
  (affineLocalizedSheafCorepresentation P M ι hl).uniqueUpToIso
    (affineTildeCorepresentation M)

theorem affineLocalizedSheafIso_coefficient :
    affineLocalizedSheafHomEquiv P M ι hl (tilde M)
      (affineLocalizedSheafIso P M ι hl).hom = (tilde.isoTop M).hom := by
  change (affineLocalizedSheafCorepresentation P M ι hl).homEquiv
    ((affineLocalizedSheafCorepresentation P M ι hl).uniqueUpToIso
      (affineTildeCorepresentation M)).hom = _
  change (affineLocalizedSheafCorepresentation P M ι hl).homEquiv
    ((affineLocalizedSheafCorepresentation P M ι hl).homEquiv.symm
      ((affineTildeCorepresentation M).homEquiv (𝟙 (tilde M)))) = _
  rw [Equiv.apply_symm_apply]
  rfl

end Ladic
