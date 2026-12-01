/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.DedekindIdealRegularNeighborhood
public import Ladic.AffineIdealSheafOpenPullback
public import Ladic.MonogenicDifferentIdealSheaf

/-! Regular principal-open equations for nonzero Dedekind ideals and
native trace-dual different sheaves, without monogenicity. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

theorem dedekindIdeal_regularOnChart {X : Scheme.{u}} (B : CommRingCat.{u})
    [IsDedekindDomain B] (D : X.IdealSheafData) (I : Ideal B) (hI : I ≠ ⊥)
    (i : Spec B ⟶ X) [IsOpenImmersion i]
    (hi : D.comap i = affineIdealSheaf B I) (P : PrimeSpectrum B) :
    ∃ U : X.affineOpens, i P ∈ U.1 ∧
      ∃ g : Γ(X, U.1), g ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {g} := by
  obtain ⟨a, ha, g, hg, hgen⟩ := dedekindIdeal_regularAway I hI P
  let S : CommRingCat := .of (Localization.Away a)
  let φ : B ⟶ S := CommRingCat.ofHom (algebraMap B (Localization.Away a))
  let j : Spec S ⟶ Spec B := Spec.map φ
  have hmem : P ∈ Set.range j := by
    change P ∈ Set.range (PrimeSpectrum.comap (algebraMap B (Localization.Away a)))
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away a) a]
    exact ha
  obtain ⟨Q, hQ⟩ := hmem
  have hD : D.comap (j ≫ i) = affineIdealSheaf S (I.map φ.hom) := by
    rw [Scheme.IdealSheafData.comap_comp, hi]
    exact affineIdealSheaf_comap_Spec_open φ I
  have h := regularPrincipalIdealSheaf_of_affine_chart S D (I.map φ.hom)
    (j ≫ i) hD ⟨g, hg, hgen⟩ Q
  simpa only [Scheme.Hom.comp_apply, hQ] using h

theorem nativeDifferent_regularOnChart {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)] {X : Scheme.{u}}
    (D : X.IdealSheafData) (i : Spec (.of B) ⟶ X) [IsOpenImmersion i]
    (hi : D.comap i = nativeDifferentAffineIdealSheaf A B) (P : PrimeSpectrum B) :
    ∃ U : X.affineOpens, i P ∈ U.1 ∧
      ∃ g : Γ(X, U.1), g ∈ nonZeroDivisors Γ(X, U.1) ∧ D.ideal U = Ideal.span {g} :=
  dedekindIdeal_regularOnChart (.of B) D (differentIdeal A B) differentIdeal_ne_bot i hi P

end Ladic
