/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.MonogenicSchemeStalkAnnihilator
public import Ladic.IdealSheafStalkOpen
public import Mathlib.AlgebraicGeometry.Noetherian

/-! The different defines a quasi-coherent ideal sheaf on an affine
normalization chart. Its stalks are the intrinsic differential ideals. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
attribute [local instance 10] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

def nativeDifferentAffineIdealSheaf (A B : Type u) [CommRing A] [CommRing B]
    [Algebra A B] [IsDomain A] [IsIntegrallyClosed A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] : (Spec (.of B)).IdealSheafData :=
  affineIdealSheaf (.of B) (differentIdeal A B)

variable {A B : Type u} {K L : Type*} [CommRing A] [Field K] [CommRing B] [Field L]
  [Algebra A K] [Algebra A B] [Algebra B L] [Algebra K L] [Algebra A L]
  [IsScalarTower A K L] [IsScalarTower A B L] [IsFractionRing B L]
  [FiniteDimensional K L] [IsDomain A] [IsFractionRing A K]
  [Algebra.IsSeparable K L] [IsIntegralClosure B A L]
  [IsIntegrallyClosed A] [IsDedekindDomain B] [Module.IsTorsionFree A B]

include K L in
theorem monogenicDifferentAffineIdealSheaf_stalk
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
    idealSheafStalk (nativeDifferentAffineIdealSheaf A B) Q =
      schemeStalkKaehlerAnnihilator (Spec.map (CommRingCat.ofHom (algebraMap A B))) Q := by
  let e := (Spec.stalkIso (.of B) Q).commRingCatIsoToRingEquiv
  apply e.idealComapOrderIso.symm.injective
  change (idealSheafStalk (affineIdealSheaf (.of B) (differentIdeal A B)) Q).map
      (Spec.stalkIso (.of B) Q).hom.hom = _
  rw [affineIdealSheaf_stalk]
  exact (monogenicSchemeStalkKaehlerAnnihilator (K := K) (L := L) hgen Q).symm

include K L in
theorem monogenicDifferentAffineIdealSheaf_chart {X Y : Scheme.{u}}
    (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    [IsOpenImmersion j]
    (hchart : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    (hgen : ∃ x : B, Algebra.adjoin A ({x} : Set B) = ⊤) (Q : PrimeSpectrum B) :
    idealSheafStalk (nativeDifferentAffineIdealSheaf A B) Q =
      schemeStalkKaehlerAnnihilator (i ≫ f) Q := by
  rw [hchart, schemeStalkKaehlerAnnihilator_postcomp_open]
  exact monogenicDifferentAffineIdealSheaf_stalk (K := K) (L := L) hgen Q

end Ladic
