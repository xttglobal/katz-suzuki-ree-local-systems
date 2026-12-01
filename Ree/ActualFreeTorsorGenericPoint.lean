/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeTorsorMonodromy
public import Ree.GrossGenericDegree

/-! A constructed geometric generic point on the free Ree source. The
separably closed field is the already constructed algebraic closure of
the equation field. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Ladic

def reeFreeGenericCurvePoint (n : ℕ) :
    Spec (.of (reeGenericClosure n)) ⟶ gluedScheme n :=
  Spec.map (CommRingCat.ofHom (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
    equationGenericPoint n

theorem reeFreeGenericCurvePoint_apply (n : ℕ)
    (z : Spec (.of (reeGenericClosure n))) :
    reeFreeGenericCurvePoint n z = genericPoint (gluedScheme n) := by
  change (Spec.map (CommRingCat.ofHom
      (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
    (Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))) z = _
  rw [← Category.assoc, Scheme.Hom.comp_apply]
  rw [show ((Spec.map (CommRingCat.ofHom
      (algebraMap (embeddedField n) (reeGenericClosure n))) ≫
      Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom)) z) =
    IsLocalRing.closedPoint (gluedScheme n).functionField from Subsingleton.elim _ _]
  exact Scheme.fromSpecStalk_closedPoint

def reeFreeGenericPoint (n : ℕ) :
    Spec (.of (reeGenericClosure n)) ⟶ (reeFreeSourceOpen n).toScheme :=
  IsOpenImmersion.lift (reeFreeSourceOpen n).ι (reeFreeGenericCurvePoint n) (by
    rintro x ⟨z, rfl⟩
    rw [reeFreeGenericCurvePoint_apply]
    change genericPoint (gluedScheme n) ∈ Set.range (reeFreeSourceOpen n).ι
    rw [Scheme.Opens.range_ι]
    change reeQuotientCurve n (genericPoint (gluedScheme n)) ∈ reeFreeBaseOpen n
    rw [reeQuotientCurve_genericPoint]
    exact reeFixedImageSet_generic_notMem n)

@[reassoc (attr := simp)]
theorem reeFreeGenericPoint_fac (n : ℕ) :
    reeFreeGenericPoint n ≫ (reeFreeSourceOpen n).ι = reeFreeGenericCurvePoint n :=
  IsOpenImmersion.lift_fac _ _ _

def reeFreeGeometricFundamentalGroup (n : ℕ) :=
  FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeFreeGenericPoint n))

instance reeFreeGeometricFundamentalGroup_group (n : ℕ) :
    Group (reeFreeGeometricFundamentalGroup n) := inferInstanceAs
      (Group (FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeFreeGenericPoint n))))

def reeFreeGeometricMonodromy (n : ℕ) :
    reeFreeGeometricFundamentalGroup n →* ReeMatrixGroup n :=
  reeFreeTorsorMonodromy n (reeFreeGenericPoint n)

end Ree.RationalEquationField
