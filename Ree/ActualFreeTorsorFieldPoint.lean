/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualFreeTorsorGenericPoint

/-! Free geometric generic points from explicit field embeddings of the
original equation field. This is the geometric point constructor used
for the local Laurent closure and its inertia map. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace Ladic
variable (n : ℕ) {Ω : Type} [Field Ω] (φ : embeddedField n →+* Ω)

def reeFreeFieldCurvePoint : Spec (.of Ω) ⟶ gluedScheme n :=
  Spec.map (CommRingCat.ofHom φ) ≫ equationGenericPoint n

theorem reeFreeFieldCurvePoint_apply (z : Spec (.of Ω)) :
    reeFreeFieldCurvePoint n φ z = genericPoint (gluedScheme n) := by
  change (Spec.map (CommRingCat.ofHom φ) ≫
    (Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom) ≫
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))) z = _
  rw [← Category.assoc, Scheme.Hom.comp_apply]
  rw [show ((Spec.map (CommRingCat.ofHom φ) ≫
      Spec.map (CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom)) z) =
    IsLocalRing.closedPoint (gluedScheme n).functionField from Subsingleton.elim _ _]
  exact Scheme.fromSpecStalk_closedPoint

def reeFreeFieldPoint : Spec (.of Ω) ⟶ (reeFreeSourceOpen n).toScheme :=
  IsOpenImmersion.lift (reeFreeSourceOpen n).ι (reeFreeFieldCurvePoint n φ) (by
    rintro x ⟨z, rfl⟩
    rw [reeFreeFieldCurvePoint_apply, Scheme.Opens.range_ι]
    change reeQuotientCurve n (genericPoint (gluedScheme n)) ∈ reeFreeBaseOpen n
    rw [reeQuotientCurve_genericPoint]
    exact reeFixedImageSet_generic_notMem n)

@[reassoc (attr := simp)]
theorem reeFreeFieldPoint_fac :
    reeFreeFieldPoint n φ ≫ (reeFreeSourceOpen n).ι = reeFreeFieldCurvePoint n φ :=
  IsOpenImmersion.lift_fac _ _ _

variable [IsSepClosed Ω]

def reeFreeFieldFundamentalGroup :=
  FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeFreeFieldPoint n φ))

instance reeFreeFieldFundamentalGroup_group : Group (reeFreeFieldFundamentalGroup n φ) :=
  inferInstanceAs (Group
    (FiniteEtaleFundamentalGroup (reeFreeFiberBasePoint n (reeFreeFieldPoint n φ))))

def reeFreeFieldMonodromy : reeFreeFieldFundamentalGroup n φ →* ReeMatrixGroup n :=
  reeFreeTorsorMonodromy n (reeFreeFieldPoint n φ)

end Ree.RationalEquationField
