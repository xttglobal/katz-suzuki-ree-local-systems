/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverAbEvaluation
public import Ladic.LimitEpimorphismEvaluation

/-! Exact products of pro-etale abelian sheaves on any affine scheme. All
objects used to test epimorphisms are the constructed split affine covers;
there is no assumed projective basis or coefficient comparison. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
attribute [local instance] Abelian.hasFiniteBiproducts
variable (R : Type u) [CommRing R]

/-- Products preserve epimorphisms: on each split affine, the claim becomes
exactness of products of abelian groups (and hence ordinary choice of lifts). -/
theorem affineProetaleAb_product_preservesEpimorphisms (I : Type) :
    (lim (J := Discrete I)
      (C := Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1})).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  letI := hφ
  apply affineProetaleAb_epi_of_surjective_splitObjects R
  intro A hA
  letI := splitCoverAbEvaluation_preservesEpimorphisms R A hA
  letI : PreservesLimitsOfShape (Discrete I) (splitCoverAbEvaluation R A) := by
    unfold splitCoverAbEvaluation
    infer_instance
  letI : AB4StarOfSize.{0} Ab.{u + 1} :=
    AB4StarOfSize_shrink.{0, u + 1} Ab.{u + 1}
  letI : HasExactLimitsOfShape (Discrete I) Ab.{u + 1} :=
    AB4StarOfSize.ofShape I
  letI : PreservesFiniteColimits (lim (J := Discrete I) (C := Ab.{u + 1})) :=
    HasExactLimitsOfShape.preservesFiniteColimits
  letI : (lim (J := Discrete I) (C := Ab.{u + 1})).PreservesEpimorphisms :=
    inferInstance
  have he : Epi ((splitCoverAbEvaluation R A).map (lim.map φ)) :=
    @limitMap_epi_after_evaluation (Discrete I)
      (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}) Ab.{u + 1}
      (inferInstance : Category.{0} (Discrete I))
      (inferInstance : Category.{u + 1}
        (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}))
      (inferInstance : Category.{u + 1} Ab.{u + 1})
      inferInstance inferInstance inferInstance inferInstance
      (splitCoverAbEvaluation R A) inferInstance inferInstance F G φ hφ
  exact (AddCommGrpCat.epi_iff_surjective
    ((splitCoverAbEvaluation R A).map (lim.map φ))).mp he

/-- Every small product is exact in the abelian-sheaf category on Spec R. In
particular this applies to the countable p-adic coefficient tower. -/
theorem affineProetaleAb_hasExactProducts (I : Type) :
    HasExactLimitsOfShape (Discrete I)
      (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}) := by
  letI := affineProetaleAb_product_preservesEpimorphisms R I
  exact hasExactLimitsOfShape_of_preservesEpi
    (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}) (Discrete I)

theorem affineProetaleAb_countableAB4Star :
    CountableAB4Star (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}) := by
  letI := affineProetaleAb_hasExactProducts R ℕ
  exact CountableAB4Star.of_hasExactLimitsOfShape_nat
    (Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1})

end Ladic
