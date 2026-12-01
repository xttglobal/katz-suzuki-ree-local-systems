/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiTorusFillingSource
import SuzukiFiberPathFillingSource
import ReeLocalFieldRigiditySource

/-! The ordinary inertia kernel theorem on a punctured affine line.
The open immersion has coordinate b⁻¹ on A¹. The added point has
uniformizer b⁻¹, so the torus coordinate b at that point is w⁻¹.
The source statement uses all paths from a standard algebraic local
geometric point and has no power-cover or finite-quotient data. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {k L : Type} [Field k] [Field L] [Algebra k L]
    (j : LaurentSeries k →ₐ[k] L)

/-- The geometric point with b=w⁻¹ in a Laurent coordinate of the
omitted point. -/
def inverseBoundaryPoint : Spec (.of L) ⟶ multiplicativeLine k :=
  Spec.map (CommRingCat.ofHom j.toRingHom) ≫
    multiplicativeLinePoint k (LaurentSeries k) (wildInverseCoordinate (k := k))⁻¹

theorem inverseBoundary_fixed (s : L ≃ₐ[j.fieldRange] L) :
    (Scheme.Spec.mapIso s.toRingEquiv.toCommRingCatIso.op).hom ≫ inverseBoundaryPoint j = inverseBoundaryPoint j := by
  have h : s.toRingHom.comp j.toRingHom = j.toRingHom := RingHom.ext (fun a => s.commutes (j.equivFieldRange a))
  unfold inverseBoundaryPoint
  rw [←Category.assoc]
  change (Spec.map (CommRingCat.ofHom s.toRingHom) ≫ Spec.map _) ≫ _ = _
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp,h]

def inverseBoundaryLoop [IsAlgClosed L] (s : L ≃ₐ[j.fieldRange] L) :
    FiniteEtaleFundamentalGroup (inverseBoundaryPoint j) :=
  finiteEtaleFiberPrecompose _ (krullFieldSpecIso s) (inverseBoundary_fixed j s)

/-- Stacks 0BTD on the normal affine line with a single point removed.
The remaining geometric inertia groups already vanish on the torus. -/
def AffineBoundaryInertiaGeneration : Prop :=
  ∀ {k L Ω : Type} [Field k] [IsAlgClosed k] [Field L] [IsAlgClosed L] [Field Ω] [IsAlgClosed Ω] [Algebra k L]
    (j : LaurentSeries k →ₐ[k] L), Algebra.IsAlgebraic j.fieldRange L →
    ∀ (z : Spec (.of Ω) ⟶ multiplicativeLine k)
      (N : Subgroup (FiniteEtaleFundamentalGroup z)), N.Normal → IsOpen N.carrier →
      (∀ (path : torusFiber (inverseBoundaryPoint j) ≅ torusFiber z) (s : L ≃ₐ[j.fieldRange] L),
        Aut.autMulEquivOfIso path (inverseBoundaryLoop j s) ∈ N) →
      (finiteEtaleBaseChangeFundamentalGroupMap (inverseKummerAffineInclusion k) z).ker ≤ N

end Suzuki.GrossMonodromy
