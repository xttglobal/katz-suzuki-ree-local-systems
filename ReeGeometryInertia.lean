/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGeometryFibre
import ReeGeometrySemilinear
import Ree.OriginalProperCubicIntegral

/-! Semilinear action on the compact pair. The only external extension
input is the general extension theorem for rational maps of proper smooth
curves, in its semilinear form. -/

noncomputable section
namespace Ree.LaurentTower

open Ladic Polynomial CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000

/-- A dense-open isomorphism of an integral smooth proper curve extends
over the boundary. The finite map to the projective line ensures dimension
at most one. Stacks Project, Lemma 53.2.2 (0BXZ), applied in each direction
after transporting the target structure map by the base isomorphism. -/
def ExtendSmoothProperCurveAut (L : Type) [Field L] [CharP L 3] : Prop :=
  ∀ {U P : Scheme} (j : U ⟶ P) [IsOpenImmersion j] [IsIntegral P]
    (p : P ⟶ Spec (.of L)) [IsProper p] [Smooth p]
    (f : P ⟶ InfinityChart.RationalBase.base (K := L)) [IsFinite f],
    f ≫ InfinityChart.RationalBase.structureMap = p →
    DenseRange j →
    ∀ (a : U ≅ U) (σ : Spec (.of L) ≅ Spec (.of L)),
      a.hom ≫ j ≫ p = j ≫ p ≫ σ.hom →
      ∃ b : P ≅ P, a.hom ≫ j = j ≫ b.hom ∧ b.hom ≫ p = p ≫ σ.hom

variable {L : Type} [Field L] [CharP L 3]
variable (n : ℕ) (σ : L ≃+* L) (s η : Lˣ)
variable (hσ : σ (s : L) = ((η * s : Lˣ) : L)) (hη : η ^ (q n - 1) = 1)
local notation "s₀" => (s : L)
local notation "A" => OriginalLocalFourierProductAlgebra n s₀
local notation "B" => QuadraticLocalCurveAlgebra n s₀
local notation "j" => originalGeometryFibreOpen n s₀ s.ne_zero
local notation "p" => InfinityChart.gluedStructure n s₀ s.ne_zero
local notation "act" => originalGeometryProductRingAction n σ s η hσ hη

/-- The semilinear action on the product algebra covers the
coefficient-field automorphism. -/
theorem originalGeometryProductRingAction_constant (x : L) :
    act (algebraMap L[X] A (C x)) = algebraMap L[X] A (C (σ x)) := by
  letI := quadraticCurveQuotientAlgebra n s₀
  let e := originalLocalFourierProductCurveEquiv n s₀ s.ne_zero
  have hbase (z : L) : e (algebraMap L[X] A (C z)) = algebraMap L[X] B (C z) := by
    change e (algebraMap (LocalQuotientCurveAlgebra n s₀) A
      (algebraMap L[X] (LocalQuotientCurveAlgebra n s₀) (C z))) = _
    rw [e.commutes]
    exact (quadraticCurveQuotientHom n s₀).commutes z
  apply e.injective
  change e (e.symm (originalGeometryQuadraticRingAction n σ s η hσ hη
    (e (algebraMap L[X] A (C x))))) = _
  rw [e.apply_symm_apply, hbase, hbase, originalGeometryQuadraticRingAction_base,
    originalGeometryPolynomialAction_apply, Polynomial.map_C, C_comp]
  rfl

private theorem originalGeometryInertia_affine_over :
    Spec.map (CommRingCat.ofHom (act).toRingHom) ≫ j ≫ p =
      j ≫ p ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  rw [← Category.assoc j p, originalGeometryFibre_structureSquare, ← Spec.map_comp,
    ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of L ⟶ CommRingCat.of A => Spec.map f)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  exact originalGeometryProductRingAction_constant n σ s η hσ hη

/-- The exact affine product is dense in the smooth proper model. -/
theorem originalGeometryFibre_dense (s : L) (hs : s ≠ 0) :
    DenseRange (originalGeometryFibreOpen n s hs) := by
  letI := InfinityChart.originalCubicGluedCurve_integral n s hs
  letI := quadraticLocalCurve_isIntegral n s hs
  letI : Nonempty (Spec (.of (OriginalLocalFourierProductAlgebra n s))) :=
    Nonempty.map (originalGeometryFibreAffineIso n s hs).inv inferInstance
  exact IsOpenMap.denseRange_of_isPreirreducibleSpace _
    (originalGeometryFibreOpen n s hs).isOpenEmbedding.isOpenMap

/-- The proper/open-pair action is the extension of the exact affine
semilinear action and covers the same coefficient-field automorphism. -/
theorem originalGeometryInertiaCompactPair
    (extend : ExtendSmoothProperCurveAut L) :
    ∃ a : CompactPairAut j,
      a.affine.hom = Spec.map (CommRingCat.ofHom (act).toRingHom) ∧
      a.proper.hom ≫ p = p ≫ Spec.map (CommRingCat.ofHom σ.toRingHom) := by
  letI := InfinityChart.originalCubicGluedCurve_integral n s₀ s.ne_zero
  letI := InfinityChart.gluedStructure_smooth n s₀ s.ne_zero
  let a := Scheme.Spec.mapIso (act).toCommRingCatIso.op
  let b := Scheme.Spec.mapIso σ.toCommRingCatIso.op
  obtain ⟨g, hgj, hgp⟩ := extend j p (InfinityChart.cubicMap n s₀ s.ne_zero)
    (InfinityChart.cubicMap_structure n s₀ s.ne_zero)
    (originalGeometryFibre_dense n s₀ s.ne_zero) a b
    (originalGeometryInertia_affine_over n σ s η hσ hη)
  exact ⟨⟨a, g, hgj⟩, rfl, hgp⟩

end Ree.LaurentTower
