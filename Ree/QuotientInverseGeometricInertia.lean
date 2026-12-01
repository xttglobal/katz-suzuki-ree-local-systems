/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.QuotientInverseNormalizationEquivariance
public import Ree.QuotientInverseNormalizationClosedFiber
public import Ree.GrossGeometricInertia

/-! Inverse-target normalization specialization.
 Algebraic inertia is the stabilizer of a field-valued point
of the Ree curve, on the normalization chart. In particular its order at
a closed base point is the local ramification index. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

private theorem inertia_ker_iff {G R K : Type} [Group G] [CommRing R] [CommRing K]
    [MulSemiringAction G R] (φ : R →+* K) (g : G) :
    g ∈ (RingHom.ker φ).inertia G ↔ φ.comp (MulSemiringAction.toRingHom G R g) = φ := by
  constructor
  · intro h
    apply RingHom.ext
    intro x
    have hx := h x
    change φ (g • x - x) = 0 at hx
    change φ (g • x) = φ x
    simpa only [map_sub, sub_eq_zero] using hx
  · intro h x
    change φ (g • x - x) = 0
    have hx := RingHom.congr_fun h x
    change φ (g • x) = φ x at hx
    rw [map_sub, hx, sub_self]

set_option backward.isDefEq.respectTransparency false in
private theorem affine_point_fixed_iff {G R K : Type} [Group G] [CommRing R] [Field K]
    [MulSemiringAction G R] {X : Scheme} (j : Spec (.of R) ⟶ X) [Mono j]
    (a : X ⟶ X) (φ : R →+* K) (g : G)
    (he : Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G R g⁻¹)) ≫ j = j ≫ a) :
    (Spec.map (CommRingCat.ofHom φ) ≫ j) ≫ a = Spec.map (CommRingCat.ofHom φ) ≫ j ↔
      g ∈ (RingHom.ker φ).inertia G := by
  rw [Category.assoc, ← he, ← Category.assoc, cancel_mono, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom (φ.comp (MulSemiringAction.toRingHom G R g⁻¹))) =
    Spec.map (CommRingCat.ofHom φ) ↔ _
  constructor
  · intro h
    have hr := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
    exact inv_mem_iff.mp ((inertia_ker_iff φ g⁻¹).mpr hr)
  · intro h
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom r))
      ((inertia_ker_iff φ g⁻¹).mp (inv_mem h))

theorem reeQuotientInverseNormalization_geometric_inertia (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K) :
    reeGeometricStabilizer n (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n) =
      (RingHom.ker φ).inertia (ReeMatrixGroup n) := by
  apply Subgroup.ext
  intro g
  exact affine_point_fixed_iff (reeQuotientInverseNormalizationChart n) (matrixCurveAction n g).hom φ g
    (reeQuotientInverseNormalizationChart_equivariant n g)

theorem reeQuotientInverseNormalization_geometric_ramification (n : ℕ) {K : Type} [Field K]
    (φ : reeQuotientInverseNormalization n →+* K)
    (p : Ideal (reeQuotientInversePolynomialRing n)) [p.IsMaximal] [(RingHom.ker φ).LiesOver p] :
    Nat.card (reeGeometricStabilizer n
      (Spec.map (CommRingCat.ofHom φ) ≫ reeQuotientInverseNormalizationChart n)) =
        (RingHom.ker φ).ramificationIdx (reeQuotientInversePolynomialRing n) := by
  letI := RingHom.ker_isPrime φ
  exact (congrArg (fun H : Subgroup (ReeMatrixGroup n) => Nat.card H)
    (reeQuotientInverseNormalization_geometric_inertia n φ)).trans
    (reeQuotientInverseNormalization_inertia_card n p (RingHom.ker φ))

end Ree.RationalEquationField
