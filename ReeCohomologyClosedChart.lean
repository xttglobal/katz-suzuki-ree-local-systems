/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! A closed subscheme contained in an affine chart has a quotient
presentation. Every closed field-valued point on a locally Noetherian scheme
has such a chart, with a finitely generated ideal. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory AlgebraicGeometry
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

structure ClosedChart {Z X : Scheme} (z : Z ⟶ X) where
  R : CommRingCat
  chart : Spec R ⟶ X
  openChart : IsOpenImmersion chart
  I : Ideal R
  fg : I.FG
  e : Z ≅ Spec (.of (R ⧸ I))
  factor : (e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ≫ chart = z

attribute [instance] ClosedChart.openChart

def closedPointChart {K : Type} [Field K] {X : Scheme} [IsLocallyNoetherian X]
    (z : Spec (.of K) ⟶ X) [IsClosedImmersion z] : ClosedChart z := by
  let x := z (IsLocalRing.closedPoint K)
  let a := X.affineOpenCover.idx x
  let R := X.affineOpenCover.X a
  let v : Spec R ⟶ X := X.affineOpenCover.f a
  have hv : Set.range z ⊆ Set.range v := by
    rintro _ ⟨y,rfl⟩
    rw [Subsingleton.elim y (IsLocalRing.closedPoint K)]
    exact X.affineOpenCover.covers x
  let q := IsOpenImmersion.lift v z hv
  have eq : q ≫ v = z := IsOpenImmersion.lift_fac _ _ _
  letI : IsClosedImmersion (q ≫ v) := eq ▸ inferInstanceAs (IsClosedImmersion z)
  letI : IsClosedImmersion q := IsClosedImmersion.of_comp q v
  haveI : IsNoetherianRing R := isLocallyNoetherian_Spec.mp (LocallyOfFiniteType.isLocallyNoetherian v)
  have h := (IsClosedImmersion.Spec_iff (R := R) (f := q)).mp (inferInstance : IsClosedImmersion q)
  let I := h.choose
  let e := h.choose_spec.choose
  have he := h.choose_spec.choose_spec
  exact ⟨R,v,inferInstance,I,I.fg_of_isNoetherianRing,e,he ▸ eq⟩

end Katz.FiniteBoundary
