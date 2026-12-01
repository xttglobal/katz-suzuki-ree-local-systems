/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! A map from a local spectrum factors through any open chart containing
its closed-point image. The induced ring map retains the original generic map. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false

theorem localSpec_range_subset_of_closedPoint {R : CommRingCat.{u}} [IsLocalRing R]
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) : Set.range f ⊆ Set.range i := by
  have h : f ⁻¹ᵁ i.opensRange = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem f hx
  rintro _ ⟨y, rfl⟩
  have hy : y ∈ f ⁻¹ᵁ i.opensRange := by rw [h]; trivial
  exact hy

def localSpecOpenChartLift {R : CommRingCat.{u}} [IsLocalRing R]
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) : Spec R ⟶ U :=
  IsOpenImmersion.lift i f (localSpec_range_subset_of_closedPoint i f hx)

theorem localSpecOpenChartLift_fac {R : CommRingCat.{u}} [IsLocalRing R]
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) :
    localSpecOpenChartLift i f hx ≫ i = f := IsOpenImmersion.lift_fac _ _ _

def localSpecOpenChartRingMap {R S : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) : S ⟶ R :=
  (Scheme.Spec.preimage (localSpecOpenChartLift i f hx)).unop

theorem localSpecOpenChartRingMap_spec {R S : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) :
    Spec.map (localSpecOpenChartRingMap i f hx) = localSpecOpenChartLift i f hx :=
  Scheme.Spec.map_preimage _

theorem localSpecOpenChartRingMap_fac {R S : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) :
    Spec.map (localSpecOpenChartRingMap i f hx) ≫ i = f := by
  rw [localSpecOpenChartRingMap_spec, localSpecOpenChartLift_fac]

/-- The chart ring map commutes with the specified maps to the same field. -/
theorem localSpecOpenChartRingMap_generic {R S K : CommRingCat.{u}} [IsLocalRing R]
    {X : Scheme.{u}} (i : Spec S ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i) (α : S ⟶ K) (ι : R ⟶ K)
    (h : Spec.map ι ≫ f = Spec.map α ≫ i) :
    localSpecOpenChartRingMap i f hx ≫ ι = α := by
  apply Spec.map_injective
  rw [Spec.map_comp]
  apply (cancel_mono i).mp
  rw [Category.assoc, localSpecOpenChartRingMap_fac]
  exact h

theorem localSpecOpenChartLift_stalkMap_isIso {R : CommRingCat.{u}} [IsLocalRing R]
    {U X : Scheme.{u}} (i : U ⟶ X) [IsOpenImmersion i] (f : Spec R ⟶ X)
    (hx : f (IsLocalRing.closedPoint R) ∈ Set.range i)
    [IsIso (f.stalkMap (IsLocalRing.closedPoint R))] :
    IsIso ((localSpecOpenChartLift i f hx).stalkMap (IsLocalRing.closedPoint R)) := by
  haveI : IsIso ((localSpecOpenChartLift i f hx ≫ i).stalkMap
      (IsLocalRing.closedPoint R)) := by rw [localSpecOpenChartLift_fac]; infer_instance
  haveI : IsIso (i.stalkMap ((localSpecOpenChartLift i f hx) (IsLocalRing.closedPoint R)) ≫
      (localSpecOpenChartLift i f hx).stalkMap (IsLocalRing.closedPoint R)) := by
    rw [← Scheme.Hom.stalkMap_comp]
    infer_instance
  exact IsIso.of_isIso_comp_left
    (i.stalkMap ((localSpecOpenChartLift i f hx) (IsLocalRing.closedPoint R))) _

end Ladic
