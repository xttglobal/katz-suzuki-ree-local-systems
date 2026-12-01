/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteBoundaryPointLocalization
import Mathlib.Topology.JacobsonSpace

/-! The usual short exact sequence of an open immersion and its closed
complement on abelian étale sheaves (Stacks Project, 095L), specialized
to a disjoint finite union of rational points. On the big étale site
the sequence is tested on the small étale site of each test scheme,
with extension by zero commuting with base change (Stacks, 03S6).
The construction of all boundary sections and the degree-one
surjection from this sheaf-level input are checked below. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
  Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 750000

local notation "K(" X ")" => Scheme.etaleTopology.over X

/-- The canonical open/closed étale sheaf sequence for a finite disjoint
closed boundary. The conclusion concerns three abelian sheaves. -/
def EtaleFinitePointOpenClosedExactness : Prop :=
  ∀ {k : Type} [Field k] [IsAlgClosed k] {U Y : Scheme.{0}} (j : U ⟶ Y)
    [IsOpenImmersion j] {ι : Type} [Finite ι] (s : ι → (Spec (.of k) ⟶ Y))
    [∀ i, IsClosedImmersion (s i)],
    Function.Injective (fun i => s i (IsLocalRing.closedPoint k)) →
    Set.range (fun i => s i (IsLocalRing.closedPoint k)) = (Set.range j)ᶜ →
    ∀ Λ : Ab.{1},
      let f := (supportToConstant K(Y) (Over.mk j) (algebraicOpen_subterminal j)).app Λ
      let g := Pi.lift fun i => finiteBoundaryRestriction (s i) Λ
      ∃ zero : f ≫ g = 0, (ShortComplex.mk f g zero).ShortExact

private theorem finiteBoundary_closedPoint {Y U : Scheme.{0}} {k : Type} [Field k] [IsAlgClosed k]
    (j : U ⟶ Y) [IsOpenImmersion j] (p : Y ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (h : (Set.range j)ᶜ.Finite) (i : {y : Y // y ∉ Set.range j}) : IsClosed ({i.val} : Set Y) := by
  let B : Set Y := (Set.range j)ᶜ
  have closed : IsClosed B := j.isOpenEmbedding.isOpen_range.isClosed_compl
  letI : JacobsonSpace Y := LocallyOfFiniteType.jacobsonSpace p
  letI : JacobsonSpace B := JacobsonSpace.of_isClosedEmbedding closed.isClosedEmbedding_subtypeVal
  letI : Finite B := h
  have singleton : IsClosed ({i} : Set B) := isClosed_singleton
  simpa only [Set.image_singleton] using closed.isClosedMap_subtype_val {i} singleton

theorem smoothFiniteBoundaryLocalization_of_etaleExactness (ℓ : ℕ)
    (exactness : EtaleFinitePointOpenClosedExactness) : SmoothFiniteBoundaryLocalization ℓ := by
  intro k _ _ _ U Y j _ p _ _ finite r
  let B : Set Y := (Set.range j)ᶜ
  letI : Finite B := finite
  let s (i : B) := pointOfClosedPoint p i.val (finiteBoundary_closedPoint j p finite i)
  letI (i : B) : IsClosedImmersion (s i) := isClosedImmersion_of_comp_eq_id p (s i)
    (pointOfClosedPoint_comp p i.val _)
  have points (i : B) : s i (IsLocalRing.closedPoint k) = i.val :=
    pointOfClosedPoint_apply _ _ _ _
  have injective : Function.Injective (fun i => s i (IsLocalRing.closedPoint k)) := by
    intro i t e
    exact Subtype.ext ((points i).symm.trans (e.trans (points t)))
  have range : Set.range (fun i => s i (IsLocalRing.closedPoint k)) = B := by
    rw [show (fun i : B => s i (IsLocalRing.closedPoint k)) = Subtype.val from funext points]
    exact Subtype.range_coe
  let Λ := AddCommGrpCat.of (ULift.{1} (ZMod (ℓ ^ r)))
  obtain ⟨zero,shortExact⟩ := exactness j s injective range Λ
  exact finiteCompactForget_surjective_of_pointSequence j s Λ zero shortExact

end Katz.AnalyticSite
