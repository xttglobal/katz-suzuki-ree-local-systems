/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactActionSquare
import FiniteCompactOpenBoundary
import FiniteCompactOpenCohomology
import ReeCompactCoproductCoordinates

/-! Functorial finite-coproduct coordinates for the compact first
cohomology. An automorphism may carry one component to a different one. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open Katz.GaussChartSpecialization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {I : Type} [Fintype I] {U P Y : Scheme} (j : U ⟶ P) [IsOpenImmersion j]
    (e : (∐ fun _ : I => U) ≅ Y) (k : Y ⟶ ∐ fun _ : I => P) [IsOpenImmersion k]
    (w : ∀ i, Sigma.ι (fun _ : I => U) i ≫ e.hom ≫ k = j ≫ Sigma.ι (fun _ : I => P) i)
local notation "Pu" => fun _ : I => P
local notation "Uu" => fun _ : I => U
local notation "T" => ∐ Pu
local notation "inc" => Sigma.ι Pu
local notation "H" => largeCoefficientGlobalCohomology E
local notation "R" => largeCoefficientOpenRestriction E
local notation "D" => largeCoefficientPushforward E
local notation "S" => fun X => SheafOfModules.unit (largeCoefficientRing X E)
local notation "M" => (boundaryOnUnit E k).X₁
local notation "N" => (boundaryOnUnit E j).X₁
local notation "sq" => componentSquare Uu Pu (fun _ => j) e k w
local notation "φ" => fun i => openBoundaryOnUnitIso E _ _ _ _ (sq i)

def pairForward {Z Z' : Scheme} {j : Z ⟶ Z'} [IsOpenImmersion j] (a : CompactPairAut j) :
    (boundaryOnUnit E j).X₁ ⟶ (D a.proper.hom).obj (boundaryOnUnit E j).X₁ :=
  coefficientOpenNativeRestrictedForward E j a.affine a.proper a.square (S Z')
    (largeCoefficientUnitForward E a.proper.hom)

theorem pairForward_counit {Z Z' : Scheme} {j : Z ⟶ Z'} [IsOpenImmersion j] (a : CompactPairAut j) :
    pairForward E a ≫ (D a.proper.hom).map (boundaryOnUnit E j).f =
    (boundaryOnUnit E j).f ≫ largeCoefficientUnitForward E a.proper.hom :=
  coefficientOpenNativeRestrictedForward_counit E j a.affine a.proper a.square _ _

def permutedCompactCoordinates : CompactHOne E k ≃ₗ[E] (I → CompactHOne E j) :=
  (openCoordinates E Pu 1 M).trans (LinearEquiv.piCongrRight (fun i =>
    ((H P 1).mapIso (φ i)).toLinearEquiv))

theorem permutedCompactCoordinates_apply (x : CompactHOne E k) (i : I) :
    permutedCompactCoordinates E j e k w x i =
      (H P 1).map (φ i).hom ((openCohomologyPullback E (inc i) 1).app M x) := by
  change (H P 1).map (φ i).hom (openCoordinates E Pu 1 M x i) = _
  rw [openCoordinates_apply]

theorem permutedCompactCoordinates_action (a : CompactPairAut k) (p : Equiv.Perm I)
    (c : I → CompactPairAut j) (t : ∀ i, inc i ≫ a.proper.hom = (c i).proper.hom ≫ inc (p i)) (x) (i : I) :
    permutedCompactCoordinates E j e k w (compactHOneAction E a x) i =
      compactHOneAction E (c i) (permutedCompactCoordinates E j e k w x (p i)) := by
  let b := (c i).proper
  let A := D a.proper.hom
  let B := D b.hom
  let Pi' := R (inc i)
  let Qi := R (inc (p i))
  let cart : IsPullback b.hom (inc i) (inc (p i)) a.proper.hom :=
    IsPullback.of_horiz_isIso ⟨(t i).symm⟩
  let d := (largeCoefficientOpenRestrictionPushforwardIso E b.hom (inc i) (inc (p i)) a.proper.hom cart).hom
  let cp := (φ i).hom
  let cq := (φ (p i)).hom
  let pp := (coefficientOpenUnitRestrictionIso E (inc i)).hom
  let pq := (coefficientOpenUnitRestrictionIso E (inc (p i))).hom
  let u := (boundaryOnUnit E k).f
  let v := (boundaryOnUnit E j).f
  haveI : Mono v := (largeCoefficientOpenBoundarySequence_shortExact E j (S P)).mono_f
  have compatible : Qi.map (pairForward E a) ≫ d.app M ≫ B.map cp = cq ≫ pairForward E (c i) :=
    actionOnSubobject A B Pi' Qi d u v (largeCoefficientUnitForward E a.proper.hom) (pairForward E a)
      (largeCoefficientUnitForward E b.hom) (pairForward E (c i)) cp cq pp pq
      (openUnit_cartesian E _ _ _ _ cart) (pairForward_counit E a) (pairForward_counit E (c i))
      (openBoundaryOnUnitIso_counit E _ _ _ _ (sq i)) (openBoundaryOnUnitIso_counit E _ _ _ _ (sq (p i)))
  let compA := largeCoefficientSchemeIsoGlobalCohomologyIso E a.proper 1
  let compB := largeCoefficientSchemeIsoGlobalCohomologyIso E b 1
  have eq := cohomologyActionSquare A B Pi' Qi d (H T 1) (H P 1) compA compB
    (openCohomologyPullback E (inc i) 1) (openCohomologyPullback E (inc (p i)) 1)
    (pairForward E a) (pairForward E (c i)) cp cq
    (openCohomology_cartesian E a.proper b (inc i) (inc (p i)) cart 1 M) compatible
  rw [permutedCompactCoordinates_apply,permutedCompactCoordinates_apply]
  exact ConcreteCategory.congr_hom eq x

theorem finiteCompactCoproductCoordinates : Ree.LaurentTower.FiniteCompactCoproductCoordinates E := by
  intro I _ U P Y j _ e k _ w
  refine ⟨permutedCompactCoordinates E j e k w,?_⟩
  intro a p c _ t x i
  exact permutedCompactCoordinates_action E j e k w a p c t x i

end Katz.FiniteCompact
