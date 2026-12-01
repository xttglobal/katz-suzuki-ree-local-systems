/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerTowerNaturality
public import Ladic.AdditiveTorsionTateMap

/-! Compatible roots-cohomology sequences map to the torsion Tate group
of structural Gm cohomology, naturally under geometric pullback. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

def kummerRootsTower (X : Scheme.{u}) (ℓ i : ℕ) :=
  compatibleSequenceSubgroup (fun r => KummerRootsH X (ℓ ^ r) i)
    (fun r => Sheaf.H.map (kummerTransition X ℓ r) i)

def kummerRootsTowerPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (ℓ i : ℕ) :
    kummerRootsTower Y ℓ i →+ kummerRootsTower X ℓ i := by
  change compatibleSequenceSubgroup (fun r => KummerRootsH Y (ℓ ^ r) i)
      (fun r => Sheaf.H.map (kummerTransition Y ℓ r) i) →+
    compatibleSequenceSubgroup (fun r => KummerRootsH X (ℓ ^ r) i)
      (fun r => Sheaf.H.map (kummerTransition X ℓ r) i)
  exact compatibleSequenceMap
    (A := fun r => KummerRootsH Y (ℓ ^ r) i)
    (B := fun r => KummerRootsH X (ℓ ^ r) i)
    (fun r => Sheaf.H.map (kummerTransition Y ℓ r) i)
    (fun r => Sheaf.H.map (kummerTransition X ℓ r) i)
    (fun r => kummerRootsCohomologyPullback f (ℓ ^ r) i)
    (fun r x => kummerRootsCohomologyPullback_transition f ℓ r i x)

def kummerCohomologyTorsionMap (X : Scheme.{u}) (n i : ℕ) :
    KummerRootsH X n i →+ additiveTorsionSubgroup (KummerGmH X i) n :=
  (Sheaf.H.map (kummerInclusion X n) i).codRestrict _ (by
    intro x
    change n • Sheaf.H.map (kummerInclusion X n) i x = 0
    exact (map_nsmul (Sheaf.H.map (kummerInclusion X n) i) n x).symm.trans
      ((congrArg (Sheaf.H.map (kummerInclusion X n) i) (kummerRootsH_nsmul X n i x)).trans
        (Sheaf.H.map (kummerInclusion X n) i).map_zero))

/-- Coordinatewise Kummer inclusion gives a map of compatible systems. -/
def kummerTateMap (X : Scheme.{u}) (ℓ i : ℕ) :
    kummerRootsTower X ℓ i →+ additiveTorsionTate (KummerGmH X i) ℓ := by
  change compatibleSequenceSubgroup (fun r => KummerRootsH X (ℓ ^ r) i)
      (fun r => Sheaf.H.map (kummerTransition X ℓ r) i) →+
    compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup (KummerGmH X i) (ℓ ^ r))
      (additiveTorsionTransition (KummerGmH X i) ℓ)
  exact compatibleSequenceMap
    (A := fun r => KummerRootsH X (ℓ ^ r) i)
    (B := fun r => additiveTorsionSubgroup (KummerGmH X i) (ℓ ^ r))
    (fun r => Sheaf.H.map (kummerTransition X ℓ r) i)
    (additiveTorsionTransition (KummerGmH X i) ℓ)
    (fun r => kummerCohomologyTorsionMap X (ℓ ^ r) i)
    (fun r x => Subtype.ext (kummerCohomologyInclusion_transition X ℓ r i x).symm)

/-- This pullback is induced by the Ext-defined Gm cohomology map. -/
def kummerGmTatePullback {X Y : Scheme.{u}} (f : X ⟶ Y) (ℓ i : ℕ) :
    additiveTorsionTate (KummerGmH Y i) ℓ →+ additiveTorsionTate (KummerGmH X i) ℓ :=
  additiveTorsionTateMap (kummerGmCohomologyPullback f i) ℓ

theorem kummerRootsTowerPullback_coordinate {X Y : Scheme.{u}} (f : X ⟶ Y) (ℓ i : ℕ)
    (x : kummerRootsTower Y ℓ i) (r : ℕ) :
    (kummerRootsTowerPullback f ℓ i x).val r =
      kummerRootsCohomologyPullback f (ℓ ^ r) i (x.val r) := rfl

theorem kummerTateMap_coordinate (X : Scheme.{u}) (ℓ i : ℕ)
    (x : kummerRootsTower X ℓ i) (r : ℕ) :
    ((kummerTateMap X ℓ i x).val r).val =
      Sheaf.H.map (kummerInclusion X (ℓ ^ r)) i (x.val r) := rfl

/-- Geometric pullback commutes with the Kummer Tate map. -/
theorem kummerTateMap_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) (ℓ i : ℕ)
    (x : kummerRootsTower Y ℓ i) :
    kummerTateMap X ℓ i (kummerRootsTowerPullback f ℓ i x) =
      kummerGmTatePullback f ℓ i (kummerTateMap Y ℓ i x) := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  exact kummerCohomologyInclusion_naturality f (ℓ ^ r) i (x.val r)

end Ladic
