/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerObjects
import all Ladic.ProetaleKummerObjects
import Ladic.ProetaleKummerCoefficientPullback

/-! Inverse-image maps, defined independently of the root transition
construction. Both constructions share the same kernel objects. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

def kummerInverseImage {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Sheaf (ProEt.topology Y) Ab.{u+1} ⥤ Sheaf (ProEt.topology X) Ab.{u+1} :=
  proetaleAbInverseImage f

def kummerGmPullback {X Y : Scheme.{u}} (f : X ⟶ Y) :
    (kummerInverseImage f).obj (kummerGm Y) ⟶ kummerGm X :=
  proetaleGmInverseImageMap f

def kummerRootsPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (kummerInverseImage f).obj (kummerRoots Y n) ⟶ kummerRoots X n :=
  proetaleRootsOfUnityInverseImageMap f n

private theorem kummerRootsPullback_inclusion_proof {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    kummerRootsPullback f n ≫ kummerInclusion X n =
      (kummerInverseImage f).map (kummerInclusion Y n) ≫ kummerGmPullback f :=
  proetaleRootsOfUnityInverseImageMap_inclusion f n

theorem kummerRootsPullback_inclusion {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    kummerRootsPullback f n ≫ kummerInclusion X n =
      (kummerInverseImage f).map (kummerInclusion Y n) ≫ kummerGmPullback f :=
  kummerRootsPullback_inclusion_proof f n

private theorem kummerGmPullback_power_proof {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (kummerInverseImage f).map (kummerPower Y n) ≫ kummerGmPullback f =
      kummerGmPullback f ≫ kummerPower X n :=
  proetaleGmInverseImageMap_power f n

theorem kummerGmPullback_power {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (kummerInverseImage f).map (kummerPower Y n) ≫ kummerGmPullback f =
      kummerGmPullback f ≫ kummerPower X n :=
  kummerGmPullback_power_proof f n

end Ladic
