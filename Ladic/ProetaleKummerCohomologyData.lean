/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerPullbackData
import all Ladic.ProetaleKummerObjects
import all Ladic.ProetaleKummerPullbackData
import Ladic.ProetaleCohomologyPullbackNaturality
import Ladic.ProetaleKummerPullback
import Ladic.KummerCohomology

/-! The unchanged Ext pullbacks on the small Kummer data interface. Only
the coefficient-square law is exposed. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

abbrev KummerRootsH (X : Scheme.{u}) (n i : ℕ) := Sheaf.H.{u+1,u+1} (kummerRoots X n) i
abbrev KummerGmH (X : Scheme.{u}) (i : ℕ) := Sheaf.H.{u+1,u+1} (kummerGm X) i

def kummerCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : Sheaf (ProEt.topology Y) Ab.{u+1}) (i : ℕ) :
    Sheaf.H.{u+1,u+1} A i →+ Sheaf.H.{u+1,u+1} ((kummerInverseImage f).obj A) i :=
  proetaleCohomologyPullback f A i

def kummerRootsCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (n i : ℕ) :
    KummerRootsH Y n i →+ KummerRootsH X n i :=
  proetaleRootsOfUnityCohomologyPullback f n i

def kummerGmCohomologyPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (i : ℕ) :
    KummerGmH Y i →+ KummerGmH X i :=
  proetaleGmCohomologyPullback f i

private theorem kummerRootsCohomologyPullback_apply_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) (x : KummerRootsH Y n i) :
    kummerRootsCohomologyPullback f n i x =
      Sheaf.H.map (kummerRootsPullback f n) i
        (kummerCohomologyPullback f (kummerRoots Y n) i x) := rfl

theorem kummerRootsCohomologyPullback_apply {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) (x : KummerRootsH Y n i) :
    kummerRootsCohomologyPullback f n i x =
      Sheaf.H.map (kummerRootsPullback f n) i
        (kummerCohomologyPullback f (kummerRoots Y n) i x) :=
  kummerRootsCohomologyPullback_apply_proof f n i x

private theorem kummerCohomologyPullback_square_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Sheaf (ProEt.topology Y) Ab.{u+1}}
    {A' B' : Sheaf (ProEt.topology X) Ab.{u+1}}
    (a : A ⟶ B) (b : A' ⟶ B')
    (cA : (kummerInverseImage f).obj A ⟶ A') (cB : (kummerInverseImage f).obj B ⟶ B')
    (h : (kummerInverseImage f).map a ≫ cB = cA ≫ b)
    (i : ℕ) (x : Sheaf.H.{u+1,u+1} A i) :
    Sheaf.H.map b i (Sheaf.H.map cA i (kummerCohomologyPullback f A i x)) =
      Sheaf.H.map cB i (kummerCohomologyPullback f B i (Sheaf.H.map a i x)) :=
  proetaleCohomologyPullback_coefficient_square f a b cA cB h i x

theorem kummerCohomologyPullback_square {X Y : Scheme.{u}} (f : X ⟶ Y)
    {A B : Sheaf (ProEt.topology Y) Ab.{u+1}}
    {A' B' : Sheaf (ProEt.topology X) Ab.{u+1}}
    (a : A ⟶ B) (b : A' ⟶ B')
    (cA : (kummerInverseImage f).obj A ⟶ A') (cB : (kummerInverseImage f).obj B ⟶ B')
    (h : (kummerInverseImage f).map a ≫ cB = cA ≫ b)
    (i : ℕ) (x : Sheaf.H.{u+1,u+1} A i) :
    Sheaf.H.map b i (Sheaf.H.map cA i (kummerCohomologyPullback f A i x)) =
      Sheaf.H.map cB i (kummerCohomologyPullback f B i (Sheaf.H.map a i x)) :=
  kummerCohomologyPullback_square_proof f a b cA cB h i x

private theorem kummerCohomologyInclusion_naturality_proof {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) (x : KummerRootsH Y n i) :
    Sheaf.H.map (kummerInclusion X n) i (kummerRootsCohomologyPullback f n i x) =
      kummerGmCohomologyPullback f i (Sheaf.H.map (kummerInclusion Y n) i x) :=
  proetaleKummerCohomologyPullback_naturality f n i x

theorem kummerCohomologyInclusion_naturality {X Y : Scheme.{u}} (f : X ⟶ Y)
    (n i : ℕ) (x : KummerRootsH Y n i) :
    Sheaf.H.map (kummerInclusion X n) i (kummerRootsCohomologyPullback f n i x) =
      kummerGmCohomologyPullback f i (Sheaf.H.map (kummerInclusion Y n) i x) :=
  kummerCohomologyInclusion_naturality_proof f n i x

private theorem kummerPower_cohomology_proof (X : Scheme.{u}) (n i : ℕ) (x : KummerGmH X i) :
    Sheaf.H.map (kummerPower X n) i x = n • x :=
  proetaleMultiplicativePower_cohomology X n i x

theorem kummerPower_cohomology (X : Scheme.{u}) (n i : ℕ) (x : KummerGmH X i) :
    Sheaf.H.map (kummerPower X n) i x = n • x := kummerPower_cohomology_proof X n i x

private theorem kummerRootsH_nsmul_proof (X : Scheme.{u}) (n i : ℕ) (x : KummerRootsH X n i) :
    n • x = 0 := proetaleRootsOfUnity_cohomology_nsmul X n i x

theorem kummerRootsH_nsmul (X : Scheme.{u}) (n i : ℕ) (x : KummerRootsH X n i) :
    n • x = 0 := kummerRootsH_nsmul_proof X n i x

end Ladic
