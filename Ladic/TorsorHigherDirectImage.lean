/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricTorsorExact
public import Ladic.InjectiveResolutionMap
public import Ladic.RightDerivedExactPostcomp
public import Ladic.CoefficientOpenComposition

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u w
namespace Ladic.FiniteCover

/-- Positive right-derived functors of an exact additive functor vanish. -/
theorem exactFunctorHigher_isZero {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] [F.PreservesHomology] (M : C) (n : ℕ) :
    IsZero ((F.rightDerived (n + 1)).obj M) := by
  let I := injectiveResolution M
  have hz := (I.cocomplex_exactAt_succ n).isZero_homology
  exact (F.map_isZero hz).of_iso
    (I.isoRightDerivedObj F (n + 1) ≪≫ (exactFunctorHomologyIso F (n + 1)).app I.cocomplex)

variable {X : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] {U : X.ProEt}
  {G : Type w} [Group G] [Finite G] (a : G →* Aut U) [IsIso (proetaleDeckMap a)]
  (hU : (ProEt.topology X).CoversTop (fun _ : Unit => U))

include a hU

theorem torsorHigherDirectImage_isZero
    (M : SheafOfModules.{u + 1} (largeCoefficientRing U.left K)) (n : ℕ) :
    IsZero ((largeCoefficientHigherDirectImage K U.hom (n + 1)).obj M) := by
  letI := geometricTorsorPushforward_preservesHomology K a hU
  exact exactFunctorHigher_isZero (largeCoefficientPushforward K U.hom) M n

/-- Cohomology of the finite-torsor direct image is cohomology upstairs:
the canonical comparison is natural in every coefficient sheaf and degree. -/
noncomputable def torsorHigherDirectImageCompIso {Y : Scheme.{u}} (g : X ⟶ Y) (n : ℕ) :
    largeCoefficientPushforward K U.hom ⋙ largeCoefficientHigherDirectImage K g n ≅
      largeCoefficientHigherDirectImage K (U.hom ≫ g) n := by
  letI := geometricTorsorPushforward_preservesHomology K a hU
  exact exactPrecompRightDerivedIso (largeCoefficientPushforward K U.hom)
      (largeCoefficientPushforward K g) n ≪≫
    rightDerivedNatIso _ (largeCoefficientPushforwardCompIso K U.hom g) n

end Ladic.FiniteCover
