/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientHigherDirectImageCore
public import Ladic.WeaklyEtaleCoefficientInjectives
public import Ladic.WeaklyEtaleCoefficientPullbackExact
public import Ladic.WeaklyEtaleCoefficientBaseChange
public import Ladic.InjectiveResolutionMap
public import Ladic.RightDerivedExactPostcomp

/-! Higher direct images commute with weakly etale localization. The
injective-preservation input is proved from the constructed all-arrow
slice left adjoint; the Cartesian underived comparison retains the
scheme/site maps and coefficient homomorphisms. This concerns the
coefficient cohomology construction, with no Fourier rank or classical
constructible comparison asserted.
-/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X Y V W : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
  (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [WeaklyEtale j] [WeaklyEtale j'] (h : IsPullback g j' j f)

def largeCoefficientHigherWeaklyEtaleBaseChangeIso (n : ℕ) :
    largeCoefficientHigherDirectImage K f n ⋙ largeCoefficientPullback K j ≅
      largeCoefficientPullback K j' ⋙ largeCoefficientHigherDirectImage K g n :=
  (rightDerivedExactPostcompIso (largeCoefficientPushforward K f)
    (largeCoefficientPullback K j) n).symm ≪≫
    rightDerivedNatIso _ (largeCoefficientWeaklyEtalePullbackPushforwardIso K g j' j f h) n ≪≫
    (exactPrecompRightDerivedIso (largeCoefficientPullback K j')
      (largeCoefficientPushforward K g) n).symm

end Ladic
