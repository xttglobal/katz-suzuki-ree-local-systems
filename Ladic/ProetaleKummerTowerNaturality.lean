/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerDataTransition
public import Ladic.ProetaleKummerCohomologyData

/-! Roots-of-unity tower naturality in every degree, using the verified
coefficient boundary and the original Ext pullbacks. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

/-- Each root-power transition commutes with geometric pullback. -/
theorem kummerRootsCohomologyPullback_transition {X Y : Scheme.{u}}
    (f : X ⟶ Y) (ℓ r i : ℕ) (x : KummerRootsH Y (ℓ ^ (r + 1)) i) :
    Sheaf.H.map (kummerTransition X ℓ r) i
        (kummerRootsCohomologyPullback f (ℓ ^ (r + 1)) i x) =
      kummerRootsCohomologyPullback f (ℓ ^ r) i
        (Sheaf.H.map (kummerTransition Y ℓ r) i x) :=
  (congrArg (Sheaf.H.map (kummerTransition X ℓ r) i)
    (kummerRootsCohomologyPullback_apply f (ℓ ^ (r + 1)) i x)).trans
    ((kummerCohomologyPullback_square f
      (kummerTransition Y ℓ r) (kummerTransition X ℓ r)
      (kummerRootsPullback f (ℓ ^ (r + 1))) (kummerRootsPullback f (ℓ ^ r))
      (kummerRootsPullback_transition f ℓ r) i x).trans
      (kummerRootsCohomologyPullback_apply f (ℓ ^ r) i
        (Sheaf.H.map (kummerTransition Y ℓ r) i x)).symm)

/-- Under the Kummer inclusion, root-power transition is multiplication. -/
theorem kummerCohomologyInclusion_transition (X : Scheme.{u}) (ℓ r i : ℕ)
    (x : KummerRootsH X (ℓ ^ (r + 1)) i) :
    Sheaf.H.map (kummerInclusion X (ℓ ^ r)) i (Sheaf.H.map (kummerTransition X ℓ r) i x) =
      ℓ • Sheaf.H.map (kummerInclusion X (ℓ ^ (r + 1))) i x :=
  (Sheaf.H.map_comp_apply (kummerTransition X ℓ r) (kummerInclusion X (ℓ ^ r)) x).symm.trans
    ((congrArg (fun k : kummerRoots X (ℓ ^ (r + 1)) ⟶ kummerGm X => Sheaf.H.map k i x) (kummerTransition_inclusion X ℓ r)).trans
      ((Sheaf.H.map_comp_apply (kummerInclusion X (ℓ ^ (r + 1))) (kummerPower X ℓ) x).trans
        (kummerPower_cohomology X ℓ i (Sheaf.H.map (kummerInclusion X (ℓ ^ (r + 1))) i x))))

end Ladic
