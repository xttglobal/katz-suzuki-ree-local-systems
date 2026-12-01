/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleKummerCoefficientPullback
public import Ladic.ProetaleCohomologyPullbackNaturality

/-! Roots-of-unity cohomology pullback and its Kummer inclusion square,
in every degree. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- Ext-induced pullback on roots-of-unity cohomology in every degree. -/
def proetaleRootsOfUnityCohomologyPullback (n i : ℕ) :
    Sheaf.H.{u+1,u+1} (largeProetaleRootsOfUnity Y n) i →+
      Sheaf.H.{u+1,u+1} (largeProetaleRootsOfUnity X n) i :=
  (Sheaf.H.map.{u+1,u+1} (proetaleRootsOfUnityInverseImageMap f n) i).comp
    (proetaleCohomologyPullback f (largeProetaleRootsOfUnity Y n) i)

/-- Pullback commutes with the Kummer map in every degree. -/
theorem proetaleKummerCohomologyPullback_naturality (n i : ℕ)
    (x : Sheaf.H.{u+1,u+1} (largeProetaleRootsOfUnity Y n) i) :
    Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X n)) i
        (proetaleRootsOfUnityCohomologyPullback f n i x) =
      proetaleGmCohomologyPullback f i
        (Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower Y n)) i x) :=
  proetaleCohomologyPullback_coefficient_square f
    (kernel.ι (largeProetaleMultiplicativePower Y n))
    (kernel.ι (largeProetaleMultiplicativePower X n))
    (proetaleRootsOfUnityInverseImageMap f n) (proetaleGmInverseImageMap f)
    (proetaleRootsOfUnityInverseImageMap_inclusion f n).symm i x

end Ladic
