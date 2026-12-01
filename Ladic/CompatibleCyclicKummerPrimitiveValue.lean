/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicKummerCohomology
public import Ladic.PrimitiveRootKummerComparisonData
import Ladic.PrimitiveRootKummerComparisonCompatibility

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme

theorem compatibleCyclicKummerHOneMap_primitive_value
    {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
    (b : X ⟶ Spec (.of K)) (p : ℕ) (hp : 0 < p) (hunit : IsUnit (p : K))
    (r : ℕ) (x : Sheaf.H.{u+1,u+1}
      ((constantSheaf (ProEt.topology X) Ab.{u+1}).obj
        (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r))))) 1) :
    compatibleCyclicKummerHOneMap b p hp hunit r x =
      Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) 1
        (Sheaf.H.map (primitiveRootKummerIso K p hp hunit r b).hom 1 x) := by
  change Sheaf.H.map ((compatibleCyclicRootSheafIso b p hp hunit r).hom ≫
    kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) 1 x = _
  have he := congrArg Iso.hom (primitiveRootKummerIso_eq b p hp hunit r).symm
  exact (Sheaf.H.map_comp_apply _ _ x).trans
    (congrArg (Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) 1)
      (congrArg (fun f => Sheaf.H.map f 1 x) he))

end Ladic
