/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerPullback
public import Ladic.EllAdicFiniteCohomologyPullback
public import Ladic.ProetaleKummerPullback

/-! The chosen primitive-root comparison and the Kummer inclusion
commute with geometric pullback on sheaf cohomology in every degree. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

variable {K : Type u} [Field K] [IsSepClosed K]
  {X Y : Scheme.{u}} (f : X ⟶ Y)
  (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
  (hf : f ≫ bY = bX)
  (p : ℕ) [Fact p.Prime] (hunit : IsUnit (p : K)) (r i : ℕ)

include hf

theorem primitiveRootKummerCohomology_naturality
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op r)) i) :
    Sheaf.H.map (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom i
        (ellAdicFiniteCohomologyPullback f p r i x) =
      proetaleRootsOfUnityCohomologyPullback f (p ^ r) i
        (Sheaf.H.map (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom i x) :=
  proetaleCohomologyPullback_coefficient_square f
    (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom
    (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom
    (ellAdicFiniteInverseImageMap f p r) (proetaleRootsOfUnityInverseImageMap f (p ^ r))
    (primitiveRootKummerInverseImage_naturality f bX bY hf p hunit r) i x

theorem primitiveRootKummerInclusionCohomology_naturality
    (x : Sheaf.H.{u+1,u+1} ((ellAdicFiniteConstantSystem Y p).obj (op r)) i) :
    Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) i
      (Sheaf.H.map (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom i
        (ellAdicFiniteCohomologyPullback f p r i x)) =
      proetaleGmCohomologyPullback f i
        (Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower Y (p ^ r))) i
          (Sheaf.H.map (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom i x)) :=
  (congrArg (Sheaf.H.map (kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) i)
    (primitiveRootKummerCohomology_naturality f bX bY hf p hunit r i x)).trans
      (proetaleKummerCohomologyPullback_naturality f (p ^ r) i
        (Sheaf.H.map (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom i x))

end Ladic
