/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimitiveRootKummerComparisonData
public import Ladic.ProetaleKummerCoefficientPullback
public import Ladic.EllAdicFiniteConstantNormalization
import Ladic.ProetaleBaseChangeConstants

/-! Naturality of the specified primitive-root coefficient comparison
for geometric pullback over its constant field. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type u} [Field K] [IsSepClosed K]
  {X Y : Scheme.{u}} (f : X ⟶ Y)
  (bX : X ⟶ Spec (.of K)) (bY : Y ⟶ Spec (.of K))
  (hf : f ≫ bY = bX)
  (p : ℕ) [Fact p.Prime] (hunit : IsUnit (p : K)) (r : ℕ)

include hf

theorem primitiveRootKummerBaseChange_inclusion :
    ((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom ≫
        kernel.ι (largeProetaleMultiplicativePower Y (p ^ r))) ≫
        proetaleGmBaseChange f =
      ellAdicFiniteBaseChange f p r ≫
        ((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
          (ProEt.topology Y) (ProEt.topology X)).map
          ((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom ≫
            kernel.ι (largeProetaleMultiplicativePower X (p ^ r))) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext _ _ _
    (((proetaleBaseChange f).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology Y) (ProEt.topology X)).obj
        (largeProetaleMultiplicativeGroup X)).property
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro a
  change ULift.{u+1} (ZMod (p ^ r)) at a
  change (proetaleGmBaseChange f).hom.app U
      (((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom ≫
        kernel.ι (largeProetaleMultiplicativePower Y (p ^ r))).hom.app U
        ((toSheafify (ProEt.topology Y)
          ((Functor.const Y.ProEtᵒᵖ).obj
            (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r)))))).app U a)) =
    ((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom ≫
      kernel.ι (largeProetaleMultiplicativePower X (p ^ r))).hom.app
        ((proetaleBaseChange f).op.obj U)
        ((ellAdicFiniteBaseChange f p r).hom.app U
          ((toSheafify (ProEt.topology Y)
            ((Functor.const Y.ProEtᵒᵖ).obj
              (AddCommGrpCat.of (ULift.{u+1} (ZMod (p ^ r)))))).app U a))
  rw [primitiveRootKummerIso_constant, ellAdicFiniteBaseChange_constant,
    primitiveRootKummerIso_constant]
  exact (proetaleGmBaseChange_app f U.unop _).trans
    (congrArg (fun a => ULift.up (Additive.ofMul a))
      (proetaleBaseChange_constantUnit f bX bY hf U.unop
        (primitiveRootConstantUnit K p (Fact.out : p.Prime).pos hunit r a)))

/-- The chosen cyclic/root isomorphism commutes with the inverse-image maps.
The only geometric condition is that the morphism is over the chosen constant
field; equivariance is a conclusion. -/
theorem primitiveRootKummerInverseImage_naturality :
    (proetaleAbInverseImage f).map
        (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom ≫
        proetaleRootsOfUnityInverseImageMap f (p ^ r) =
      ellAdicFiniteInverseImageMap f p r ≫
        (primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom := by
  apply (cancel_mono (kernel.ι (largeProetaleMultiplicativePower X (p ^ r)))).1
  have h := (proetaleAbInverseImageAdjunction f).homEquiv_naturality_right_square
    (X' := (ellAdicFiniteConstantSystem Y p).obj (op r))
    ((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bY).hom ≫
      kernel.ι (largeProetaleMultiplicativePower Y (p ^ r)))
    (proetaleGmBaseChange f) (ellAdicFiniteBaseChange f p r)
    ((primitiveRootKummerIso K p (Fact.out : p.Prime).pos hunit r bX).hom ≫
      kernel.ι (largeProetaleMultiplicativePower X (p ^ r)))
    (primitiveRootKummerBaseChange_inclusion f bX bY hf p hunit r)
  simpa only [proetaleGmInverseImageMap, ellAdicFiniteInverseImageMap,
    Functor.map_comp, Category.assoc,
    proetaleRootsOfUnityInverseImageMap_inclusion] using h

end Ladic
