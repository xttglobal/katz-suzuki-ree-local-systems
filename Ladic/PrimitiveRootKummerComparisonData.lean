/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafExact
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.Data.ZMod.Basic
import Ladic.CompatibleCyclicRootSheafIso
import Ladic.KummerConstantRootInsertion

/-! The chosen primitive-root comparison, with its value on constant
sections. The construction of the primitive-root tower stays behind this
interface; geometric pullback proofs only need this evaluation law. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (K : Type u) [Field K] [IsSepClosed K]
  (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K)) (r : ℕ)

def primitiveRootConstantUnit (a : ULift.{u+1} (ZMod (ℓ ^ r))) : Kˣ :=
  (liftedCompatibleRootCoordinate K ℓ hℓ hunit r a).down.toMul.val

def primitiveRootKummerIso {X : Scheme.{u}} (b : X ⟶ Spec (.of K)) :
    (constantSheaf (ProEt.topology X) Ab.{u+1}).obj
      (AddCommGrpCat.of (ULift.{u+1} (ZMod (ℓ ^ r)))) ≅
        largeProetaleRootsOfUnity X (ℓ ^ r) :=
  compatibleCyclicRootSheafIso b ℓ hℓ hunit r

private theorem largeConstantRootPresheaf_inclusion
    {X : Scheme.{u}} (b : X ⟶ Spec (.of K)) (n : ℕ)
    (U : X.ProEtᵒᵖ) (a : ULift.{u+1} (Additive (rootsOfUnity n K))) :
    (kernel.ι (largeProetaleMultiplicativePower X n)).hom.app U
        ((largeProetaleConstantRootPresheafMap b n).app U a) =
      ULift.up (Additive.ofMul
        (Units.map ((ΓSpecIso (.of K)).inv ≫ (U.unop.hom ≫ b).appTop).hom.toMonoidHom
          a.down.toMul.val)) := by
  have he : (largeProetaleRootsOfUnityLiftIso X n).hom ≫
      kernel.ι (largeProetaleMultiplicativePower X n) =
      (proetaleAbLift X).map (proetaleRootsOfUnityInclusion X n) :=
    (congrArg (fun k => k ≫ kernel.ι (largeProetaleMultiplicativePower X n))
      (PreservesKernel.iso_hom (proetaleAbLift X) (proetaleMultiplicativePower X n))).trans
        (kernelComparison_comp_ι (proetaleMultiplicativePower X n) (proetaleAbLift X))
  let z := (proetaleConstantRootPresheafMap b n).app U a.down
  have hv := congrArg (fun k => k.hom.app U (ULift.up z)) he
  calc
    _ = ULift.up ((proetaleRootsOfUnityInclusion X n).hom.app U z) := hv
    _ = _ := by
      apply ULift.ext
      apply (Additive.toMul (α := Γ(U.unop.left, ⊤)ˣ)).injective
      exact constantRootPresheafMap_inclusion_app
        (proetaleStructureRing X) K (proetaleStructureConstantMap b) n U a.down

private theorem primitiveRootKummerIso_constant_proof
    {X : Scheme.{u}} (b : X ⟶ Spec (.of K)) (U : X.ProEtᵒᵖ)
    (a : ULift.{u+1} (ZMod (ℓ ^ r))) :
    ((primitiveRootKummerIso K ℓ hℓ hunit r b).hom ≫
        kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))).hom.app U
      ((toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (ℓ ^ r)))))).app U a) =
      ULift.up (Additive.ofMul
        (Units.map ((ΓSpecIso (.of K)).inv ≫ (U.unop.hom ≫ b).appTop).hom.toMonoidHom
          (primitiveRootConstantUnit K ℓ hℓ hunit r a))) := by
  let e : AddCommGrpCat.of (ULift.{u+1} (ZMod (ℓ ^ r))) ≅
      AddCommGrpCat.of (ULift.{u+1} (Additive (rootsOfUnity (ℓ ^ r) K))) :=
    (liftedCompatibleRootCoordinate K ℓ hℓ hunit r).toAddCommGrpIso
  have hu : toSheafify (ProEt.topology X) _ ≫
      (primitiveRootKummerIso K ℓ hℓ hunit r b).hom.hom =
      (Functor.const X.ProEtᵒᵖ).map e.hom ≫
        largeProetaleConstantRootPresheafMap b (ℓ ^ r) := by
    change toSheafify _ _ ≫ sheafifyMap _ ((Functor.const X.ProEtᵒᵖ).map e.hom) ≫
      (largeProetaleConstantRootSheafIso b (ℓ ^ r) (pow_pos hℓ r)
        (by simpa only [Nat.cast_pow] using hunit.pow r)).hom.hom = _
    rw [← Category.assoc, ← toSheafify_naturality, Category.assoc,
      largeProetaleConstantRootSheafIso_unit]
  exact (congrArg
    (fun k => (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))).hom.app U
      (k.app U a)) hu).trans
        (largeConstantRootPresheaf_inclusion K b (ℓ ^ r) U
          (liftedCompatibleRootCoordinate K ℓ hℓ hunit r a))

theorem primitiveRootKummerIso_constant
    {X : Scheme.{u}} (b : X ⟶ Spec (.of K)) (U : X.ProEtᵒᵖ)
    (a : ULift.{u+1} (ZMod (ℓ ^ r))) :
    ((primitiveRootKummerIso K ℓ hℓ hunit r b).hom ≫
        kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))).hom.app U
      ((toSheafify (ProEt.topology X)
        ((Functor.const X.ProEtᵒᵖ).obj
          (AddCommGrpCat.of (ULift.{u+1} (ZMod (ℓ ^ r)))))).app U a) =
      ULift.up (Additive.ofMul
        (Units.map ((ΓSpecIso (.of K)).inv ≫ (U.unop.hom ≫ b).appTop).hom.toMonoidHom
          (primitiveRootConstantUnit K ℓ hℓ hunit r a))) :=
  primitiveRootKummerIso_constant_proof K ℓ hℓ hunit r b U a

end Ladic
