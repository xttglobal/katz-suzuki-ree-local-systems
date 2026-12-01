/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientLift
public import Ladic.CoefficientCharacter
@[expose] public section
open CategoryTheory AlgebraicGeometry
universe u
namespace Ladic.SplitInvariant
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X : Scheme.{u}} {K : Type u} [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
@[simp] theorem coefficientScalar_zero
    (M : SheafOfModules.{u} (coefficientRing X K)) : coefficientScalar M (0 : K) = 0 := by
  ext V s
  change (ContinuousMap.const V.unop.left (0 : K)) • s = 0
  simp

@[simp] theorem coefficientScalar_add
    (M : SheafOfModules.{u} (coefficientRing X K)) (c d : K) :
    coefficientScalar M (c + d) = coefficientScalar M c + coefficientScalar M d := by
  ext V s
  change (ContinuousMap.const V.unop.left (c + d)) • s =
    (ContinuousMap.const V.unop.left c) • s + (ContinuousMap.const V.unop.left d) • s
  change ((ContinuousMap.const V.unop.left c) + (ContinuousMap.const V.unop.left d)) • s = _
  exact add_smul (ContinuousMap.const V.unop.left c) (ContinuousMap.const V.unop.left d) s

@[simp] theorem coefficientScalar_natCast
    (M : SheafOfModules.{u} (coefficientRing X K)) (n : ℕ) :
    coefficientScalar M (n : K) = n • 𝟙 M := by
  induction n with
  | zero => simp
  | succ n hn => simp [Nat.cast_add, coefficientScalar_add, hn, add_nsmul]

instance coefficientModuleLiftFunctor_additive : (coefficientModuleLiftFunctor X K).Additive where
  map_add := by intros; ext V s; rfl

end Ladic.SplitInvariant
