/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeOverUnitEndomorphismCoordinate
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.GroupWithZero.NonZeroDivisors

/-! A monic structure-module endomorphism has a regular coefficient.
Evaluation preserves monomorphisms. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeOverUnitEndomorphismCoefficient_mem_nonZeroDivisors
    {X : Scheme.{u}} (U : X.Opens)
    (φ : SheafOfModules.unit (X.ringCatSheaf.over U) ⟶
      SheafOfModules.unit (X.ringCatSheaf.over U)) [Mono φ] :
    nativeOverUnitEndomorphismCoefficient U φ ∈ nonZeroDivisors Γ(X, U) := by
  let F := SheafOfModules.evaluation (X.ringCatSheaf.over U) (op (Over.mk (𝟙 U)))
  letI : Mono (F.map φ) := Functor.map_mono F φ
  have h_inj := (ModuleCat.mono_iff_injective (F.map φ)).mp inferInstance
  apply mem_nonZeroDivisors_iff_right.mpr
  intro r hr
  have hφ := nativeOverUnitEndomorphismCoefficient_apply U φ (Over.mk (𝟙 U)) r
  have hid : X.presheaf.map (𝟙 (op U))
      (nativeOverUnitEndomorphismCoefficient U φ) =
        nativeOverUnitEndomorphismCoefficient U φ :=
    congrArg (fun f => f (nativeOverUnitEndomorphismCoefficient U φ))
      (X.presheaf.map_id (op U))
  have hm := hφ.trans (congrArg (fun z : Γ(X, U) =>
    @Mul.mul Γ(X, U) inferInstance r z) hid)
  have hz := (φ.val.app (op (Over.mk (𝟙 U)))).hom.map_zero
  exact h_inj ((hm.trans hr).trans hz.symm)

end Ladic
