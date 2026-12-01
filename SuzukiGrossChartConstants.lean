/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyScaling

/-! The constant-field tower of the Suzuki chart field. -/
noncomputable section
namespace Suzuki.GrossMonodromy
local notation "kbar" => GeometricConstants
local notation "MarkedBase" => InertiaPoint.Base
local notation "M" => SecondExtension kbar

abbrev constantsInMarkedBase (n : ℕ) : Algebra kbar (MarkedBase n) :=
  (tameFixedField kbar n (geometricFiniteEmbedding n)).algebra

abbrev constantsInChartField (n : ℕ) : Algebra kbar (M n) :=
  ((algebraMap (MarkedBase n) (M n)).comp (constantsInMarkedBase n).algebraMap).toAlgebra

theorem constantsInChartField_scalarTower (n : ℕ) :
    @IsScalarTower kbar (MarkedBase n) (M n) (constantsInMarkedBase n).toSMul
      (inferInstance : SMul (MarkedBase n) (M n)) (constantsInChartField n).toSMul := by
  letI : Algebra kbar (MarkedBase n) := constantsInMarkedBase n
  letI : Algebra kbar (M n) := constantsInChartField n
  letI : SMul kbar (MarkedBase n) := (constantsInMarkedBase n).toSMul
  letI : SMul kbar (M n) := (constantsInChartField n).toSMul
  exact IsScalarTower.of_algebraMap_eq' rfl

end Suzuki.GrossMonodromy
