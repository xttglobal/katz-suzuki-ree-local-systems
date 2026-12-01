/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualFiniteFreeAffineUnitNormBaseDegree
import Ladic.NativeSchemeOpenChartUnitNormPresheaf

/-! Both independently coefficient-map declarations use the same Spec
algebra map and the same structural-unit functor. -/
noncomputable section
namespace Ladic
open AlgebraicGeometry CategoryTheory
universe u
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

theorem actualFiniteFreeAffineUnitBaseChange_coefficient :
    actualFiniteFreeAffineUnitBaseChange R S =
      nativeSchemeOpenChartUnitCoefficient (actualFiniteFreeAffineProjection R S) := rfl

end Ladic
