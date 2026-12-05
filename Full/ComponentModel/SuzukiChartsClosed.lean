/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.SuzukiChartsFinal
import Full.ComponentModel.SuzukiOwnReduce

/-! # The Suzuki chart input, discharged

`SuzukiChartsReduce` (explicit chart maps into every leaf model, agreeing with the generic
affine map and reducing through a deck automorphism, `ν₀` and the closed-fibre isomorphism) is a
theorem: the off-disc charts (`suzukiChartsReduce_of_own`) and the own-disc reduction
(`suzukiOwnReduce`). -/

noncomputable section
namespace Suzuki.ComponentModel.Assembly

theorem suzukiChartsReduce : SuzukiChartsReduce :=
  suzukiChartsReduce_of_own suzukiOwnReduce

end Suzuki.ComponentModel.Assembly

#print axioms Suzuki.ComponentModel.Assembly.suzukiChartsReduce
