/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiberFunctorMonodromyTopology
public import Ree.ActualFreeTorsorGenericPoint

/-! The free Ree finite-etale torsor has a continuous surjective monodromy
quotient for the component topology of its geometric fiber functor. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory Ladic
open scoped Ladic

abbrev reeFreeFundamentalGroupTopology (n : ℕ) :
    TopologicalSpace (reeFreeGeometricFundamentalGroup n) :=
  fiberFunctorAutomorphismTopology
    (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeFreeGenericPoint n)))

scoped instance (n : ℕ) : TopologicalSpace (reeFreeGeometricFundamentalGroup n) :=
  reeFreeFundamentalGroupTopology n

open scoped Ree.RationalEquationField

theorem reeFreeFundamentalGroup_isTopologicalGroup (n : ℕ) :
    IsTopologicalGroup (reeFreeGeometricFundamentalGroup n) :=
  inferInstanceAs (IsTopologicalGroup
    (Aut (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeFreeGenericPoint n)))))

theorem reeFreeGeometricMonodromy_continuous (n : ℕ)
    [TopologicalSpace (ReeMatrixGroup n)] :
    Continuous (reeFreeGeometricMonodromy n) :=
  torsorFiberMonodromy_continuous
    (finiteEtaleGeometricFiber (reeFreeFiberBasePoint n (reeFreeGenericPoint n)))
    (reeFreeFiniteEtaleObject n) (reeFreeFiniteEtaleDeckAction n)
    (reeFreeFiberPoint n (reeFreeGenericPoint n))
    (reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n))

end Ree.RationalEquationField
