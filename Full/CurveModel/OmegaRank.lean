/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Kaehler.Polynomial
import Mathlib.RingTheory.Etale.Field
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.TensorProduct.Free

/-! The differentials of a finite separable extension of `k(X)` over `k` form a
line. -/
noncomputable section
namespace Full.CurveModel
open Polynomial KaehlerDifferential TensorProduct

theorem finrank_baseChange_of_formallyEtale (k A B : Type*) [CommRing k] [CommRing A]
    [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FormallyEtale A B] [Module.Free A Ω[A⁄k]] [StrongRankCondition A] [StrongRankCondition B] :
    Module.finrank B Ω[B⁄k] = Module.finrank A Ω[A⁄k] := by
  rw [← (tensorKaehlerEquivOfFormallyEtale k A B).finrank_eq, Module.finrank_baseChange]

theorem finrank_kaehler_ratFunc (k : Type*) [Field k] :
    Module.finrank (RatFunc k) Ω[RatFunc k⁄k] = 1 := by
  haveI : Algebra.FormallyEtale k[X] (RatFunc k) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors k[X])
  haveI : Module.Free k[X] Ω[k[X]⁄k] := Module.Free.of_equiv (polynomialEquiv (R := k)).symm
  rw [finrank_baseChange_of_formallyEtale k k[X] (RatFunc k),
    (polynomialEquiv (R := k)).finrank_eq, Module.finrank_self]

theorem finrank_kaehler_of_separable (k L : Type*) [Field k] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L] :
    letI : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
    Module.finrank L Ω[L⁄k] = 1 := by
  letI : Algebra k L := ((algebraMap (RatFunc k) L).comp (algebraMap k (RatFunc k))).toAlgebra
  haveI : IsScalarTower k (RatFunc k) L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.FormallyEtale (RatFunc k) L := Algebra.FormallyEtale.of_isSeparable _ _
  rw [finrank_baseChange_of_formallyEtale k (RatFunc k) L, finrank_kaehler_ratFunc]

end Full.CurveModel
