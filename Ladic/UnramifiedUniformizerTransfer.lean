/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SquarefreeLocalizedUniformizer
public import Mathlib.RingTheory.Unramified.LocalRing

/-! In a prime localization of an unramified algebra over a PID,
a squarefree base element in the prime still generates the maximal ideal. -/
@[expose] public noncomputable section
namespace Ladic
variable {A B : Type*} [CommRing A] [CommRing B]
  [IsDedekindDomain A] [IsPrincipalIdealRing A] [Algebra A B] [Algebra.EssFiniteType A B]

local instance uniformizerTransferPrime_algebra (P : Ideal B) [P.IsPrime] :
    Algebra A (Localization.AtPrime P) := OreLocalization.instAlgebra
local instance uniformizerTransferPrime_smul (P : Ideal B) [P.IsPrime] :
    SMul A (Localization.AtPrime P) := Algebra.toSMul

theorem unramified_squarefree_localized_span_eq_maximal (x : A)
    (hx : Squarefree x) (hx0 : x ≠ 0) (P : Ideal B) [P.IsPrime]
    [Algebra.IsUnramifiedAt A P] (hxp : algebraMap A B x ∈ P) :
    Ideal.span {algebraMap A (Localization.AtPrime P) x} =
      IsLocalRing.maximalIdeal (Localization.AtPrime P) := by
  let p := P.under A
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime P) :=
    Localization.AtPrime.algebraOfLiesOver p P
  have hb : (Ideal.span {x}).map (algebraMap A (Localization.AtPrime p)) =
      p.map (algebraMap A (Localization.AtPrime p)) := by
    rw [Localization.AtPrime.map_eq_maximalIdeal]
    simpa only [Ideal.map_span, Set.image_singleton] using
      (squarefree_localized_span_eq_maximal x hx hx0 p hxp)
  have hm := congrArg (Ideal.map
    (algebraMap (Localization.AtPrime p) (Localization.AtPrime P))) hb
  simp only [Ideal.map_map, ← IsScalarTower.algebraMap_eq] at hm
  have hp := ((Algebra.isUnramifiedAt_iff_map_eq A p P).mp inferInstance).2
  simpa only [Ideal.map_span, Set.image_singleton] using hm.trans hp

end Ladic
