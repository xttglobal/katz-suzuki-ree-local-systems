/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProperModel
import ReePrymRamificationDifferentLaw
import Ladic.NativeDerivedCanonicalScalars
import Ladic.OpenAffineChartConstants

/-! Geometric genus is defined as the dimension of the right-derived H¹
of the structural sheaf over the constant field. The one-branch form of
Riemann–Hurwitz below uses the trace-dual different. See Stacks, Section
53.12, and Stichtenoth, Theorem 3.4.13. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic IsDedekindDomain Module CategoryTheory AlgebraicGeometry Polynomial
open RationalChartOverlap InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

abbrev structureHOne (X : Scheme.{0}) :=
  (((nativeModuleSectionsFunctor X X.ringCatSheaf ⊤).rightDerived 1).obj
    (SheafOfModules.unit X.ringCatSheaf))

def curveGenus {k : Type} [Field k] {X : Scheme} (p : X ⟶ Spec (.of k)) : ℕ := by
  letI := nativeDerivedCohomologyScalarModule X (schemeGlobalConstants p)
    (SheafOfModules.unit X.ringCatSheaf) 1
  exact finrank k (structureHOne X)

section Rational
variable (k L : Type) [Field k] [CharP k 3] [PerfectField k] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L]
local notation "R" => inverseRing k
local notation "Q" => RatFunc k
local instance (priority := 2500) : Algebra R L := ((algebraMap Q L).comp (algebraMap R Q)).toAlgebra
local instance (priority := 2500) : SMul R Q := Algebra.toSMul
local instance (priority := 2500) : SMul R L := Algebra.toSMul
local instance (priority := 2500) : Module R Q := Algebra.toModule
local instance (priority := 2500) : Module R L := Algebra.toModule
local instance : IsScalarTower R Q L := IsScalarTower.of_algebraMap_eq' rfl
local notation "S" => integralClosure R L
local instance (priority := 2500) : Algebra R S := inferInstanceAs (Algebra R (integralClosure R L))
local instance (priority := 2500) : SMul R S := Algebra.toSMul
local instance (priority := 2500) : Module R S := Algebra.toModule
local instance (priority := 2500) : Algebra S L := (integralClosure R L).toAlgebra
local instance (priority := 2500) : SMul S L := Algebra.toSMul
local instance (priority := 2500) : Module S L := Algebra.toModule
local instance : IsScalarTower R S L := IsScalarTower.of_algebraMap_eq' rfl
local instance : Module.IsTorsionFree R S := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro a b h
  exact IsFractionRing.injective R Q ((algebraMap Q L).injective (congrArg Subtype.val h))
local instance : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R Q L S

/-- The hypotheses identify all places that contribute to the different
divisor: étaleness on the affine line, and a single rational place
over its complement. The latter also forces the full constant field
to be k. -/
def OneBranchHurwitzFor : Prop :=
  Algebra.Etale k[X] (integralClosure k[X] L) →
  ∀ w : HeightOneSpectrum S, w.asIdeal.LiesOver (infinityBaseIdeal k) →
    (∀ J : Ideal S, J.IsPrime → J.LiesOver (infinityBaseIdeal k) → J = w.asIdeal) →
    (infinityBaseIdeal k).inertiaDeg' w.asIdeal = 1 →
    2*curveGenus (cover k L ≫ RationalBase.structureMap) + 2*finrank Q L =
      2 + multiplicity w.asIdeal (differentIdeal R S)
end Rational

def OneBranchRiemannHurwitz : Prop :=
  ∀ (k L : Type) [Field k] [CharP k 3] [PerfectField k] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    [Algebra k[X] L] [IsScalarTower k[X] (RatFunc k) L],
    OneBranchHurwitzFor k L

end Ree.DefiningField.PrymModel
