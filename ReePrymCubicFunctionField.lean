/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymInfinityDedekind
import Ladic.PrimeASEtale
import Mathlib.RingTheory.Etale.Field

/-! The Artin–Schreier function field is separable of degree three. Its
points above the infinite point are computed in its integral closure, for
the two equations of the Prym double cover. -/
noncomputable section
namespace Ree.DefiningField
open Ladic Polynomial Module RationalChartOverlap
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K] [CharP K 3]
local notation "Q" => RatFunc K

abbrev prymCubicField (f : K[X]) := PrimeASAlgebra 3 (algebraMap K[X] Q f)

private theorem cubicGenerator_equation (f : K[X]) :
    (primeASGenerator 3 (algebraMap K[X] Q f))^3 -
      primeASGenerator 3 (algebraMap K[X] Q f) =
    aeval (algebraMap Q (prymCubicField f) RatFunc.X) f := by
  rw [primeASGenerator_equation]
  let g := (IsScalarTower.toAlgHom K Q (prymCubicField f)).comp (IsScalarTower.toAlgHom K K[X] Q)
  have e : g = aeval (algebraMap Q (prymCubicField f) RatFunc.X) :=
    Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  exact DFunLike.congr_fun e f

/-- The integral closure of the inverse-coordinate line has exactly one
prime above its origin, with its ramification and residue degrees. -/
def uniqueASInfinity (f : K[X]) : Prop :=
  let R := inverseRing K
  letI : Algebra R (prymCubicField f) :=
    ((algebraMap Q (prymCubicField f)).comp (algebraMap R Q)).toAlgebra
  let S := integralClosure R (prymCubicField f)
  ∃ P : Ideal S, P.IsPrime ∧ P.LiesOver (infinityBaseIdeal K) ∧
    (∀ J : Ideal S, J.IsPrime → J.LiesOver (infinityBaseIdeal K) → J = P) ∧
    (infinityBaseIdeal K).ramificationIdx' P = 3 ∧ (infinityBaseIdeal K).inertiaDeg' P = 1

theorem primeToDegree_uniqueASInfinity (f : K[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    uniqueASInfinity f := by
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap K[X] Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  let F := prymCubicField f
  letI : Field F := AdjoinRoot.instField
  letI : Algebra.IsSeparable Q F := (Algebra.FormallyEtale.iff_isSeparable Q F).mp inferInstance
  exact normalized_cubic_fiber_at_infinity F f pos prime (primeASAlgebra_finrank 3 _)
    (primeASGenerator 3 _) (cubicGenerator_equation f)

theorem prym_infinite_places (n : ℕ) (t : K) :
    uniqueASInfinity (prymPhase n t) ∧ uniqueASInfinity ((prymPhase n t).comp (X^2)) := by
  have h := D_mod_three n
  constructor <;> apply primeToDegree_uniqueASInfinity <;>
    simp only [natDegree_comp, natDegree_X_pow, prymPhase_degree, Nat.dvd_iff_mod_eq_zero] <;> omega

end Ree.DefiningField
