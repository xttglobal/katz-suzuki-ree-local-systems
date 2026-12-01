/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilGeometry
import ReePrymFiniteFieldConsequence
import Mathlib.Data.Multiset.Fintype

/-! All reciprocal roots of the relative zeta numerator of the original
proper curves have slope one half. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open CategoryTheory AlgebraicGeometry Polynomial Ladic InfinityChart Module

private theorem map_rootPowerSum (S : Multiset WeilField) (j : WeilField →+* ℂ) (r : ℕ) :
    letI := Classical.decEq WeilField
    j (rootPowerSum S r) = ∑ i : S.ToType, (j (i : WeilField))^r := by
  classical
  letI := Classical.decEq WeilField
  change j ((S.map (fun a => a^r)).sum) = ((Finset.univ : Finset S.ToType).val.map (fun (i : S.ToType) => (j (i : WeilField))^r)).sum
  rw [map_multiset_sum,Multiset.map_map]
  simp only [Function.comp_apply,map_pow]
  exact congrArg Multiset.sum (Multiset.map_univ S (fun a : WeilField => (j a)^r)).symm

variable (n ℓ : ℕ) [Fact ℓ.Prime]
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
variable {k : Type} [Field k] [CharP k 3] [Fintype k] [Algebra (FieldOf n) k]
open Ree.RationalEquationField

theorem prymFrobeniusPolynomial_all_roots (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (weil : WeilRationalCurveTheorem) (pullback : JacobianPullbackFactor)
    (arithmetic : PrymCoefficientFormula n ℓ) (m : ℕ) (card : Fintype.card k = q n^m) (t : k)
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (v : Valuation WeilField Γ) :
    let P := prymFrobeniusPolynomial n t
    P.Monic ∧ P.natDegree = 2*D n ∧
      ∀ α ∈ P.roots, α^(4*M) = (q n : WeilField)^(2*m*M) ∧ v α^2 = (v (q n : WeilField))^m := by
  classical
  letI := Classical.decEq WeilField
  let S : Multiset WeilField := prymWeilRoots n t
  let P := prymFrobeniusPolynomial n t
  have roots : P.roots = S := relativeFrobeniusPolynomial_roots _ _
  obtain ⟨_,_,cardS,moments,norms⟩ := prymWeilRoots_properties weil pullback hilbert hurwitz n t
  have monic : P.Monic := by
    change (S.map fun a => X-C a).prod.Monic
    exact monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have degree : P.natDegree = 2*D n := by
    rw [(IsAlgClosed.splits P).natDegree_eq_card_roots,roots]
    exact cardS
  refine ⟨monic,degree,?_⟩
  rw [roots]
  have hM : 0 < M := Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite
  have dpos : 0 < 4*M := by omega
  letI : NeZero (4*M) := ⟨dpos.ne'⟩
  letI : Algebra.IsAlgebraic ℚ WeilField := AlgebraicClosure.isAlgebraic ℚ
  let emb : WeilField →ₐ[ℚ] ℂ := IsAlgClosed.lift
  let j := emb.toRingHom
  have sizeS (i : S.ToType) : ‖(j (i : WeilField))^(4*M)‖ = (q n : ℝ)^(2*m*M) := by
    rw [norm_pow,show 4*M = 2*(2*M) from by omega,pow_mul,norms _ Multiset.coe_mem j,card,Nat.cast_pow,← pow_mul]
    congr 1; ring
  have count := prym_projective_point_count ℓ arithmetic m card t
  have sum : ∑ i : S.ToType, (j (i : WeilField))^(4*M) = (Fintype.card S.ToType : ℂ)*((q n : ℝ)^(2*m*M) : ℝ) := by
    rw [← map_rootPowerSum]
    have a := moments.2 (4*M-1)
    unfold relativeWeilMoment at a
    have degreeEq : 4*M-1+1=4*M := by omega
    simp only [degreeEq] at a
    change rootPowerSum S (4*M) = _ at a
    rw [a,map_sub,map_natCast,map_natCast,Multiset.card_coe,show S.card = 2*D n from cardS]
    change ((Nat.card (relativeCompactPoints k (FiniteField.Extension k 3 (4*M)) (prymPhase n t)) : ℂ) -
      Nat.card (relativeCompactPoints k (FiniteField.Extension k 3 (4*M)) ((prymPhase n t).comp (X^2)))) = _
    push_cast
    linear_combination -count
  have all := weil_eigenvalues_of_maximal_trace (fun i : S.ToType => (j (i : WeilField))^(4*M)) _ sizeS sum
  intro α hα
  let i : S.ToType := S.mkToType α ⟨0,Multiset.count_pos.mpr hα⟩
  have scalar : α^(4*M) = (q n : WeilField)^(2*m*M) := by
    apply j.injective
    simpa [i] using all i
  exact ⟨scalar,prym_valuation_slope_half v n m M hM α scalar⟩
end Ree.DefiningField.PrymModel
