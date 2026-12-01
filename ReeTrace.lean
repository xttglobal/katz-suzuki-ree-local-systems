/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.PhaseDerivative
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.NumberTheory.GaussSum
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Analysis.Complex.Basic

/-! The Fourier identity on the defining field, using the repository's original Katz polynomial. -/
namespace Ree.DefiningField
open Finset
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
variable (n : ℕ) (hq : Fintype.card K = q n)

noncomputable def chi (K : Type*) [Field K] [Fintype K] [DecidableEq K] : MulChar K ℂ :=
  (quadraticChar K).ringHomComp (Int.castRingHom ℂ)

variable (ψ : AddChar K ℂ)

private theorem orthog (hp : ψ.IsPrimitive) (a : K) :
    ∑ x : K, ψ (a*x) = if a = 0 then (Fintype.card K : ℂ) else 0 := by
  classical
  by_cases ha : a = 0
  · simp [ha]
  · rw [if_neg ha]
    exact AddChar.sum_eq_zero_iff_ne_zero.mpr (hp ha : ψ.mulShift a ≠ 1)

private theorem gauss_quad (hp : ψ.IsPrimitive) {x : K} (hx : x ≠ 0) :
    ∑ y : K, ψ (x*y^2) = chi K x * gaussSum (chi K) ψ := by
  classical
  have hc : ringChar K ≠ 2 := by rw [ringChar.eq K 3]; decide
  let θ := ψ.mulShift x
  have hθ : (∑ z, θ z) = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr (hp hx)
  have mult (z : K) : ((univ.filter (fun y : K => y^2=z)).card : ℂ) = chi K z + 1 := by
    have H := quadraticChar_card_sqrts hc z
    change _ = ((quadraticChar K z : ℤ) : ℂ) + 1
    simp only [Set.toFinset_setOf] at H
    exact_mod_cast H
  have shift := gaussSum_mulShift_eq (chi K) ψ (Units.mk0 x hx)
  have hi : (chi K).IsQuadratic := (quadraticChar_isQuadratic K).comp _
  rw [hi.inv] at shift
  calc
    _ = ∑ z : K, ∑ y ∈ univ.filter (fun y : K => y^2=z), θ (y^2) := by
      symm
      exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
    _ = ∑ z : K, (chi K z + 1)*θ z := by
      apply sum_congr rfl
      intro z _
      rw [← mult, ← nsmul_eq_mul, ← sum_const]
      apply sum_congr rfl
      intro y hy
      rw [(mem_filter.mp hy).2]
    _ = gaussSum (chi K) θ := by simp [add_mul,sum_add_distrib,hθ,gaussSum]
    _ = _ := shift

include hq in
private theorem pow_q (x : K) : x ^ q n = x := by rw [← hq, FiniteField.pow_card]

include hq in
private theorem phase_reduced {x : K} (hx : x ≠ 0) :
    (katzPoly (k:=K) n).eval x = -x^(h n) - x^(e n) := by
  have H : x ^ (q n - 1) = 1 := by rw [← hq]; exact FiniteField.pow_card_sub_one_eq_one _ hx
  simp only [katzPoly,phasePoly,Polynomial.eval_comp,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_sub,← pow_mul]
  change x^(e n*a n)-x^(m n)-x^(l n)-x^(e n) = _
  rw [← D_eq_e_mul_a, D_sub_one,m_sub_one,l_eq_h_add,
    Nat.mul_comm (q n) (q n-1),Nat.mul_comm (3*h n-1) (q n-1)]
  simp only [pow_add,pow_mul,H,one_pow,one_mul,mul_one,pow_one]
  ring

include hq in
private theorem dual_exp {x : K} (hx : x ≠ 0) :
    (x^e n)^h n = (x^h n)^2 / x := by
  have he : x^e n * x^(3*h n) = x^2 := by
    rw [← pow_add,e_add,pow_succ,pow_q n hq,pow_two]
  have hh := congrArg (fun z : K => z^h n) he
  rw [mul_pow,← pow_mul (x) (3*h n),show 3*h n*h n=q n by rw [q_eq]; ring,
    pow_q n hq,← pow_mul (x) 2, Nat.mul_comm 2, pow_mul] at hh
  exact (eq_div_iff hx).mpr hh

variable (hinv : ∀ u : K, ψ (u^h n) = ψ u)

include hinv hq in
private theorem complete_square (t : K) {x : K} (hx : x ≠ 0) (y : K) :
    ψ (x*(y^2+y^(3*h n)+t-1)) =
      ψ ((katzPoly (k:=K) n).eval x+t*x) * ψ (x*(y-x^h n/x)^2) := by
  have hf : ψ (x*y^(3*h n)) = ψ (x^h n*y) := by
    rw [← hinv (x*y^(3*h n)), mul_pow,← pow_mul y,
      show 3*h n*h n=q n by rw [q_eq]; ring, pow_q n hq]
  have he : ψ (x^e n) = ψ ((x^h n)^2/x) := by rw [← hinv (x^e n), dual_exp n hq hx]
  rw [phase_reduced n hq hx]
  have eq : x*(y^2+y^(3*h n)+t-1) = (x*y^(3*h n))+(x*y^2+(t-1)*x) := by ring
  rw [eq, ψ.map_add_eq_mul,hf]
  simp only [sub_eq_add_neg,ψ.map_add_eq_mul,ψ.map_neg_eq_inv,hinv,he]
  simp only [← ψ.map_neg_eq_inv, ← ψ.map_add_eq_mul]
  congr 1
  field_simp
  linear_combination (norm := ring) (x*y*x^(h n))*(three_eq_zero (k:=K))

noncomputable def katzSum (t : K) : ℂ :=
  ∑ x : K, chi K x * ψ ((katzPoly (k:=K) n).eval x+t*x)

include hq hinv in
/-- Cross-multiplied pointwise identity, including the zero Fourier parameter. -/
theorem defining_trace_identity (hp : ψ.IsPrimitive) (t : K) :
    gaussSum (chi K) ψ * katzSum n ψ t =
    (q n : ℂ) * (((univ.filter fun y : K => y^2+y^(3*h n)=1-t).card : ℂ)-1) := by
  classical
  let B (x y : K) := ψ (x*(y^2+y^(3*h n)+t-1))
  have row (x : K) : (∑ y, B x y) =
      (if x=0 then (q n : ℂ) else 0) +
        gaussSum (chi K) ψ * (chi K x * ψ ((katzPoly (k:=K) n).eval x+t*x)) := by
    by_cases hx : x=0
    · simp [B,hx,hq,chi,MulChar.map_zero]
    · simp only [if_neg hx,zero_add,B,complete_square n hq ψ hinv t hx,← mul_sum]
      have hs : (∑ y : K, ψ (x*(y-x^h n/x)^2)) = ∑ y : K, ψ (x*y^2) :=
        Fintype.sum_equiv (Equiv.subRight _) _ _ (fun _ => rfl)
      rw [hs,gauss_quad ψ hp hx]
      ring
  have col (y : K) : (∑ x, B x y) =
      if y^2+y^(3*h n)=1-t then (q n : ℂ) else 0 := by
    dsimp [B]
    simp_rw [mul_comm _ (y^2+_+_-1)]
    rw [orthog ψ hp, hq]
    congr 1
    exact propext ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  have he := Finset.sum_comm (f:=B) (s:=univ) (t:=univ)
  simp_rw [row,col] at he
  rw [sum_add_distrib,←mul_sum] at he
  simp only [Finset.sum_ite_eq',mem_univ,if_true] at he
  rw [←sum_filter] at he
  simp only [sum_const,nsmul_eq_mul] at he
  unfold katzSum
  linear_combination he

section Normalization
open Polynomial
variable [Algebra (ZMod 3) K] [FiniteDimensional (ZMod 3) K]

private noncomputable abbrev tr := Algebra.trace (ZMod 3) K
private noncomputable def level (i : ZMod 3) := univ.filter fun x : K => tr x = i
private noncomputable def tracePolynomial (j : ℕ) : Polynomial K :=
  (∑ i ∈ range (j+1), X^(3^i)) - 1

private theorem poly_data (j : ℕ) :
    (tracePolynomial (K:=K) j).Monic ∧
    (tracePolynomial (K:=K) j).natDegree = 3^j := by
  induction j with
  | zero => simpa [tracePolynomial] using
      (show (X-1 : Polynomial K).Monic ∧ (X-1 : Polynomial K).natDegree = 1 from
        ⟨by simpa using (monic_X_sub_C (1:K)), by simpa using (natDegree_X_sub_C (1:K))⟩)
  | succ j ih =>
    have he : tracePolynomial (K:=K) (j+1) = tracePolynomial j + X^(3^(j+1)) := by
      simp only [tracePolynomial,sum_range_succ]; ring
    rw [he]
    have lt : (tracePolynomial (K:=K) j).natDegree < (X^(3^(j+1)) : Polynomial K).natDegree := by
      rw [ih.2,natDegree_X_pow]; exact Nat.pow_lt_pow_right (by decide) (by omega)
    exact ⟨(monic_X_pow _).add_of_right (degree_lt_degree (by simpa using lt)),
      (natDegree_add_eq_right_of_natDegree_lt lt).trans (natDegree_X_pow _)⟩

include hq in
private theorem level_card (i : ZMod 3) :
    (level (K:=K) i).card = 3^(2*n) := by
  classical
  have same (j : ZMod 3) : (level (K:=K) i).card = (level (K:=K) j).card := by
    obtain ⟨a,ha⟩ := Algebra.trace_surjective (ZMod 3) K (j-i)
    apply Finset.card_bijective (Equiv.addRight a) (Equiv.addRight a).bijective
    intro x
    simp only [level,mem_filter,mem_univ,true_and]
    change tr x=i ↔ tr (x+a)=j
    rw [map_add,ha]; constructor <;> intro H <;> linear_combination H
  have H := (card_eq_sum_card_fiberwise (s:=(univ : Finset K)) (t:=univ)
    (f:=tr) (fun _ _ => mem_univ _))
  change _ = ∑ j : ZMod 3, (level (K:=K) j).card at H
  simp_rw [← same] at H
  simp [hq,q,pow_succ] at H
  omega

include hq in
theorem trace_one_product : ∏ x ∈ level (K:=K) 1, x = 1 := by
  classical
  have hd : Module.finrank (ZMod 3) K = 2*n+1 := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 3)
    simpa [hq,q] using (Module.card_eq_pow_finrank (K:=ZMod 3) (V:=K)).symm
  let P := tracePolynomial (K:=K) (2*n)
  obtain ⟨hm,hdeg⟩ := poly_data (K:=K) (2*n)
  have hh := level_card n hq (1 : ZMod 3)
  have hr : P.roots = (level (K:=K) 1).val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ (by rw [hh]; exact hdeg.le) hm.ne_zero
    intro x hx
    have he := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 3) K x
    rw [(mem_filter.mp hx).2,map_one,hd,Nat.card_eq_fintype_card,ZMod.card] at he
    simpa [P,tracePolynomial,eval_finsetSum,he.symm] using sub_self (1:K)
  have split : P.Splits := splits_iff_card_roots.mpr (by rw [hr]; exact hh.trans hdeg.symm)
  have H := split.coeff_zero_eq_prod_roots_of_monic hm
  rw [hr] at H
  have c : P.coeff 0 = -1 := by
    simp [P,tracePolynomial,finsetSum_coeff,coeff_X_pow,Ne.symm (pow_ne_zero _ (by decide : (3:ℕ) ≠ 0))]
  rw [c,hdeg,(Odd.pow (by decide : Odd 3)).neg_one_pow] at H
  simpa using H.symm

private theorem sign_sum (S : Finset K) (hn : ∀ x ∈ S, x ≠ 0) (hprod : ∏ x ∈ S, x = 1) :
    (∑ x ∈ S, quadraticChar K x) % 4 = (S.card : ℤ) % 4 := by
  classical
  let B := S.filter fun x => quadraticChar K x = -1
  have hw (x) (hx : x ∈ S) : quadraticChar K x = if quadraticChar K x = -1 then -1 else 1 := by
    rcases quadraticChar_dichotomy (hn x hx) with H|H <;> simp [H]
  have prod : (-1:ℤ)^B.card = 1 := by
    have H := congrArg (quadraticChar K) hprod
    rw [map_prod,map_one] at H
    rw [Finset.prod_congr rfl hw,←Finset.prod_filter] at H
    simpa [B] using H
  have sum : (∑ x ∈ S, quadraticChar K x) = (S.card : ℤ)-2*B.card := by
    calc
      _ = ∑ x ∈ S, (1 - (if quadraticChar K x = -1 then (2:ℤ) else 0)) := by
        apply sum_congr rfl; intro x hx; rw [hw x hx]; split <;> norm_num
      _ = _ := by rw [sum_sub_distrib,← sum_filter]; simp [B,mul_comm]
  have even : Even B.card := by
    rcases Nat.even_or_odd B.card with h|h
    · exact h
    · rw [h.neg_one_pow] at prod; norm_num at prod
  obtain ⟨v,hv⟩ := even
  rw [sum,hv]; push_cast; omega

noncomputable def lifted (φ : AddChar (ZMod 3) ℂ) : AddChar K ℂ :=
  φ.compAddMonoidHom tr.toAddMonoidHom

private theorem lifted_primitive (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) :
    (lifted (K:=K) φ).IsPrimitive := by
  apply AddChar.IsPrimitive.of_ne_one
  intro H
  apply hp
  ext i
  obtain ⟨x,hx⟩ := Algebra.trace_surjective (ZMod 3) K i
  simpa [lifted,hx] using congrArg (fun c : AddChar K ℂ => c x) H

private theorem lifted_power (φ : AddChar (ZMod 3) ℂ) (x : K) :
    lifted φ (x^(h n)) = lifted φ x := by
  apply congrArg φ
  have H := Algebra.trace_eq_of_algEquiv ((FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 3) K)^n) x
  simpa [AlgEquiv.coe_pow,FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,h] using H

def beta (φ : AddChar (ZMod 3) ℂ) := φ 1 - φ (-1)

theorem beta_sq (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) : beta φ ^ 2 = -3 := by
  have s := AddChar.sum_eq_zero_iff_ne_zero.mpr hp
  change (∑ i : Fin 3, φ i) = 0 at s
  rw [Fin.sum_univ_three] at s
  have sum : 1 + φ 1 + φ (-1) = 0 := by
    change φ 0 + φ 1 + φ (-1) = 0 at s
    simpa using s
  have prod : φ 1 * φ (-1) = 1 := by rw [← φ.map_add_eq_mul]; simp
  unfold beta
  linear_combination (φ 1 + φ (-1) - 1)*sum - 4*prod

include hq in
theorem gauss_normalization (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) :
    gaussSum (chi K) (lifted φ) = beta φ ^ (2*n+1) := by
  classical
  have hmod : q n % 4 = 3 := by
    simpa [q,pow_succ,pow_mul,Nat.ModEq] using (((by decide : 9 ≡ 1 [MOD 4]).pow n).mul_right 3)
  have neg := quadraticChar_neg_one_iff_not_isSquare.mpr
    (by simpa [FiniteField.isSquare_neg_one_iff,hq,hmod] : ¬IsSquare (-1:K))
  let A (i : ZMod 3) := ∑ x ∈ level (K:=K) i, quadraticChar K x
  have opp (i : ZMod 3) : A (-i) = - A i := by
    have eq : A (-i) = ∑ x ∈ level (K:=K) i, quadraticChar K (-x) := by
      apply Finset.sum_bij' (fun x _ => -x) (fun x _ => -x) <;> simp_all [level]
    rw [eq,←sum_neg_distrib]
    apply sum_congr rfl; intro x _; rw [← neg_one_mul x,map_mul,neg]; simp
  have a0 : A 0 = 0 := by have := opp 0; simp only [neg_zero] at this; omega
  have factor : gaussSum (chi K) (lifted φ) = (A 1 : ℂ)*beta φ := by
    unfold gaussSum
    calc
      _ = ∑ i : ZMod 3, ∑ x ∈ level (K:=K) i, chi K x * lifted φ x := by
        symm; exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _
      _ = ∑ i : ZMod 3, (A i : ℂ) * φ i := by
        apply sum_congr rfl; intro i _; dsimp only [A]; push_cast; rw [sum_mul]
        apply sum_congr rfl; intro x hx; change _ * φ (tr x) = _
        rw [(mem_filter.mp hx).2]; rfl
      _ = _ := by
        change (∑ i : Fin 3, (A i : ℂ) * φ i) = _
        rw [Fin.sum_univ_three]; change (A 0 : ℂ)*φ 0 + (A 1 : ℂ)*φ 1 + (A (-1) : ℂ)*φ (-1) = _
        rw [a0,opp]; push_cast; unfold beta; ring
  have g2 := gaussSum_sq (χ:=chi K)
    ((MulChar.ringHomComp_ne_one_iff (Int.cast_injective (α:=ℂ))).mpr
      (quadraticChar_ne_one (by rw [ringChar.eq K 3]; decide)))
    ((quadraticChar_isQuadratic K).comp _) (lifted_primitive φ hp)
  have cneg : chi K (-1) = -1 := by change ((quadraticChar K (-1) : ℤ) : ℂ) = _; rw [neg]; norm_num
  rw [factor,mul_pow,beta_sq φ hp,cneg,hq,q_eq] at g2
  push_cast at g2
  have sq : (A 1)^2 = (h n : ℤ)^2 := by
    exact_mod_cast (show (A 1 : ℂ)^2=(h n : ℂ)^2 by linear_combination (-1/3:ℂ)*g2)
  have parity := sign_sum (level (K:=K) 1) (by
    intro x hx eq; subst x; simpa [level] using hx) (trace_one_product n hq)
  change A 1 % 4 = _ at parity
  rw [level_card n hq] at parity
  have hr : ((3^(2*n) : ℕ) : ℤ) % 4 = 1 := by
    push_cast; rw [pow_mul]; simpa [Int.ModEq] using (by decide : (9:ℤ) ≡ 1 [ZMOD 4]).pow n
  rw [hr] at parity
  have hs : ((-3:ℤ)^n)%4=1 := by simpa [Int.ModEq] using (by decide : (-3:ℤ) ≡ 1 [ZMOD 4]).pow n
  have sign : A 1 = (-3:ℤ)^n := by
    have eq : (A 1)^2 = ((-3:ℤ)^n)^2 := by rw [sq,h]; push_cast; rw [← pow_mul,← pow_mul, Nat.mul_comm n 2,pow_mul,pow_mul]; norm_num
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with H|H
    · exact H
    · rw [H,Int.neg_emod] at parity; omega
  rw [factor,sign,pow_succ,pow_mul,beta_sq φ hp]; push_cast; rfl

/-- Katz's normalization on every point of the defining field. -/
noncomputable def normalizedTrace (φ : AddChar (ZMod 3) ℂ) (t : K) : ℂ :=
  -katzSum n (lifted φ) t / (beta φ)^(2*n+1)

include hq in
theorem katz_ree_trace (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (t : K) :
    normalizedTrace n φ t = ((univ.filter fun y : K => y^2+y^(3*h n)=1-t).card : ℂ)-1 := by
  have H := defining_trace_identity n hq (lifted φ) (lifted_power n φ) (lifted_primitive φ hp) t
  rw [gauss_normalization n hq φ hp] at H
  have b := beta_sq φ hp
  have bn : beta φ ≠ 0 := by intro h; rw [h] at b; norm_num at b
  apply (div_eq_iff (pow_ne_zero _ bn)).mpr
  apply mul_left_cancel₀ (pow_ne_zero (2*n+1) bn)
  have s : ((beta φ)^(2*n+1))^2 = -(q n : ℂ) := by
    rw [←pow_mul,Nat.mul_comm _ 2,pow_mul,b]; simp [q,Odd.neg_pow (show Odd (2*n+1) from ⟨n,rfl⟩)]
  linear_combination -H - (((univ.filter fun y : K => y^2+y^(3*h n)=1-t).card : ℂ)-1)*s

end Normalization

end Ree.DefiningField
