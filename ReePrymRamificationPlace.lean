/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRamification
import ReePrymRamificationHurwitz
import ReePrymGaloisCover
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-! The local orders are calculated in the normalized function field.
Every automorphism over the rational line is one of the three
Artin–Schreier translations. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory IsDedekindDomain Polynomial Ladic RationalChartOverlap Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
variable {k : Type} [Field k] [CharP k 3]
local notation "Q" => RatFunc k
local notation "R" => inverseRing k
variable (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬ 3 ∣ f.natDegree)
local notation "F" => prymCubicField f
local notation "φ" => algebraMap k[X] Q f
variable [irr : Fact (Irreducible (primeASPolynomial 3 (algebraMap k[X] (RatFunc k) f)))]
local instance : Field F := AdjoinRoot.instField
local instance : Algebra.IsSeparable Q F := (Algebra.FormallyEtale.iff_isSeparable Q F).mp inferInstance
local instance (priority := 2500) : Algebra R F := ((algebraMap Q F).comp (algebraMap R Q)).toAlgebra
local instance (priority := 2500) : SMul R Q := Algebra.toSMul
local instance (priority := 2500) : SMul R F := Algebra.toSMul
local instance (priority := 2500) : Module R Q := Algebra.toModule
local instance (priority := 2500) : Module R F := Algebra.toModule
local instance : IsScalarTower R Q F := IsScalarTower.of_algebraMap_eq' rfl
local notation "S" => integralClosure R F
local instance (priority := 2500) : Algebra R S := inferInstanceAs (Algebra R (integralClosure R F))
local instance (priority := 2500) : SMul R S := Algebra.toSMul
local instance (priority := 2500) : Module R S := Algebra.toModule
local instance (priority := 2500) : Algebra S F := (integralClosure R F).toAlgebra
local instance (priority := 2500) : SMul S F := Algebra.toSMul
local instance (priority := 2500) : Module S F := Algebra.toModule
local instance : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq' rfl
local instance : Module.IsTorsionFree R S := by
  apply Module.isTorsionFree_iff_algebraMap_injective.mpr
  intro a b h
  exact IsFractionRing.injective R Q ((algebraMap Q F).injective (congrArg Subtype.val h))
local instance : IsDedekindDomain S := IsIntegralClosure.isDedekindDomain R Q F S
local instance : Module.Finite R S := IsIntegralClosure.finite R Q F S
local instance : IsFractionRing S F := IsIntegralClosure.isFractionRing_of_finite_extension R Q F S
local notation "x₀" => algebraMap Q F RatFunc.X
local notation "y₀" => primeASGenerator 3 φ

theorem cubicDeckAction_bijective : Function.Bijective (primeASDeckAction 3 φ) := by
  apply (primeASDeckAction_injective 3 φ).bijective_of_nat_card_le
  have bound := Nat.card_le_card_of_injective (fun g : F ≃ₐ[Q] F => g.toAlgHom) AlgEquiv.coe_toAlgHom_injective
  exact (bound.trans (card_algHom_le_finrank Q F F)).trans_eq (by
    rw [primeASAlgebra_finrank]
    change 3 = Nat.card (ZMod 3)
    simp)

private theorem cubic_equation : y₀^3-y₀ = aeval x₀ f := by
  rw [primeASGenerator_equation]
  let g := (IsScalarTower.toAlgHom k Q F).comp (IsScalarTower.toAlgHom k k[X] Q)
  have h : g = aeval x₀ := Polynomial.algHom_ext (by rw [aeval_X]; rfl)
  exact DFunLike.congr_fun h f

include pos prime in
theorem cubicInfinityPlace_exists :
    ∃ w : HeightOneSpectrum S, w.asIdeal.LiesOver (infinityBaseIdeal k) ∧
      (∀ J : Ideal S, J.IsPrime → J.LiesOver (infinityBaseIdeal k) → J = w.asIdeal) ∧
      (infinityBaseIdeal k).ramificationIdx' w.asIdeal = 3 ∧ (infinityBaseIdeal k).inertiaDeg' w.asIdeal = 1 := by
  obtain ⟨P,hp,lies,unique,ram,res⟩ := primeToDegree_uniqueASInfinity f pos prime
  letI := hp
  letI : P.LiesOver (infinityBasePlace k).asIdeal := lies
  let w : HeightOneSpectrum S := ⟨P,hp,Ideal.ne_bot_of_liesOver_of_ne_bot (infinityBasePlace k).ne_bot P⟩
  exact ⟨w,lies,unique,ram,res⟩

theorem infinityValuation_abscissa (w : HeightOneSpectrum S) (lies : w.asIdeal.LiesOver (infinityBaseIdeal k))
    (ram : (infinityBaseIdeal k).ramificationIdx' w.asIdeal = 3) :
    w.valuation F x₀ = WithZero.exp (3:ℤ) := by
  let b := infinityBasePlace k
  haveI : w.asIdeal.LiesOver b.asIdeal := lies
  have eq := HeightOneSpectrum.valuation_liesOver F b w (RatFunc.X : Q)
  rw [infinityBasePlace_abscissa] at eq
  rw [← eq, ← WithZero.exp_nsmul,show b.asIdeal.ramificationIdx' w.asIdeal = 3 from ram]
  rfl

theorem infinityValuation_constants (w : HeightOneSpectrum S) (lies : w.asIdeal.LiesOver (infinityBaseIdeal k)) :
    (w.valuation F).IsTrivialOn k := by
  let b := infinityBasePlace k
  haveI : w.asIdeal.LiesOver b.asIdeal := lies
  constructor
  intro a ha
  rw [IsScalarTower.algebraMap_apply k Q F, ← HeightOneSpectrum.valuation_liesOver F b w]
  have hc : b.valuation Q (algebraMap k Q a) = 1 := by
    rw [IsScalarTower.algebraMap_apply k R Q,b.valuation_of_algebraMap]
    exact HeightOneSpectrum.intValuation_eq_one_iff.mpr
      (b.asIdeal.notMem_of_isUnit ((isUnit_iff_ne_zero.mpr ha).map (algebraMap k R)))
  rw [hc,one_pow]

include pos prime in
theorem cubicInfinityPlace_displacements (w : HeightOneSpectrum S)
    (lies : w.asIdeal.LiesOver (infinityBaseIdeal k))
    (ram : (infinityBaseIdeal k).ramificationIdx' w.asIdeal = 3) :
    let v := w.valuation F
    let π := cubicInfinityParameter f.natDegree x₀ y₀
    v.IsUniformizer π ∧ ∀ g : F ≃ₐ[Q] F, g ≠ 1 → v (g π - π) = WithZero.exp (-(f.natDegree : ℤ) - 1) := by
  let v := w.valuation F
  letI : v.IsTrivialOn k := infinityValuation_constants f w lies
  let hx := infinityValuation_abscissa f w lies ram
  let hy := cubicGenerator_pole f pos x₀ y₀ (cubic_equation f) v hx
  have hp := cubicInfinityParameter_value f.natDegree prime _ _ v hx hy
  constructor
  · change v _ = _
    rw [hp,Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective (w.valuation_surjective F)]
    rfl
  · intro g ne
    obtain ⟨c,rfl⟩ := (cubicDeckAction_bijective f).surjective g
    have cne : c.toAdd ≠ 0 := by
      intro h
      have e : c = 1 := congrArg Multiplicative.ofAdd h
      exact ne (e ▸ map_one _)
    let z := algebraMap Q F (primeASConstant 3 c.toAdd)
    have hring : (algebraMap k Q).comp (primeASConstant 3 (A := k)) = primeASConstant 3 (A := Q) := Subsingleton.elim _ _
    have hz : v z = 1 := by
      change v (algebraMap Q F (primeASConstant 3 c.toAdd)) = 1
      rw [← hring, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
      exact Valuation.IsTrivialOn.eq_one _ (by simpa using (primeASConstant 3 (A := k)).injective.ne cne)
    let σ := primeASDeckAction 3 φ c
    have sx : σ x₀ = x₀ := σ.commutes _
    have sy : σ y₀ = y₀ + z := primeASDeckEquiv_generator 3 φ _
    have changeπ : σ (cubicInfinityParameter f.natDegree x₀ y₀) = cubicInfinityParameter f.natDegree x₀ (y₀+z) := by
      unfold cubicInfinityParameter
      split <;> simp only [map_div₀,map_pow,sx,sy]
    exact (congrArg (fun a : F => v (a - cubicInfinityParameter f.natDegree x₀ y₀)) changeπ).trans
      (cubicInfinityParameter_displacement f.natDegree prime _ _ _ v hx hy hz)

include pos prime in
theorem cubicInfinityPlace_different (hilbert : TotallyRamifiedDifferentFormula) (w : HeightOneSpectrum S)
    (lies : w.asIdeal.LiesOver (infinityBaseIdeal k))
    (ram : (infinityBaseIdeal k).ramificationIdx' w.asIdeal = 3)
    (res : (infinityBaseIdeal k).inertiaDeg' w.asIdeal = 1) :
    multiplicity w.asIdeal (differentIdeal R S) = 2*(f.natDegree+1) := by
  classical
  letI : Fintype (F ≃ₐ[Q] F) := Fintype.ofFinite _
  have card : Nat.card (F ≃ₐ[Q] F) = 3 := by
    rw [← Nat.card_eq_of_bijective _ (cubicDeckAction_bijective f)]
    change Nat.card (ZMod 3) = 3
    simp
  letI : IsGalois Q F := IsGalois.of_card_aut_eq_finrank Q F (card.trans (primeASAlgebra_finrank 3 φ).symm)
  let π := cubicInfinityParameter f.natDegree x₀ y₀
  obtain ⟨hp,disp⟩ := cubicInfinityPlace_displacements f pos prime w lies ram
  have step := hilbert (K := Q) (L := F) (infinityBasePlace k) w lies
    (ram.trans (primeASAlgebra_finrank 3 φ).symm) res π hp
  have hz : ∀ g ∈ Finset.univ.erase (1 : F ≃ₐ[Q] F), -WithZero.log (w.valuation F (g π-π)) = (f.natDegree : ℤ)+1 := by
    intro g hg
    rw [disp g (Finset.mem_erase.mp hg).1,WithZero.log_exp]; ring
  rw [Finset.sum_congr rfl hz,Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,Fintype.card_eq_nat_card,card] at step
  norm_num [nsmul_eq_mul] at step
  omega

include pos prime in
theorem cubicNormalization_genus [PerfectField k] (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) :
    curveGenus (cover k F ≫ InfinityChart.RationalBase.structureMap) = f.natDegree-1 := by
  obtain ⟨w,lies,unique,ram,res⟩ := cubicInfinityPlace_exists f pos prime
  have diff := cubicInfinityPlace_different f pos prime hilbert w lies ram res
  have et : Algebra.Etale k[X] (positiveNormalization f) := Algebra.Etale.of_equiv (affineNormalizationEquiv f pos prime)
  have rh := hurwitz k F et w lies unique res
  rw [diff,primeASAlgebra_finrank] at rh
  omega

end Ree.DefiningField.PrymModel
