/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilPolynomial
import ReePrymRamificationPlace
import ReePrymRelativePoints

/-! The canonical relative Frobenius polynomial of the quadratic map.
Its degree is twice the difference of the two coherent genera. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Polynomial Ladic InfinityChart Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {k : Type} [Field k] [CharP k 3]
local notation "Q" => RatFunc k

abbrev cubicStructure (f : k[X]) := cover k (prymCubicField f) ≫ RationalBase.structureMap

theorem cubic_has_rational_point (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree) :
    ∃ a : Spec (.of k) ⟶ compactCurve k (prymCubicField f), a ≫ cubicStructure f = 𝟙 _ := by
  let a := compactPointsEquiv k f pos prime none
  exact ⟨a.val,a.property⟩

theorem prymCompactCover_dominant (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree)
    (pos' : 0 < (f.comp (X^2)).natDegree) (prime' : ¬3∣(f.comp (X^2)).natDegree) :
    IsDominant (prymCompactCover k f) := by
  letI := cubicFunctionFieldStructure f pos prime
  letI := cubicFunctionFieldStructure (f.comp (X^2)) pos' prime'
  let i := prymSquareFieldMap k f
  haveI : IsDominant (Spec.map (CommRingCat.ofHom i)) := by
    constructor
    exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical i).mpr
      (fun a ha => by have h : i a = 0 := ha; have e := i.injective (h.trans i.map_zero.symm); subst a; exact Ideal.zero_mem _)
  let z := (genericMorphism k (prymCubicField (f.comp (X^2)))).toNormalization
  haveI : IsDominant (z ≫ prymCompactCover k f) := by
    change IsDominant ((genericMorphism k _).toNormalization ≫ _)
    rw [prymCompactCover_generic]
    infer_instance
  exact IsDominant.of_comp z _

theorem cubicCurveGenus [PerfectField k] (hilbert : TotallyRamifiedDifferentFormula)
    (hurwitz : OneBranchRiemannHurwitz) (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree) :
    curveGenus (cubicStructure f) = f.natDegree-1 := by
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap k[X] Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  exact cubicNormalization_genus f pos prime hilbert hurwitz

variable [Fintype k]

theorem cubicCurveWeilRoots (weil : WeilRationalCurveTheorem) (f : k[X]) (pos : 0 < f.natDegree)
    (prime : ¬3 ∣ f.natDegree) :
    let p := cubicStructure f
    realizesPowerSums (curveWeilMoment p) (curveWeilRoots p) ∧
    (curveWeilRoots p).card = 2*curveGenus p ∧
    ∀ α ∈ curveWeilRoots p, ∀ j : WeilField →+* ℂ, ‖j α‖^2 = (Fintype.card k : ℝ) := by
  letI := cubicFunctionFieldStructure f pos prime
  letI : Algebra.IsSeparable Q (prymCubicField f) := (Algebra.FormallyEtale.iff_isSeparable Q _).mp inferInstance
  obtain ⟨S,mom,card,norm⟩ := weil k (prymCubicField f) (cubic_has_rational_point f pos prime)
  have eq : curveWeilRoots (cubicStructure f) = S := rootsFromPowerSums_eq mom
  exact ⟨eq ▸ mom,eq ▸ card,eq ▸ norm⟩

theorem cubicDoubleWeilFactor (pullback : JacobianPullbackFactor) (f : k[X]) (pos : 0 < f.natDegree)
    (prime : ¬3 ∣ f.natDegree) (pos' : 0 < (f.comp (X^2)).natDegree) (prime' : ¬3 ∣ (f.comp (X^2)).natDegree) :
    curveWeilRoots (cubicStructure f) ≤ curveWeilRoots (cubicStructure (f.comp (X^2))) := by
  letI := cubicFunctionFieldStructure f pos prime
  letI := cubicFunctionFieldStructure (f.comp (X^2)) pos' prime'
  letI : Algebra.IsSeparable Q (prymCubicField f) := (Algebra.FormallyEtale.iff_isSeparable Q _).mp inferInstance
  letI : Algebra.IsSeparable Q (prymCubicField (f.comp (X^2))) := (Algebra.FormallyEtale.iff_isSeparable Q _).mp inferInstance
  exact pullback k _ _ (cubic_has_rational_point f pos prime)
    (cubic_has_rational_point (f.comp (X^2)) pos' prime') (prymCompactCover k f)
    (prymCompactCover_finite k f pos prime) (prymCompactCover_dominant f pos prime pos' prime')
    (prymCompactCover_over_constants k f)

def prymWeilRoots (n : ℕ) (t : k) : Multiset WeilField :=
  relativeWeilRoots (cubicStructure (prymPhase n t)) (cubicStructure ((prymPhase n t).comp (X^2)))

def prymFrobeniusPolynomial (n : ℕ) (t : k) : WeilField[X] :=
  relativeFrobeniusPolynomial (cubicStructure (prymPhase n t)) (cubicStructure ((prymPhase n t).comp (X^2)))

theorem prymWeilRoots_properties (weil : WeilRationalCurveTheorem) (pullback : JacobianPullbackFactor)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz) (n : ℕ) (t : k) :
    let f := prymPhase n t
    let p := cubicStructure f
    let p' := cubicStructure (f.comp (X^2))
    curveGenus p = D n-1 ∧ curveGenus p' = 2*D n-1 ∧
      (prymWeilRoots n t).card = 2*D n ∧
      realizesPowerSums (relativeWeilMoment p p') (prymWeilRoots n t) ∧
      ∀ α ∈ prymWeilRoots n t, ∀ j : WeilField →+* ℂ, ‖j α‖^2 = (Fintype.card k : ℝ) := by
  classical
  let f := prymPhase n t
  have deg := prymPhase_degree n t
  have mod3 := D_mod_three n
  have pos : 0 < f.natDegree := by dsimp [f]; omega
  have prime : ¬3∣f.natDegree := by dsimp [f]; omega
  have deg' : (f.comp (X^2)).natDegree = 2*D n := by rw [natDegree_comp,natDegree_X_pow,show f.natDegree = _ from deg,Nat.mul_comm]
  have pos' : 0 < (f.comp (X^2)).natDegree := by omega
  have prime' : ¬3 ∣ (f.comp (X^2)).natDegree := by omega
  obtain ⟨hs,card,_⟩ := cubicCurveWeilRoots weil f pos prime
  obtain ⟨ht,card',norm⟩ := cubicCurveWeilRoots weil (f.comp (X^2)) pos' prime'
  have smallG := cubicCurveGenus hilbert hurwitz f pos prime
  have bigG := cubicCurveGenus hilbert hurwitz (f.comp (X^2)) pos' prime'
  rw [show f.natDegree = _ from deg] at smallG
  rw [deg'] at bigG
  obtain ⟨eq,hu⟩ := relativeWeilRoots_of_factor _ _ hs ht (cubicDoubleWeilFactor pullback f pos prime pos' prime')
  have counts := congrArg Multiset.card eq
  simp only [Multiset.card_add] at counts
  rw [card,card',smallG,bigG] at counts
  refine ⟨smallG,bigG,?_,hu,?_⟩
  · change (relativeWeilRoots (cubicStructure f) (cubicStructure (f.comp (X^2)))).card = _
    omega
  · intro α h j
    apply norm α _ j
    rw [← eq]
    exact Multiset.mem_add.mpr (Or.inl h)

end Ree.DefiningField.PrymModel
