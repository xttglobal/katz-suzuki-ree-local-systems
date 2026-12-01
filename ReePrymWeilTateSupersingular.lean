/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilSupersingular
import ReePrymWeilTateComparison

/-! The scalar Frobenius power on the relative Picard Tate module of the
two Artin–Schreier curves. Its rank and characteristic polynomial are
derived from the geometry over the original field of definition. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Polynomial Ladic InfinityChart Module
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000
variable {k : Type} [Field k] [CharP k 3] [Fintype k]
variable (ℓ : ℕ) [Fact ℓ.Prime]

abbrev cubicRelativeTate (f : k[X]) := relativePicardTate ℓ (cubicStructure f)
  (cubicStructure (f.comp (X^2))) (prymCompactCover k f) (prymCompactCover_over_constants k f)

abbrev cubicRelativeFrobenius (f : k[X]) := relativePicardFrobenius ℓ (cubicStructure f)
  (cubicStructure (f.comp (X^2))) (prymCompactCover k f) (prymCompactCover_over_constants k f)

theorem cubicRelativeTate_roots (hℓ : ℓ ≠ 3) (j : WeilField →+* TateField ℓ) (norm : CurvePicardNormTheorem)
    (comp : PicardTateWeilComparison) (weil : WeilRationalCurveTheorem) (f : k[X])
    (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree)
    (pos' : 0 < (f.comp (X^2)).natDegree) (prime' : ¬3∣(f.comp (X^2)).natDegree) :
    ∃ dim' : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ (cubicStructure (f.comp (X^2)))), letI := dim'
      (geometricPicardFrobenius ℓ (cubicStructure (f.comp (X^2)))).IsSemisimple ∧
      (cubicRelativeFrobenius ℓ f).charpoly.roots =
        (relativeWeilRoots (cubicStructure f) (cubicStructure (f.comp (X^2)))).map j := by
  letI := cubicFunctionFieldStructure f pos prime
  letI := cubicFunctionFieldStructure (f.comp (X^2)) pos' prime'
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField f) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  letI : Algebra.IsSeparable (RatFunc k) (prymCubicField (f.comp (X^2))) :=
    (Algebra.FormallyEtale.iff_isSeparable _ _).mp inferInstance
  let p := cubicStructure f
  let p' := cubicStructure (f.comp (X^2))
  let π := prymCompactCover k f
  let hπ : π ≫ p = p' := prymCompactCover_over_constants k f
  have pt := cubic_has_rational_point f pos prime
  have pt' := cubic_has_rational_point (f.comp (X^2)) pos' prime'
  obtain ⟨dim,_,small⟩ := comp k (prymCubicField f) pt ℓ hℓ j
  obtain ⟨dim',ss,large⟩ := comp k (prymCubicField (f.comp (X^2))) pt' ℓ hℓ j
  letI : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ p) := dim
  letI : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ p') := dim'
  obtain ⟨N,d,hd,np,nf⟩ := norm k (prymCubicField f) (prymCubicField (f.comp (X^2))) pt pt'
    π (prymCompactCover_finite k f pos prime) (prymCompactCover_dominant f pos prime pos' prime') hπ
  obtain ⟨r,ri,rF⟩ := norm_splits_rationalPicard ℓ p p' π hπ N d hd np nf
  let F := geometricPicardFrobenius ℓ p
  let G := geometricPicardFrobenius ℓ p'
  let H := cubicRelativeFrobenius ℓ f
  let i := geometricPicardPullback ℓ p p' π hπ
  have fac : G.charpoly = F.charpoly * H.charpoly :=
    picardSplitQuotient_charpoly i r ri F G H rF rfl
  have eq : (curveWeilRoots p').map j = (curveWeilRoots p).map j + H.charpoly.roots := by
    change G.charpoly.roots = _ at large
    change F.charpoly.roots = _ at small
    exact large.symm.trans ((congrArg Polynomial.roots fac).trans <|
      (roots_mul (mul_ne_zero (LinearMap.charpoly_monic F).ne_zero (LinearMap.charpoly_monic H).ne_zero)).trans <|
        congrArg (· + H.charpoly.roots) small)
  exact ⟨dim',ss,relativePicard_roots_of_cover_spectrum (cubicStructure f) (cubicStructure (f.comp (X^2))) ℓ j
    (prymCompactCover k f) (prymCompactCover_over_constants k f)
    (cubicCurveWeilRoots weil f pos prime).1 (cubicCurveWeilRoots weil (f.comp (X^2)) pos' prime').1 eq⟩

variable (n : ℕ) [Algebra (FieldOf n) k]
local notation "M" => Monoid.exponent (ReeMatrixGroup n)
open Ree.RationalEquationField

theorem prymTate_frobenius_scalar (hℓ : ℓ ≠ 3) (j : WeilField →+* TateField ℓ)
    (hilbert : TotallyRamifiedDifferentFormula) (hurwitz : OneBranchRiemannHurwitz)
    (weil : WeilRationalCurveTheorem) (norm : CurvePicardNormTheorem) (comp : PicardTateWeilComparison)
    (arithmetic : PrymCoefficientFormula n ℓ) (m : ℕ) (card : Fintype.card k = q n^m) (t : k) :
    let f := prymPhase n t
    let H := cubicRelativeFrobenius ℓ f
    ∃ dim : FiniteDimensional (TateField ℓ) (cubicRelativeTate ℓ f), letI := dim
      finrank (TateField ℓ) (cubicRelativeTate ℓ f) = 2*D n ∧
      H.charpoly = (prymFrobeniusPolynomial n t).map j ∧
      H^(4*M) = ((q n : TateField ℓ)^(2*m*M)) • (1 : End (TateField ℓ) (cubicRelativeTate ℓ f)) := by
  classical
  let f := prymPhase n t
  let H := cubicRelativeFrobenius ℓ f
  let G := geometricPicardFrobenius ℓ (cubicStructure (f.comp (X^2)))
  let i := geometricPicardPullback ℓ (cubicStructure f) (cubicStructure (f.comp (X^2)))
    (prymCompactCover k f) (prymCompactCover_over_constants k f)
  have deg : f.natDegree = D n := prymPhase_degree n t
  have mod3 := D_mod_three n
  have pos : 0 < f.natDegree := by omega
  have prime : ¬3∣f.natDegree := by omega
  have deg' : (f.comp (X^2)).natDegree = 2*D n := by rw [natDegree_comp,natDegree_X_pow,deg,Nat.mul_comm]
  have pos' : 0 < (f.comp (X^2)).natDegree := by omega
  have prime' : ¬3∣(f.comp (X^2)).natDegree := by omega
  obtain ⟨dim',ss,roots⟩ := cubicRelativeTate_roots ℓ hℓ j norm comp weil f pos prime pos' prime'
  letI := dim'
  let P := prymFrobeniusPolynomial n t
  have rP : P.roots = prymWeilRoots n t := relativeFrobeniusPolynomial_roots _ _
  have roots' : H.charpoly.roots = (P.map j).roots := by
    rw [(IsAlgClosed.splits P).roots_map,rP]
    exact roots
  obtain ⟨monic,degree,scalar⟩ := prymFrobeniusPolynomial_all_roots n ℓ hilbert hurwitz weil
    (jacobianPullbackFactor_of_norm norm comp) arithmetic m card t (1 : Valuation WeilField NNReal)
  have charEq : H.charpoly = P.map j := by
    have ha := (IsAlgClosed.splits H.charpoly).eq_prod_roots_of_monic (LinearMap.charpoly_monic H)
    have hb := (IsAlgClosed.splits (P.map j)).eq_prod_roots_of_monic (monic.map j)
    exact ha.trans ((congrArg (fun s : Multiset (TateField ℓ) => (s.map fun a => X-C a).prod) roots').trans hb.symm)
  refine ⟨inferInstance,?_,charEq,?_⟩
  · rw [← H.charpoly_natDegree,charEq,natDegree_map,degree]
  · apply scalar_power_on_quotient i G H ss rfl
    intro α hα
    rw [roots] at hα
    obtain ⟨β,hβ,rfl⟩ := Multiset.mem_map.mp hα
    change β ∈ prymWeilRoots n t at hβ
    rw [← rP] at hβ
    simpa using congrArg j (scalar β hβ).1

end Ree.DefiningField.PrymModel
