/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualGlobalLocalTraceDensity
public import Ree.GrossRationalQuotient
public import Ladic.ValuedFieldEmbedding

/-! Completion of the original full Ree invariant field, with the uniformity
induced by the original marked valuation, is the Laurent base. The proof
uses the completed weak approximation and separable trace argument. The
identification with the full quotient-stalk map is a further compatibility
statement, and is not replaced by a chosen coordinate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open scoped Polynomial Topology WithZero
set_option backward.isDefEq.respectTransparency false

theorem rationalLaurentScalarTower (k : Type*) [Field k] :
    letI : Algebra (RatFunc k) (LaurentSeries k) := RatFunc.liftAlgebra k (LaurentSeries k)
    IsScalarTower k (RatFunc k) (LaurentSeries k) := by
  letI : Algebra (RatFunc k) (LaurentSeries k) := RatFunc.liftAlgebra k (LaurentSeries k)
  letI : IsScalarTower k[X] (RatFunc k) (LaurentSeries k) :=
    RatFunc.isScalarTower_liftAlgebra k (LaurentSeries k)
  constructor
  intro a b c
  rw [RatFunc.smul_eq_C_smul, smul_assoc]
  rw [Algebra.smul_def (Polynomial.C a) (b • c)]
  simp only [Polynomial.algebraMap_hahnSeries_apply, Polynomial.coe_C,
    HahnSeries.ofPowerSeries_C, HahnSeries.C_mul_eq_smul]

theorem rationalLaurentCoefficientMap_commutes (k : Type*) [Field k] (c : k) :
    letI : Algebra (RatFunc k) (LaurentSeries k) := RatFunc.liftAlgebra k (LaurentSeries k)
    algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k (RatFunc k) c) =
      algebraMap k (LaurentSeries k) c := by
  letI : Algebra (RatFunc k) (LaurentSeries k) := RatFunc.liftAlgebra k (LaurentSeries k)
  letI : IsScalarTower k[X] (RatFunc k) (LaurentSeries k) :=
    RatFunc.isScalarTower_liftAlgebra k (LaurentSeries k)
  rw [RatFunc.algebraMap_apply]
  simp only [map_one, div_one]
  rw [← IsScalarTower.algebraMap_apply k[X] (RatFunc k) (LaurentSeries k)]
  simp only [Polynomial.algebraMap_eq, Polynomial.algebraMap_hahnSeries_apply,
    Polynomial.coe_C, HahnSeries.ofPowerSeries_C]
  exact (LaurentSeries.algebraMap_apply (K := k) c).symm

def reeFullInvariantLaurentBaseEmbedding (n : ℕ) :
    reeInvariantField n →ₐ[LaurentTower.Constants n] LaurentTower.Base n := by
  let e : reeInvariantField n →ₐ[LaurentTower.Constants n] Base n :=
    (reeInvariantInBase n).val.comp (reeInvariantInBaseEquiv n).symm.toAlgHom
  exact {
    toRingHom := (algebraMap (Base n) (LaurentTower.Base n)).comp e.toRingHom
    commutes' := fun c => by
      change algebraMap (Base n) (LaurentTower.Base n)
        (e (algebraMap (LaurentTower.Constants n) (reeInvariantField n) c)) = _
      rw [e.commutes]
      exact rationalLaurentCoefficientMap_commutes (LaurentTower.Constants n) c }

private theorem ringHom_comp_equiv_symm
    {A F E : Type*} [CommRing A] [CommRing F] [CommRing E]
    (e : A ≃+* F) (a : A →+* E) (b : F →+* E)
    (he : b.comp e.toRingHom = a) : a.comp e.symm.toRingHom = b := by
  rw [← he, RingHom.comp_assoc]
  apply RingHom.ext
  intro x
  change b (e (e.symm x)) = b x
  rw [RingEquiv.apply_symm_apply]

theorem reeFullInvariantLaurentBaseEmbedding_commutes (n : ℕ) (x : reeInvariantField n) :
    algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
      ((reeFullInvariantLaurentBaseEmbedding n).toRingHom x) =
        (reeFullInvariantLaurentEmbedding n) x := by
  let e : reeInvariantInBase n ≃+* reeInvariantField n :=
    (reeInvariantInBaseEquiv n).toRingEquiv
  let g : Base n →+* embeddedField n :=
    @algebraMap (Base n) (embeddedField n) _ _ (embeddedField n).toSubalgebra.algebra
  let a : reeInvariantInBase n →+* embeddedField n :=
    g.comp (reeInvariantInBase n).val.toRingHom
  let b : reeInvariantField n →+* embeddedField n :=
    (reeInvariantField n).toSubfield.subtype
  let q : reeInvariantField n →+* Base n :=
    (reeInvariantInBase n).val.toRingHom.comp e.symm.toRingHom
  let t : Base n →+* LaurentTower.Base n := algebraMap _ _
  let i : LaurentTower.Base n →+* LaurentTower.Extension n := algebraMap _ _
  let j : embeddedField n →+* LaurentTower.Extension n :=
    (embeddedField n).toSubfield.subtype
  have he : b.comp e.toRingHom = a := rfl
  have hq : g.comp q = b := ringHom_comp_equiv_symm e a b he
  have ht : i.comp t = j.comp g := rfl
  have hc : i.comp (t.comp q) = j.comp b := by
    rw [← RingHom.comp_assoc, ht, RingHom.comp_assoc, hq]
  exact RingHom.congr_fun hc x

theorem reeLaurentBase_isUniformEmbedding (n : ℕ) :
    IsUniformEmbedding (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)) := by
  letI : (LaurentTower.baseValuation n).RankOne := LaurentTower.base_rankOne n
  letI : (Valued.v : Valuation (LaurentTower.Base n) ℤᵐ⁰).IsNontrivial :=
    (LaurentTower.base_rankOne n).toIsNontrivial
  apply Ladic.isUniformEmbedding_of_valuation_compat
    (Γ := ℤᵐ⁰) (Δ := (LaurentTower.valuationRing n).ValueGroup)
  exact Valuation.HasExtension.val_isEquiv_comap
    (vR := LaurentTower.baseValuation n) (vA := LaurentTower.valuation n)

theorem reeFullInvariantLaurentBaseEmbedding_isUniformEmbedding (n : ℕ) :
    IsUniformEmbedding (reeFullInvariantLaurentBaseEmbedding n) := by
  apply (reeLaurentBase_isUniformEmbedding n).of_comp_iff.mp
  have he : (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)) ∘
      (reeFullInvariantLaurentBaseEmbedding n) = reeFullInvariantLaurentEmbedding n :=
    funext (reeFullInvariantLaurentBaseEmbedding_commutes n)
  rw [he]
  exact isUniformEmbedding_subtype_val.comp isUniformEmbedding_subtype_val

theorem reeFullInvariantLaurentBaseEmbedding_denseRange (n : ℕ) :
    DenseRange (reeFullInvariantLaurentBaseEmbedding n) := by
  intro b
  rw [(reeLaurentBase_isUniformEmbedding n).isEmbedding.closure_eq_preimage_closure_image]
  change algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b ∈
    closure ((algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)) ''
      Set.range (reeFullInvariantLaurentBaseEmbedding n))
  have hs : (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)) ''
      Set.range (reeFullInvariantLaurentBaseEmbedding n) =
      Set.range (reeFullInvariantLaurentEmbedding n) := by
    rw [← Set.range_comp]
    congr 1
    exact funext (reeFullInvariantLaurentBaseEmbedding_commutes n)
  rw [hs]
  exact reeActualLaurentBase_mem_fullInvariant_closure n b

def reeFullInvariantLaurentCompletion (n : ℕ) : AbstractCompletion (reeInvariantField n) where
  space := LaurentTower.Base n
  coe := reeFullInvariantLaurentBaseEmbedding n
  uniformStruct := inferInstance
  complete := inferInstance
  separation := inferInstance
  isUniformInducing := (reeFullInvariantLaurentBaseEmbedding_isUniformEmbedding n).isUniformInducing
  dense := reeFullInvariantLaurentBaseEmbedding_denseRange n

end Ree.RationalEquationField
