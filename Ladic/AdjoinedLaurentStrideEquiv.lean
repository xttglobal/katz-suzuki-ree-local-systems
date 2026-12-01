/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.LaurentStrideRootEquiv
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

noncomputable section
namespace Ladic
set_option autoImplicit false
variable {K E : Type*} [Field K] [Field E] [Algebra (LaurentSeries K) E]
variable (x : E) (hx : IsIntegral (LaurentSeries K) x) (d : ℕ) (hd : 0 < d)
  (hm : minpoly (LaurentSeries K) x = laurentStridePolynomial d)

def adjoinedLaurentStrideEquiv :
    IntermediateField.adjoin (LaurentSeries K) {x} ≃+* LaurentSeries K := by
  letI : Fact (Irreducible (laurentStridePolynomial (K := K) d)) :=
    ⟨hm ▸ minpoly.irreducible hx⟩
  exact (((IntermediateField.adjoinRootEquivAdjoin (LaurentSeries K) hx).symm.toRingEquiv).trans
    (AdjoinRoot.algEquivOfEq (LaurentSeries K) _ _ hm).toRingEquiv).trans
      (laurentStrideRootEquiv d hd)

theorem adjoinedLaurentStrideEquiv_gen :
    adjoinedLaurentStrideEquiv x hx d hd hm
      (IntermediateField.AdjoinSimple.gen (LaurentSeries K) x) =
      HahnSeries.single (1 : ℤ) (1 : K) := by
  change laurentStrideRootMap d hd
    ((AdjoinRoot.algEquivOfEq (LaurentSeries K) _ _ hm)
      ((IntermediateField.adjoinRootEquivAdjoin (LaurentSeries K) hx).symm
        (IntermediateField.AdjoinSimple.gen (LaurentSeries K) x))) = _
  rw [IntermediateField.adjoinRootEquivAdjoin_symm_apply_gen,
    AdjoinRoot.algEquivOfEq_root]
  exact laurentStrideRootMap_root d hd

theorem adjoinedLaurentStrideEquiv_base (a : LaurentSeries K) :
    adjoinedLaurentStrideEquiv x hx d hd hm
      (algebraMap (LaurentSeries K) (IntermediateField.adjoin (LaurentSeries K) {x}) a) =
      laurentStrideScale d hd a := by
  change laurentStrideRootMap d hd
    ((AdjoinRoot.algEquivOfEq (LaurentSeries K) _ _ hm)
      ((IntermediateField.adjoinRootEquivAdjoin (LaurentSeries K) hx).symm
        (algebraMap (LaurentSeries K) (IntermediateField.adjoin (LaurentSeries K) {x}) a))) = _
  rw [AlgEquiv.commutes, AlgEquiv.commutes]
  exact laurentStrideRootMap_of d hd a

end Ladic
