/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryNormalGlobalValuationStalks
import Mathlib.AlgebraicGeometry.FunctionField

/-! The same original normal proper Witt cover is integral, with its exact
Laurent chart dense in the global scheme. This establishes the global
function-field setting for comparison of proper valuation models. -/
noncomputable section
namespace Suzuki
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
set_option autoImplicit false
variable {K : Type} [Field K] [CharP K 2]

def originalAiryLaurentToNormalGlobal (n : ℕ) (a : K) :
    originalAiryLaurentScheme n a ⟶ originalAiryNormalGlobalScheme n a :=
  originalAiryLaurentToNormalInverse n a ≫ originalAiryNormalInverseToGlobal n a

theorem originalAiryLaurentToNormalGlobal_dense (n : ℕ) (a : K) :
    DenseRange (originalAiryLaurentToNormalGlobal n a) := by
  letI : Nonempty (originalAiryLaurentScheme (K := K) n a) := by
    change Nonempty (PrimeSpectrum (OriginalAiryLaurentAlgebra n a))
    infer_instance
  letI : IrreducibleSpace (originalAiryNormalInverseScheme (K := K) n a) := by
    change IrreducibleSpace (Spec (.of (OriginalAiryIntrinsicInverseNormalization n a)))
    infer_instance
  letI : IrreducibleSpace (originalAiryAffineScheme (K := K) n a) := by
    change IrreducibleSpace (Spec (.of (OriginalAiryAffineAlgebra n a)))
    infer_instance
  let f := originalAiryLaurentToNormalInverse n a
  let g := originalAiryLaurentToAffine n a
  let j := originalAiryNormalInverseToGlobal n a
  let k := originalAiryNormalAffineToGlobal n a
  let h := originalAiryLaurentToNormalGlobal n a
  letI : IsOpenImmersion f := originalAiryLaurentToNormalInverse_open n a
  letI : IsOpenImmersion g := originalAiryLaurentToAffine_open n a
  letI : IsOpenImmersion j := originalAiryNormalInverseToGlobal_open n a
  letI : IsOpenImmersion k := originalAiryNormalAffineToGlobal_open n a
  have hf : DenseRange f :=
    IsOpenMap.denseRange_of_isPreirreducibleSpace f f.isOpenEmbedding.isOpenMap
  have hg : DenseRange g :=
    IsOpenMap.denseRange_of_isPreirreducibleSpace g g.isOpenEmbedding.isOpenMap
  have hj : (fun u => j (f u)) = h := by
    funext u
    exact (Scheme.Hom.comp_apply f j u).symm
  have hk : (fun u => k (g u)) = h := by
    funext u
    exact (Scheme.Hom.comp_apply g k u).symm.trans
      (congrArg (fun q : originalAiryLaurentScheme n a ⟶
        originalAiryNormalGlobalScheme n a => q u)
        (pushout.condition (f := f) (g := g)).symm)
  intro x
  obtain (⟨p, hp⟩ | ⟨p, hp⟩) := Ladic.binaryGluing_jointly_surjective f g x
  · subst x
    have hx := mem_closure_image j.continuous.continuousAt (hf p)
    change j p ∈ closure (Set.range h)
    have hi : j '' Set.range f = Set.range h := by
      ext z
      constructor
      · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, (congrFun hj u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨f u, ⟨u, rfl⟩, congrFun hj u⟩
    exact hi ▸ hx
  · subst x
    have hx := mem_closure_image k.continuous.continuousAt (hg p)
    change k p ∈ closure (Set.range h)
    have hi : k '' Set.range g = Set.range h := by
      ext z
      constructor
      · rintro ⟨y, ⟨u, rfl⟩, rfl⟩
        exact ⟨u, (congrFun hk u).symm⟩
      · rintro ⟨u, rfl⟩
        exact ⟨g u, ⟨u, rfl⟩, congrFun hk u⟩
    exact hi ▸ hx

instance originalAiryNormalGlobal_integral (n : ℕ) (a : K) :
    IsIntegral (originalAiryNormalGlobalScheme n a) := by
  letI : IrreducibleSpace (originalAiryLaurentScheme (K := K) n a) := by
    change IrreducibleSpace (Spec (.of (OriginalAiryLaurentAlgebra n a)))
    infer_instance
  letI : AlgebraicGeometry.IsReduced (originalAiryNormalGlobalScheme n a) :=
    isReduced_of_isReduced_stalk _
  let h := originalAiryLaurentToNormalGlobal n a
  have hd := originalAiryLaurentToNormalGlobal_dense n a
  have hr : IsIrreducible (Set.range h) := by
    simpa only [Set.image_univ] using
      (IrreducibleSpace.isIrreducible_univ (originalAiryLaurentScheme n a)).image
        h h.continuous.continuousOn
  letI : IrreducibleSpace (originalAiryNormalGlobalScheme n a) :=
    (irreducibleSpace_def _).mpr (by
      change IsIrreducible (Set.univ : Set (originalAiryNormalGlobalScheme n a))
      rw [← hd.closure_range]
      exact hr.closure)
  exact isIntegral_of_irreducibleSpace_of_isReduced _

end Suzuki
